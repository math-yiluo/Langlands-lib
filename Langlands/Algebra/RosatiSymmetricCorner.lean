import Langlands.Algebra.RosatiSymmetricQuotient
import Langlands.Algebra.CentralSimpleScalarExtension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace

/-! # The Rosati-symmetric quotient with a single contributing pair -/

noncomputable section

open Module LinearMap
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Algebra.RosatiSymmetric

section Intertwiners

variable {K S U W : Type*} [Field K] [Ring S]
  [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

private def intertwiners (α : S →+* End K U) (β : S →+* End K W) :
    Submodule K (U →ₗ[K] W) where
  carrier := {f | ∀ a x, f (α a x) = β a (f x)}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg a x
    simp [hf a x, hg a x]
  smul_mem' := by
    intro k f hf a x
    simp [hf a x]

private theorem finrank_intertwiners_end [CharZero K] [Module.Finite K U] [Module.Finite K W]
    (β : End K U →ₐ[K] End K W) {n m : ℕ} (hn : 0 < n)
    (hU : finrank K U = n) (hW : finrank K W = n * m) :
    finrank K (intertwiners (RingHom.id (End K U)) β.toRingHom) = m := by
  classical
  let b := (finBasis K U).reindex (finCongr hU)
  let i₀ : Fin n := ⟨0, hn⟩
  let E (i j : Fin n) : End K U := (b.coord j).smulRight (b i)
  have hE (i j k l : Fin n) : E i j * E k l = if k = j then E i l else 0 := by
    by_cases h : k = j
    · subst k
      ext x
      simp [E, Module.End.mul_apply]
    · ext x
      simp [E, Module.End.mul_apply, h, Ne.symm h]
  let p := β (E i₀ i₀)
  have hp : IsIdempotentElem p := by
    change β (E i₀ i₀) * β (E i₀ i₀) = β (E i₀ i₀)
    rw [← map_mul]
    simp [hE]
  have hsum : ∑ i, E i i = 1 := by
    ext x
    simp [E, Basis.coord_apply]
  have htr (i : Fin n) : trace K W (β (E i i)) = trace K W p := by
    have hl : E i i₀ * E i₀ i = E i i := by simp [hE]
    rw [← hl, map_mul, trace_mul_comm, ← map_mul]
    simp [hE, p]
  have hdim : finrank K p.range = m := by
    have ht := congrArg (fun T : End K U => trace K W (β T)) hsum
    simp only [map_sum, map_one, trace_one, htr, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, hp.isProj_range.trace] at ht
    rw [hW, nsmul_eq_mul, Nat.cast_mul] at ht
    exact Nat.cast_injective (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') ht)
  have h_eval (f : intertwiners (RingHom.id (End K U)) β.toRingHom) :
      f.1 (b i₀) ∈ p.range := by
    refine ⟨f.1 (b i₀), ?_⟩
    have h := f.2 (E i₀ i₀) (b i₀)
    change f.1 (E i₀ i₀ (b i₀)) = p (f.1 (b i₀)) at h
    simpa [E] using h.symm
  let fwd : intertwiners (RingHom.id (End K U)) β.toRingHom →ₗ[K] p.range :=
    (LinearMap.applyₗ (b i₀) ∘ₗ
      (intertwiners (RingHom.id (End K U)) β.toRingHom).subtype).codRestrict _ h_eval
  let L : U →ₗ[K] End K W := β.toLinearMap.comp (LinearMap.smulRightₗ (b.coord i₀))
  exact (LinearEquiv.ofBijective fwd (by
    constructor
    · intro f g h
      apply Subtype.ext
      ext x
      have he := congrArg Subtype.val h
      change f.1 (b i₀) = g.1 (b i₀) at he
      have hx : (b.coord i₀).smulRight x (b i₀) = x := by simp
      have hf := f.2 ((b.coord i₀).smulRight x) (b i₀)
      have hg := g.2 ((b.coord i₀).smulRight x) (b i₀)
      change f.1 ((b.coord i₀).smulRight x (b i₀)) = _ at hf
      change g.1 ((b.coord i₀).smulRight x (b i₀)) = _ at hg
      rw [hx] at hf hg
      rw [hf, hg, he]
    · intro w
      let f : U →ₗ[K] W := (LinearMap.applyₗ w.val).comp L
      refine ⟨⟨f, ?_⟩, ?_⟩
      · intro a x
        have ha : (b.coord i₀).smulRight (a x) = a * (b.coord i₀).smulRight x := by
          ext z
          simp [Module.End.mul_apply]
        change β ((b.coord i₀).smulRight (a x)) w.val = β a (β ((b.coord i₀).smulRight x) w.val)
        rw [ha, map_mul, Module.End.mul_apply]
      · apply Subtype.ext
        change β ((b.coord i₀).smulRight (b i₀)) w.val = w.val
        exact hp.isProj_range.map_id w.val w.property)).finrank_eq.trans hdim

end Intertwiners

section CentralSimple

open Algebra.TensorProduct

variable {F K A U W : Type*} [Field F] [Field K] [CharZero K] [Algebra F K]
  [Ring A] [Algebra F A] [Module.Finite F A] [Algebra.IsCentral F A] [IsSimpleRing A]
  [AddCommGroup U] [Module K U] [Module.Finite K U]
  [AddCommGroup W] [Module K W] [Module.Finite K W]
  [Algebra F (End K U)] [IsScalarTower F K (End K U)]
  [Algebra F (End K W)] [IsScalarTower F K (End K W)]

private theorem finrank_intertwiners_centralSimple
    (α : A →ₐ[F] End K U) (β : A →ₐ[F] End K W) {n m : ℕ} (hn : 0 < n)
    (hA : finrank F A = n * n) (hU : finrank K U = n) (hW : finrank K W = n * m) :
    finrank K (intertwiners α.toRingHom β.toRingHom) = m := by
  let αK : K ⊗[F] A →ₐ[K] End K U :=
    lift (Algebra.ofId K _) α (fun k a => Algebra.commutes k (α a))
  let βK : K ⊗[F] A →ₐ[K] End K W :=
    lift (Algebra.ofId K _) β (fun k a => Algebra.commutes k (β a))
  have : IsSimpleRing (K ⊗[F] A) := Langlands.CentralSimple.isSimpleRing_baseChange F A K
  have : Nontrivial U := Module.nontrivial_of_finrank_pos (hU ▸ hn)
  have hinj : Function.Injective αK := αK.toRingHom.injective
  have hdim : finrank K (K ⊗[F] A) = finrank K (End K U) := by
    rw [Module.finrank_baseChange, Module.finrank_linearMap, hA, hU]
  let e := AlgEquiv.ofBijective αK
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := αK.toLinearMap)).mp hinj⟩
  let γ : End K U →ₐ[K] End K W := βK.comp e.symm.toAlgHom
  have hγ (t : K ⊗[F] A) : γ (αK t) = βK t := by
    change βK (e.symm (e t)) = βK t
    rw [e.symm_apply_apply]
  have hα (k : K) (a : A) (u : U) : αK (k ⊗ₜ[F] a) u = k • α a u := rfl
  have hβ (k : K) (a : A) (w : W) : βK (k ⊗ₜ[F] a) w = k • β a w := rfl
  have h : intertwiners α.toRingHom β.toRingHom =
      intertwiners (RingHom.id (End K U)) γ.toRingHom := by
    ext f
    change (∀ a x, f (α a x) = β a (f x)) ↔ ∀ g x, f (g x) = γ g (f x)
    constructor
    · intro hf g x
      obtain ⟨t, rfl⟩ := e.surjective g
      change f (αK t x) = γ (αK t) (f x)
      rw [hγ]
      induction t using TensorProduct.inductionOn with
      | tmul k a => simp [hα, hβ, hf a x]
      | add t s ht hs => simp [ht, hs]
    · intro hf a x
      have ht := hf (αK (1 ⊗ₜ[F] a)) x
      rwa [hγ, hα, hβ, one_smul, one_smul] at ht
  rw [h]
  exact finrank_intertwiners_end γ hn hU hW

end CentralSimple

section BalancedPair

variable {K A V : Type*} [Field K] [Ring A] [StarRing A] [AddCommGroup V] [Module K V]
  (ρ : A →+* End K V)

private def rangeAction (P : End K V) (hP : ∀ a, Commute (ρ a) P) :
    A →+* End K P.range where
  toFun a := (ρ a).restrict (fun x hx => by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨ρ a y, LinearMap.congr_fun (hP a).eq.symm y⟩)
  map_zero' := by ext x; exact LinearMap.congr_fun (map_zero ρ) (x : V)
  map_one' := by ext x; exact LinearMap.congr_fun (map_one ρ) (x : V)
  map_add' a b := by ext x; exact LinearMap.congr_fun (map_add ρ a b) (x : V)
  map_mul' a b := by ext x; exact LinearMap.congr_fun (map_mul ρ a b) (x : V)

private def starDualAction {M : Type*} [AddCommGroup M] [Module K M] (σ : A →+* End K M) :
    A →+* End K (Module.Dual K M) where
  toFun a := (σ (star a)).dualMap
  map_zero' := by ext f x; simp [LinearMap.dualMap_apply]
  map_one' := by ext f x; simp [LinearMap.dualMap_apply]
  map_add' a b := by ext f x; simp [LinearMap.dualMap_apply]
  map_mul' a b := by ext f x; simp [LinearMap.dualMap_apply, Module.End.mul_apply]

private def formsEquivIntertwiners (P Q : End K V)
    (hPcomm : ∀ a, Commute (ρ a) P) (hQcomm : ∀ a, Commute (ρ a) Q)
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hQP : Q * P = 0)
    (hbalance : ∀ (b : forms ρ (I := K)) x y, b.1 (P x) y = b.1 x (Q y))
    (hcompl : ∀ (b : forms ρ (I := K)) x y, b.1 (P x) y = b.1 x ((1 - P) y)) :
    forms ρ (I := K) ≃ₗ[K] intertwiners (rangeAction ρ P hPcomm)
      (starDualAction (rangeAction ρ Q hQcomm)) := by
  let toCross : forms ρ (I := K) →ₗ[K] intertwiners (rangeAction ρ P hPcomm)
      (starDualAction (rangeAction ρ Q hQcomm)) :=
    { toFun := fun b => ⟨b.1.compl₁₂ P.range.subtype Q.range.subtype, by
        intro a x
        ext y
        exact b.2.2 a x.val y.val⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrecover (b : forms ρ (I := K)) (x y : V) :
      b.1 x y = b.1 (P x) (Q y) + b.1 (P y) (Q x) := by
    have restrict_right (u v : V) : b.1 (P u) v = b.1 (P u) (Q v) := by
      have hb := hbalance b (P u) v
      rwa [hP.isProj_range.map_id _ (LinearMap.mem_range_self P u)] at hb
    have complement : b.1 ((1 - P) x) y = b.1 x (P y) := by
      change b.1 (x - P x) y = b.1 x (P y)
      rw [map_sub, LinearMap.sub_apply, hcompl b x y]
      change b.1 x y - b.1 x (y - P y) = b.1 x (P y)
      rw [map_sub, sub_sub_cancel]
    calc
      b.1 x y = b.1 (P x + (1 - P) x) y := by simp
      _ = b.1 (P x) y + b.1 ((1 - P) x) y := by rw [map_add, LinearMap.add_apply]
      _ = _ := by rw [complement, b.2.1 x (P y), restrict_right x y, restrict_right y x]
  refine LinearEquiv.ofBijective toCross ⟨?_, ?_⟩
  · intro b c h
    apply Subtype.ext
    ext x y
    rw [hrecover b, hrecover c]
    exact congrArg₂ (· + ·)
      (congrArg (fun f => f.1 (P.rangeRestrict x) (Q.rangeRestrict y)) h)
      (congrArg (fun f => f.1 (P.rangeRestrict y) (Q.rangeRestrict x)) h)
  · intro f
    let b := f.1.compl₁₂ P.rangeRestrict Q.rangeRestrict
    have hcomm (T : End K V) (hT : ∀ a, Commute (ρ a) T) (a : A) (x : V) :
        T.rangeRestrict (ρ a x) = rangeAction ρ T hT a (T.rangeRestrict x) :=
      Subtype.ext (LinearMap.congr_fun (hT a).eq.symm x)
    have hb (a : A) (x y : V) : b (ρ a x) y = b x (ρ (star a) y) := by
      change f.1 (P.rangeRestrict (ρ a x)) (Q.rangeRestrict y) =
        f.1 (P.rangeRestrict x) (Q.rangeRestrict (ρ (star a) y))
      rw [hcomm P hPcomm, hcomm Q hQcomm]
      exact LinearMap.congr_fun (f.2 a (P.rangeRestrict x)) (Q.rangeRestrict y)
    refine ⟨⟨b + b.flip, ⟨fun x y => add_comm _ _, ?_⟩⟩, ?_⟩
    · intro a x y
      change b (ρ a x) y + b y (ρ a x) = b x (ρ (star a) y) + b (ρ (star a) y) x
      rw [hb a, hb (star a), star_star]
    · apply Subtype.ext
      ext x y
      have hPx : P.rangeRestrict x.val = x := Subtype.ext (hP.isProj_range.map_id x x.2)
      have hQy : Q.rangeRestrict y.val = y := Subtype.ext (hQ.isProj_range.map_id y y.2)
      have hQx : Q.rangeRestrict x.val = 0 := by
        rcases x with ⟨_, z, rfl⟩
        exact Subtype.ext (LinearMap.congr_fun hQP z)
      change f.1 (P.rangeRestrict x.val) (Q.rangeRestrict y.val) +
        f.1 (P.rangeRestrict y.val) (Q.rangeRestrict x.val) = f.1 x y
      simp [hPx, hQy, hQx]

variable {F : Type*} [Field F] [Algebra F A] [Algebra F K] [CharZero K]
  [Module.Finite F A] [Algebra.IsCentral F A] [IsSimpleRing A] [Module.Finite K V]

/-- A balanced pair whose first block has dimension equal to the reduced degree
contributes the multiplicity of the opposite block to the symmetric quotient. -/
theorem finrank_cotangent_of_pair {n m : ℕ} (hn : 0 < n) (hA : finrank F A = n * n)
    (P Q : End K V) (hPcomm : ∀ a, Commute (ρ a) P) (hQcomm : ∀ a, Commute (ρ a) Q)
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hQP : Q * P = 0)
    (hdP : finrank K P.range = n) (hdQ : finrank K Q.range = n * m)
    (hscalarP : ∀ c : F, ∀ x ∈ P.range, ρ (algebraMap F A c) x = algebraMap F K c • x)
    (hscalarQ : ∀ c : F, ∀ x ∈ Q.range, ρ (star (algebraMap F A c)) x = algebraMap F K c • x)
    (hbalance : ∀ (b : forms ρ (I := K)) x y, b.1 (P x) y = b.1 x (Q y))
    (hcompl : ∀ (b : forms ρ (I := K)) x y, b.1 (P x) y = b.1 x ((1 - P) y)) :
    finrank K (Cotangent ρ) = m := by
  let : Algebra F (End K P.range) := Algebra.compHom _ (algebraMap F K)
  let : Algebra F (End K (Module.Dual K Q.range)) :=
    Module.End.instAlgebra F K (Module.Dual K Q.range)
  let : IsScalarTower F K (End K P.range) :=
    IsScalarTower.of_algebraMap_eq (R := F) (S := K) (A := End K P.range) (fun _ => rfl)
  let α : A →ₐ[F] End K P.range :=
    { rangeAction ρ P hPcomm with
      commutes' := fun c => LinearMap.ext (fun x => Subtype.ext (hscalarP c x x.2)) }
  let β : A →ₐ[F] End K (Module.Dual K Q.range) :=
    { starDualAction (rangeAction ρ Q hQcomm) with
      commutes' := fun c => by
        ext f x
        have hx : rangeAction ρ Q hQcomm (star (algebraMap F A c)) x =
            algebraMap F K c • x := Subtype.ext (hscalarQ c x x.2)
        rw [Module.algebraMap_end_apply, LinearMap.smul_apply]
        change f (rangeAction ρ Q hQcomm (star (algebraMap F A c)) x) =
          c • f x
        rw [hx, map_smul, Algebra.smul_def c (f x)]
        rfl }
  calc
    finrank K (Cotangent ρ) = finrank K (Module.Dual K (Cotangent ρ)) :=
      Subspace.dual_finrank_eq.symm
    _ = finrank K (forms ρ (I := K)) := (homEquivForms ρ).finrank_eq
    _ = finrank K (intertwiners α.toRingHom β.toRingHom) :=
      (formsEquivIntertwiners ρ P Q hPcomm hQcomm hP hQ hQP hbalance hcompl).finrank_eq
    _ = m := finrank_intertwiners_centralSimple α β hn hA hdP (Subspace.dual_finrank_eq.trans hdQ)

end BalancedPair

end Langlands.Algebra.RosatiSymmetric
