import Langlands.Algebra.CentralSimple.NumberFieldUnitaryConjugateRepresentativesStatement
import Langlands.Algebra.CentralSimple.NumberFieldLandherr
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryEmbeddingReduction
import Langlands.Algebra.CentralSimple.StableMaximalSubfield
import Langlands.Algebra.CentralSimple.SymmetricCentralizerApproximation
import Langlands.Algebra.CentralSimple.UnitaryEmbeddingFixedField
import Langlands.Algebra.CentralSimple.UnitaryEmbeddingNormObstruction
import Langlands.ClassFieldTheory.Global.PrescribedTensorNormClasses

/-! # Rational representatives of everywhere locally unitarily conjugate similitudes -/

noncomputable section

open scoped TensorProduct
open Filter

namespace Langlands.CentralSimple

open Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Global.TensorUnitShapiro
open Langlands.Global (Place FinitePlace placeCompletion)

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

section Abstract

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A] (σ : FirstKindInvolution K A)

/-- If `δ = x⁻¹ g x` and both `g` and `δ` are similitudes with the same central multiplier
`C`, then the Gram element `x σ(x)` commutes with `g`. -/
theorem commute_mul_involution_of_similitude (C : A) (hC : IsUnit C)
    (hCc : ∀ a, C * a = a * C) (g x δ : Aˣ) (hδ : (δ : A) = ↑x⁻¹ * g * x)
    (hg : σ (g : A) * g = C) (hδs : σ (δ : A) * δ = C) :
    (x : A) * σ x * g = g * ((x : A) * σ x) := by
  have h1 : (x : A) * δ = g * x := by
    rw [hδ, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  have h2 : σ (δ : A) * σ x = σ x * σ g := by
    have := congrArg σ h1
    rwa [σ.map_mul, σ.map_mul] at this
  have hδs' : (δ : A) * σ δ = C := by
    have hσδ : σ (δ : A) = C * ↑δ⁻¹ := by
      calc σ (δ : A) = σ δ * δ * ↑δ⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
        _ = C * ↑δ⁻¹ := by rw [hδs]
    rw [hσδ, ← mul_assoc, ← hCc, mul_assoc, Units.mul_inv, mul_one]
  have h3 : C * (σ (x : A) * g) = C * ((δ : A) * σ x) := by
    calc C * (σ (x : A) * g) = (δ : A) * σ δ * (σ x * g) := by rw [hδs']
      _ = δ * ((σ δ * σ x) * g) := by simp only [mul_assoc]
      _ = δ * (σ x * (σ g * g)) := by rw [h2]; simp only [mul_assoc]
      _ = δ * (σ x * C) := by rw [hg]
      _ = C * ((δ : A) * σ x) := by
        rw [← hCc (σ (x : A)), ← mul_assoc (δ : A) C, ← hCc (δ : A), mul_assoc]
  have h4 : σ (x : A) * g = δ * σ x := hC.mul_left_cancel h3
  rw [mul_assoc, h4, ← mul_assoc (x : A), h1, mul_assoc]

/-- If `γ` is a similitude with central multiplier `C` and `D σ(D)` commutes with `γ`, then
`D⁻¹ γ D` is a similitude with multiplier `C`. -/
theorem involution_conj_mul_conj_of_commute (C : A) (hCc : ∀ a, C * a = a * C) (γ D : Aˣ)
    (hγ : σ (γ : A) * γ = C) (hD : (D : A) * σ D * γ = γ * ((D : A) * σ D)) :
    σ ((D⁻¹ * γ * D : Aˣ) : A) * ((D⁻¹ * γ * D : Aˣ) : A) = C := by
  have hZ1 : (D : A) * σ D * (σ ↑D⁻¹ * ↑D⁻¹) = 1 := by
    rw [mul_assoc, ← mul_assoc (σ (D : A)), ← σ.map_mul, Units.inv_mul, σ.map_one, one_mul,
      Units.mul_inv]
  have hZ2 : (σ ↑D⁻¹ * ↑D⁻¹) * ((D : A) * σ D) = 1 := by
    rw [mul_assoc, ← mul_assoc (↑D⁻¹ : A), Units.inv_mul, one_mul, ← σ.map_mul, Units.mul_inv,
      σ.map_one]
  have hZγ : (σ ↑D⁻¹ * ↑D⁻¹) * (γ : A) = γ * (σ ↑D⁻¹ * ↑D⁻¹) := by
    set Y := (D : A) * σ D
    set Z := σ (↑D⁻¹ : A) * ↑D⁻¹
    calc Z * (γ : A) = Z * γ * (Y * Z) := by rw [hZ1, mul_one]
      _ = Z * (Y * γ) * Z := by rw [hD]; simp only [mul_assoc]
      _ = (Z * Y) * γ * Z := by simp only [mul_assoc]
      _ = γ * Z := by rw [hZ2, one_mul]
  calc σ ((D⁻¹ * γ * D : Aˣ) : A) * ((D⁻¹ * γ * D : Aˣ) : A)
      = σ (D : A) * σ γ * (σ ↑D⁻¹ * ↑D⁻¹) * γ * D := by
        simp only [Units.val_mul, σ.map_mul, mul_assoc]
    _ = σ (D : A) * (σ γ * γ) * (σ ↑D⁻¹ * ↑D⁻¹) * D := by
        rw [mul_assoc (σ (D : A) * σ γ) (σ ↑D⁻¹ * ↑D⁻¹), hZγ]
        simp only [mul_assoc]
    _ = C * (σ (D : A) * σ ↑D⁻¹) * (↑D⁻¹ * D) := by
        rw [hγ, ← hCc]
        simp only [mul_assoc]
    _ = C := by
        rw [← σ.map_mul, Units.inv_mul, σ.map_one, mul_one, mul_one]

/-- If `δ = x⁻¹ g x`, `t` commutes with `g` and `D σ(D) = t (x σ(x)) σ(t)`, then `δ` is
conjugate to `D⁻¹ g D` by the unitary element `u = D⁻¹ t x`. -/
theorem exists_unitary_conj_of_congruent (g δ x t D : Aˣ) (hδ : (δ : A) = ↑x⁻¹ * g * x)
    (ht : (t : A) * g = g * t) (hD : (D : A) * σ D = t * (x * σ x) * σ t) :
    ∃ u : Aˣ, (u : A) * σ u = 1 ∧ (δ : A) = ↑u⁻¹ * (↑D⁻¹ * g * D) * u := by
  refine ⟨D⁻¹ * t * x, ?_, ?_⟩
  · have h : ((D⁻¹ * t * x : Aˣ) : A) * σ ((D⁻¹ * t * x : Aˣ) : A) =
        ↑D⁻¹ * ((t : A) * (x * σ x) * σ t) * σ ↑D⁻¹ := by
      simp only [Units.val_mul, σ.map_mul, mul_assoc]
    rw [h, ← hD, ← mul_assoc, Units.inv_mul, one_mul, ← σ.map_mul, Units.inv_mul, σ.map_one]
  · have htg : (↑t⁻¹ : A) * (g * (t * x)) = g * x := by
      rw [← mul_assoc (g : A), ← ht, mul_assoc, Units.inv_mul_cancel_left]
    rw [hδ]
    simp only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left]
    rw [htg]

end Abstract

private theorem quadratic_isAbelianGalois (F E : Type u) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] : IsAbelianGalois F E := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsCyclic (E ≃ₐ[F] E) := isCyclic_of_prime_card (p := 2) (by
    rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two F E])
  exact IsAbelianGalois.of_isCyclic F E

section Transfer

variable {F P : Type u} [Field F] [Field P] [Algebra F P]
  (σ : FirstKindInvolution F P)

private def fixedFieldAut : P ≃ₐ[unitaryEmbeddingFixedField σ] P where
  toFun := σ
  invFun := σ
  left_inv := σ.apply_apply
  right_inv := σ.apply_apply
  map_mul' a b := (σ.map_mul a b).trans (mul_comm _ _)
  map_add' := σ.map_add
  commutes' k := (mem_unitaryEmbeddingFixedField σ _).mp k.2

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem exists_norm_factor {K : Type u} [Field K] [Algebra F K] [Algebra K P]
    [IsScalarTower F K P] [Algebra.IsQuadraticExtension K P] [Algebra.IsSeparable K P]
    (hconj : ∀ y : P, conjugation K P y = σ y)
    (R : Type u) [CommRing R] [Algebra F R] (x : K) (a : (R ⊗[F] K)ˣ)
    (z : ((K ⊗[F] R) ⊗[K] P)ˣ)
    (hz : x ⊗ₜ[F] (1 : R) = Algebra.TensorProduct.comm F R K (a : R ⊗[F] K) *
      Algebra.norm (K ⊗[F] R) (z : (K ⊗[F] R) ⊗[K] P)) :
    ∃ p : (R ⊗[F] P)ˣ, (1 : R) ⊗ₜ[F] algebraMap K P x =
      Algebra.TensorProduct.map (AlgHom.id R R) (IsScalarTower.toAlgHom F K P) a *
      ((p : R ⊗[F] P) * σ.baseChange R p) := by
  let S := K ⊗[F] R
  let T := S ⊗[K] P
  let e := UnitaryPoints.tensorEquiv F K P R
  let j : S →ₐ[S] T := Algebra.TensorProduct.includeLeft
  let c := tensorConjugation K P S
  let i : R ⊗[F] K →ₐ[R] R ⊗[F] P :=
    Algebra.TensorProduct.map (AlgHom.id R R) (IsScalarTower.toAlgHom F K P)
  let p := Units.map e.symm.toMonoidHom z
  have hbar (y : R ⊗[F] P) : e (σ.baseChange R y) = c (e y) := by
    induction y using TensorProduct.inductionOn with
    | tmul r y =>
      change ((1 : K) ⊗ₜ[F] r) ⊗ₜ[K] σ y = ((1 : K) ⊗ₜ[F] r) ⊗ₜ[K] conjugation K P y
      rw [hconj]
    | add y t hy ht => simp only [map_add, hy, ht]
  have hcoef (y : R ⊗[F] K) : e (i y) = j (Algebra.TensorProduct.comm F R K y) := by
    induction y using TensorProduct.inductionOn with
    | tmul r k =>
      change ((1 : K) ⊗ₜ[F] r) ⊗ₜ[K] algebraMap K P k = (k ⊗ₜ[F] r) ⊗ₜ[K] (1 : P)
      rw [Algebra.algebraMap_eq_smul_one (R := K) (A := P), ← TensorProduct.smul_tmul]
      congr 1
      simp [TensorProduct.smul_tmul', smul_eq_mul]
    | add y t hy ht => simp only [map_add, hy, ht]
  have hn : j (Algebra.norm S (z : T)) = (z : T) * c z := by
    let s := Algebra.TensorProduct.comm K S P
    let w := s (z : T)
    have hn' := includeRight_tensorNorm_quadratic w
    have hw : s.symm w = (z : T) := s.symm_apply_apply z
    have hq : s.symm (quadraticTensorConjugation w) = c z := by
      change s.symm (s (c (s.symm w))) = _
      rw [s.symm_apply_apply, hw]
    have hr := congrArg s.symm hn'
    change s.symm ((1 : P) ⊗ₜ[K] Algebra.norm S (s.symm w)) =
      s.symm (w * quadraticTensorConjugation w) at hr
    rw [map_mul, hw, hq] at hr
    exact hr
  refine ⟨p, e.injective ?_⟩
  change e (i ((1 : R) ⊗ₜ[F] x)) = e (i (a : R ⊗[F] K) * ((p : R ⊗[F] P) * σ.baseChange R p))
  simp only [map_mul, hbar, hcoef, Algebra.TensorProduct.comm_tmul]
  have hp : e (p : R ⊗[F] P) = (z : T) := e.apply_symm_apply _
  rw [hp, ← hn, ← map_mul, hz]

end Transfer

/-- **Rational representatives in a stable class of similitudes.** -/
theorem numberFieldUnitaryConjugateRepresentatives :
    NumberFieldUnitaryConjugateRepresentativesStatement.{u} := by
  classical
  intro F E B _ _ _ _ _ _ _ _ _ _ _ _ τ hτ γ c hγ δ hδ hconj hcof
  have : FiniteDimensional F E := .of_finrank_pos (by
    rw [Algebra.IsQuadraticExtension.finrank_eq_two F E]
    decide)
  have : FiniteDimensional F B := Module.Finite.trans E B
  -- the multiplier is nonzero, and `1 ⊗ γ` is a similitude everywhere
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hγ
    rcases mul_eq_zero.mp hγ with h | h
    · exact γ.ne_zero (τ.injective (h.trans τ.map_zero.symm))
    · exact γ.ne_zero h
  let g (v : Place F) : (placeCompletion F v ⊗[F] B)ˣ :=
    Units.map (Algebra.TensorProduct.includeRight :
      B →ₐ[F] placeCompletion F v ⊗[F] B).toMonoidHom γ
  have hgval (v : Place F) :
      (g v : placeCompletion F v ⊗[F] B) = (1 : placeCompletion F v) ⊗ₜ[F] (γ : B) := rfl
  have hgsim (v : Place F) : τ.baseChange (placeCompletion F v) (g v : placeCompletion F v ⊗[F] B) *
      (g v : placeCompletion F v ⊗[F] B) = algebraMap F (placeCompletion F v ⊗[F] B) c := by
    rw [hgval, FirstKindInvolution.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      hγ]
    exact (Algebra.TensorProduct.includeRight :
      B →ₐ[F] placeCompletion F v ⊗[F] B).commutes c
  -- local conjugators, unitary where possible
  have hxv : ∀ v : Place F, ∃ x : (placeCompletion F v ⊗[F] B)ˣ,
      (δ v : placeCompletion F v ⊗[F] B) =
        (x⁻¹ : (placeCompletion F v ⊗[F] B)ˣ) * ((1 : placeCompletion F v) ⊗ₜ[F] (γ : B)) * x ∧
      ((∃ u ∈ UnitaryPoints.unitaryPoints τ (placeCompletion F v),
        (δ v : placeCompletion F v ⊗[F] B) =
          (u⁻¹ : (placeCompletion F v ⊗[F] B)ˣ) * ((1 : placeCompletion F v) ⊗ₜ[F] (γ : B)) *
            u) →
        (x : placeCompletion F v ⊗[F] B) * τ.baseChange (placeCompletion F v) x = 1) := by
    intro v
    by_cases h : ∃ u ∈ UnitaryPoints.unitaryPoints τ (placeCompletion F v),
        (δ v : placeCompletion F v ⊗[F] B) =
          (u⁻¹ : (placeCompletion F v ⊗[F] B)ˣ) * ((1 : placeCompletion F v) ⊗ₜ[F] (γ : B)) * u
    · obtain ⟨u, hu, hδu⟩ := h
      exact ⟨u, hδu, fun _ => hu⟩
    · obtain ⟨x, hx⟩ := hconj v
      exact ⟨x, hx, fun h' => (h h').elim⟩
  choose xc hxδ hxU using hxv
  -- the Gram elements `m_v = x_v τ_v(x_v)`
  let m (v : Place F) : (placeCompletion F v ⊗[F] B)ˣ :=
    xc v * UnitaryEmbeddingReduction.involutionUnit (τ.baseChange (placeCompletion F v)) (xc v)
  have hmval (v : Place F) : (m v : placeCompletion F v ⊗[F] B) =
      xc v * τ.baseChange (placeCompletion F v) (xc v : placeCompletion F v ⊗[F] B) := rfl
  have hmτ (v : Place F) : τ.baseChange (placeCompletion F v) (m v : placeCompletion F v ⊗[F] B) =
      m v := by
    rw [hmval, FirstKindInvolution.map_mul, FirstKindInvolution.apply_apply]
  have hmg (v : Place F) : (m v : placeCompletion F v ⊗[F] B) *
      ((1 : placeCompletion F v) ⊗ₜ[F] (γ : B)) =
        ((1 : placeCompletion F v) ⊗ₜ[F] (γ : B)) * m v := by
    rw [hmval, ← hgval]
    exact commute_mul_involution_of_similitude (τ.baseChange (placeCompletion F v))
      (algebraMap F (placeCompletion F v ⊗[F] B) c)
      ((IsUnit.mk0 c hc0).map (algebraMap F (placeCompletion F v ⊗[F] B)))
      (fun a => Algebra.commutes c a) (g v) (xc v) (δ v) (hxδ v) (hgsim v) (hδ v)
  -- the bad finite places
  let good (w : FinitePlace F) : Prop :=
    ∃ u ∈ UnitaryPoints.unitaryPoints τ (placeCompletion F (.inr w)),
      (δ (.inr w) : placeCompletion F (.inr w) ⊗[F] B) =
        (u⁻¹ : (placeCompletion F (.inr w) ⊗[F] B)ˣ) *
          ((1 : placeCompletion F (.inr w)) ⊗ₜ[F] (γ : B)) * u
  have hfin : {w : FinitePlace F | ¬ good w}.Finite := Filter.eventually_cofinite.mp hcof
  let S := hfin.toFinset
  have hgoodS : ∀ w : FinitePlace F, w ∉ S → good w := fun w hw => by
    by_contra h
    exact hw (hfin.mem_toFinset.mpr h)
  -- a global symmetric element of the centralizer in the local classes at the bad places
  obtain ⟨s, hsV, hs0, hsloc⟩ := exists_symmetricCentralizer_approx τ (γ : B) S m hmτ hmg
  obtain ⟨hsτ, hsγ⟩ := (mem_symmetricCentralizer τ (γ : B)).mp hsV
  -- an involution-stable maximal subfield through `γ`, `τ γ` and `s`
  have hτγ : τ (γ : B) = algebraMap F B c * ↑γ⁻¹ := by
    rw [← hγ, mul_assoc, Units.mul_inv, mul_one]
  have hγτγ : Commute (γ : B) (τ γ) := by
    rw [hτγ]
    exact (show Commute (γ : B) (algebraMap F B c) from (Algebra.commutes c _).symm).mul_right
      (Commute.refl (γ : B)).units_inv_right
  have hsγ' : Commute s (γ : B) := hsγ
  have hsτγ : Commute s (τ γ) := by
    rw [hτγ]
    exact (show Commute s (algebraMap F B c) from (Algebra.commutes c _).symm).mul_right
      hsγ'.units_inv_right
  let s₀ : Set B := {(γ : B), τ γ, s}
  have hs₀c : ∀ a ∈ s₀, ∀ b ∈ s₀, a * b = b * a := by
    have key : ∀ a ∈ s₀, ∀ b ∈ s₀, Commute a b := by
      simp only [s₀, Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) <;>
        first
        | exact Commute.refl _
        | exact hγτγ
        | exact hγτγ.symm
        | exact hsγ'
        | exact hsγ'.symm
        | exact hsτγ
        | exact hsτγ.symm
    exact fun a ha b hb => (key a ha b hb).eq
  have hs₀τ : ∀ a ∈ s₀, τ a ∈ s₀ := by
    simp only [s₀, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro a (rfl | rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (τ.apply_apply _)
    · exact Or.inr (Or.inr hsτ)
  obtain ⟨P, _, _, _, _, _, σ, ε, hσ, hdim, hτε, hrange⟩ :=
    exists_stable_maximalSubfield τ hτ s₀ hs₀τ hs₀c
  obtain ⟨pγ, hpγ⟩ := hrange (Set.mem_insert _ _)
  obtain ⟨ps, hps⟩ := hrange (show s ∈ s₀ by simp [s₀])
  have hεinj : Function.Injective ε := ε.toRingHom.injective
  have hσps : σ ps = ps := hεinj (by rw [← hτε, hps, hsτ])
  -- the fixed field and the norm class argument
  let K := unitaryEmbeddingFixedField σ
  let : FiniteDimensional F P := Module.Finite.trans E P
  let : NumberField E := NumberField.of_module_finite F E
  let : NumberField P := NumberField.of_module_finite F P
  let : NumberField K := NumberField.of_module_finite F K
  have hne : ∃ y : P, σ y ≠ y := by
    by_contra! h
    apply conjugation_ne_one F E
    ext e
    exact (algebraMap E P).injective ((hσ e).symm.trans (h _))
  let : Algebra.IsQuadraticExtension K P := ⟨unitaryEmbeddingFixedField_finrank σ hne⟩
  let : IsAbelianGalois F E := quadratic_isAbelianGalois F E
  let : IsAbelianGalois K P := quadratic_isAbelianGalois K P
  let eK := unitaryEmbeddingFixedFieldTensorEquiv σ hσ
  have he (k : K) : eK ((1 : E) ⊗ₜ[F] k) = K.val k := by
    rw [unitaryEmbeddingFixedFieldTensorEquiv_tmul, map_one, one_mul]
    rfl
  let ρ : (P ≃ₐ[K] P) →* (E ≃ₐ[F] E) :=
    (AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom F)
  have hρ : ρ (fixedFieldAut σ) = conjugation F E := by
    ext e
    apply (algebraMap E P).injective
    exact (AlgEquiv.restrictNormal_commutes ((fixedFieldAut σ).restrictScalars F) E e).trans
      (hσ e)
  have hσ₁ : fixedFieldAut σ ≠ 1 := by
    intro h
    exact conjugation_ne_one F E (hρ.symm.trans (by rw [h, map_one]))
  have hconj : conjugation K P = fixedFieldAut σ := (conjugation_unique K P _ hσ₁).symm
  have hρinj : Function.Injective ρ := (injective_iff_map_eq_one ρ).mpr (by
    intro s hs
    by_contra hs₁
    rw [conjugation_unique K P s hs₁, hconj, hρ] at hs
    exact conjugation_ne_one F E hs)
  let εv (v : Place F) : placeCompletion F v ⊗[F] P →ₐ[placeCompletion F v]
      placeCompletion F v ⊗[F] B :=
    Algebra.TensorProduct.map (AlgHom.id (placeCompletion F v) (placeCompletion F v))
      (ε.restrictScalars F)
  have hτεv (v : Place F) (y : placeCompletion F v ⊗[F] P) :
      τ.baseChange (placeCompletion F v) (εv v y) = εv v (σ.baseChange (placeCompletion F v) y) := by
    induction y using TensorProduct.inductionOn with
    | tmul r p =>
      change τ.baseChange (placeCompletion F v) (r ⊗ₜ[F] ε p) = r ⊗ₜ[F] ε (σ p)
      rw [FirstKindInvolution.baseChange_tmul, hτε]
    | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hγεv (v : Place F) : (1 : placeCompletion F v) ⊗ₜ[F] (γ : B) =
      εv v ((1 : placeCompletion F v) ⊗ₜ[F] pγ) := by
    change _ = (1 : placeCompletion F v) ⊗ₜ[F] ε pγ
    rw [hpγ]
  let U (v : Place F) (a : (placeCompletion F v ⊗[F] K)ˣ) := ∃ t : (placeCompletion F v ⊗[F] B)ˣ,
    (t : placeCompletion F v ⊗[F] B) * ((1 : placeCompletion F v) ⊗ₜ[F] (γ : B)) =
      ((1 : placeCompletion F v) ⊗ₜ[F] (γ : B)) * t ∧
    εv v (unitaryEmbeddingFixedInclusion σ (placeCompletion F v) a) =
      (t : placeCompletion F v ⊗[F] B) * m v *
        τ.baseChange (placeCompletion F v) (t : placeCompletion F v ⊗[F] B)
  have hU1 : ∀ w : FinitePlace F, good w → U (.inr w) 1 := by
    intro w hw
    refine ⟨1, by simp, ?_⟩
    have h1 : εv (.inr w) (unitaryEmbeddingFixedInclusion σ (placeCompletion F (.inr w))
        ((1 : (placeCompletion F (.inr w) ⊗[F] K)ˣ) : placeCompletion F (.inr w) ⊗[F] K)) = 1 :=
      ((εv (.inr w)).comp (unitaryEmbeddingFixedInclusion σ (placeCompletion F (.inr w)))).map_one
    rw [h1, Units.val_one, FirstKindInvolution.map_one, one_mul, mul_one, hmval,
      hxU (.inr w) hw]
  let ks : K := ⟨ps, (mem_unitaryEmbeddingFixedField σ ps).mpr hσps⟩
  have hks : ks ≠ 0 := by
    intro h
    apply hs0
    rw [← hps]
    have : ps = 0 := congrArg Subtype.val h
    rw [this, map_zero]
  let as (v : Place F) : (placeCompletion F v ⊗[F] K)ˣ :=
    Units.map (Algebra.TensorProduct.includeRight :
      K →ₐ[F] placeCompletion F v ⊗[F] K).toMonoidHom (Units.mk0 ks hks)
  have has (v : Place F) : εv v (unitaryEmbeddingFixedInclusion σ (placeCompletion F v) (as v)) =
      (1 : placeCompletion F v) ⊗ₜ[F] s := by
    change (1 : placeCompletion F v) ⊗ₜ[F] ε ps = _
    rw [hps]
  have hsol (v : Place F) : ∃ a, U v a ∧ (U v 1 → a = 1) := by
    by_cases h : U v 1
    · exact ⟨1, h, fun _ => rfl⟩
    · refine ⟨as v, ?_, fun h' => (h h').elim⟩
      have hvS : ∀ w, v = .inr w → w ∈ S := by
        rintro w rfl
        by_contra hwS
        exact h (hU1 w (hgoodS w hwS))
      have hunit : IsUnit ((1 : placeCompletion F v) ⊗ₜ[F] s) :=
        (isUnit_iff_ne_zero.mpr hs0).map
          (Algebra.TensorProduct.includeRight : B →ₐ[F] placeCompletion F v ⊗[F] B)
      obtain ⟨t, ht, hts⟩ := hsloc v hvS hunit
      exact ⟨t, ht, by rw [has]; exact hts⟩
  choose a hU hOne using hsol
  have ha : ∀ᶠ w : FinitePlace F in cofinite, a (.inr w) = 1 := by
    filter_upwards [hcof] with w hw
    exact hOne (.inr w) (hU1 w hw)
  have hcomp (v : Place F) (b : placeCompletion F v ⊗[F] K) :
      εv v (unitaryEmbeddingFixedInclusion σ (placeCompletion F v) b) =
      Algebra.TensorProduct.map (AlgHom.id (placeCompletion F v) (placeCompletion F v))
        ((ε.restrictScalars F).comp K.val) b := by
    induction b using TensorProduct.inductionOn with
    | tmul r k => rfl
    | add b₁ b₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  obtain ⟨d, _, hd⟩ := unitaryEmbeddingNormObstruction F E B K P τ hτ hdim ε eK K.val he 1
    (by rw [Units.val_one, FirstKindInvolution.map_one])
  have hnorm (v : Place F) : ∃ b : (placeCompletion F v ⊗[F] E)ˣ,
      Algebra.norm (placeCompletion F v) (b : placeCompletion F v ⊗[F] E) =
        algebraMap F (placeCompletion F v) (d : F) *
          Algebra.norm (placeCompletion F v) (a v : placeCompletion F v ⊗[F] K) := by
    obtain ⟨t, -, ht⟩ := hU v
    rw [hcomp] at ht
    have hh : ((1 : placeCompletion F v) ⊗ₜ[F] ((1 : Bˣ) : B)) *
        Algebra.TensorProduct.map (AlgHom.id (placeCompletion F v) (placeCompletion F v))
          ((ε.restrictScalars F).comp K.val) (a v : placeCompletion F v ⊗[F] K) =
        ((t * xc v : (placeCompletion F v ⊗[F] B)ˣ) : placeCompletion F v ⊗[F] B) *
          τ.baseChange (placeCompletion F v)
            ((t * xc v : (placeCompletion F v ⊗[F] B)ˣ) : placeCompletion F v ⊗[F] B) := by
      rw [Units.val_one, ← Algebra.TensorProduct.one_def, one_mul, ht, hmval]
      simp only [Units.val_mul, FirstKindInvolution.map_mul, mul_assoc]
    obtain ⟨b, hb⟩ := hd (placeCompletion F v) (a v) (t * xc v) hh
    exact ⟨Units.map (Algebra.TensorProduct.comm F E (placeCompletion F v)).toMonoidHom b, hb⟩
  obtain ⟨z₀, hz₀⟩ := prescribedTensorNormClasses F E K P hρinj d a ha hnorm
  -- the global symmetric element `y = ε(z₀)` of the centralizer of `γ`
  set y : B := ε ((z₀ : K) : P) with hy
  have hyτ : τ y = y := by
    rw [hy, hτε, (mem_unitaryEmbeddingFixedField σ _).mp (z₀ : K).2]
  have hy0 : y ≠ 0 := by
    rw [hy]
    exact hεinj.ne_iff' (map_zero ε) |>.mpr
      ((algebraMap K P).injective.ne (Units.ne_zero z₀) |>.trans_eq (map_zero _))
  have hyγ : y * γ = γ * y := by
    rw [hy, ← hpγ, ← map_mul, mul_comm, map_mul]
  have hyloc (v : Place F) : ∃ t : (placeCompletion F v ⊗[F] B)ˣ,
      (t : placeCompletion F v ⊗[F] B) * ((1 : placeCompletion F v) ⊗ₜ[F] (γ : B)) =
        ((1 : placeCompletion F v) ⊗ₜ[F] (γ : B)) * t ∧
      (1 : placeCompletion F v) ⊗ₜ[F] y =
        (t : placeCompletion F v ⊗[F] B) * m v *
          τ.baseChange (placeCompletion F v) (t : placeCompletion F v ⊗[F] B) := by
    obtain ⟨z, hz⟩ := hz₀ v
    obtain ⟨q, hq⟩ := exists_norm_factor (K := K) σ (fun y => DFunLike.congr_fun hconj y)
      (placeCompletion F v) (z₀ : K) (a v) z hz
    change (1 : placeCompletion F v) ⊗ₜ[F] ((z₀ : K) : P) =
      unitaryEmbeddingFixedInclusion σ (placeCompletion F v) (a v) *
        ((q : placeCompletion F v ⊗[F] P) * σ.baseChange (placeCompletion F v) q) at hq
    obtain ⟨t, ht, hta⟩ := hU v
    let Q : (placeCompletion F v ⊗[F] B)ˣ := Units.map (εv v).toMonoidHom q
    have hQ : (Q : placeCompletion F v ⊗[F] B) = εv v q := rfl
    have hcommQ : εv v (unitaryEmbeddingFixedInclusion σ (placeCompletion F v) (a v)) * εv v q =
        εv v q * εv v (unitaryEmbeddingFixedInclusion σ (placeCompletion F v) (a v)) := by
      rw [← map_mul, mul_comm, map_mul]
    have hQγ : εv v q * ((1 : placeCompletion F v) ⊗ₜ[F] (γ : B)) =
        ((1 : placeCompletion F v) ⊗ₜ[F] (γ : B)) * εv v q := by
      rw [hγεv, ← map_mul, mul_comm, map_mul]
    refine ⟨Q * t, ?_, ?_⟩
    · rw [Units.val_mul, hQ, mul_assoc, ht, ← mul_assoc, hQγ, mul_assoc]
    · calc (1 : placeCompletion F v) ⊗ₜ[F] y
          = εv v ((1 : placeCompletion F v) ⊗ₜ[F] ((z₀ : K) : P)) := rfl
        _ = εv v (unitaryEmbeddingFixedInclusion σ (placeCompletion F v) (a v)) *
              (εv v q * τ.baseChange (placeCompletion F v) (εv v q)) := by
            rw [hq, map_mul, map_mul, hτεv]
        _ = εv v q * ((t : placeCompletion F v ⊗[F] B) * m v *
              τ.baseChange (placeCompletion F v) (t : placeCompletion F v ⊗[F] B)) *
              τ.baseChange (placeCompletion F v) (εv v q) := by
            rw [← mul_assoc, hcommQ, hta]
        _ = ((Q * t : (placeCompletion F v ⊗[F] B)ˣ) : placeCompletion F v ⊗[F] B) * m v *
              τ.baseChange (placeCompletion F v)
                ((Q * t : (placeCompletion F v ⊗[F] B)ˣ) : placeCompletion F v ⊗[F] B) := by
            simp only [Units.val_mul, hQ, FirstKindInvolution.map_mul, mul_assoc]
  -- Landherr's theorem writes `y = D τ(D)` globally
  obtain ⟨D, hD⟩ := numberFieldLandherr F E B τ hτ (Units.mk0 y hy0) hyτ (fun v => by
    obtain ⟨t, -, ht⟩ := hyloc v
    refine ⟨t * xc v, ?_⟩
    change (1 : placeCompletion F v) ⊗ₜ[F] y = _
    rw [ht, hmval, Units.val_mul, FirstKindInvolution.map_mul]
    simp only [mul_assoc])
  change y = (D : B) * τ D at hD
  refine ⟨D, involution_conj_mul_conj_of_commute τ (algebraMap F B c)
    (fun a => Algebra.commutes c a) γ D hγ (by rw [← hD]; exact hyγ), fun v => ?_⟩
  obtain ⟨t, ht, hty⟩ := hyloc v
  let Dv : (placeCompletion F v ⊗[F] B)ˣ :=
    Units.map (Algebra.TensorProduct.includeRight :
      B →ₐ[F] placeCompletion F v ⊗[F] B).toMonoidHom D
  have hDv : (Dv : placeCompletion F v ⊗[F] B) *
      τ.baseChange (placeCompletion F v) (Dv : placeCompletion F v ⊗[F] B) =
        (t : placeCompletion F v ⊗[F] B) *
          ((xc v : placeCompletion F v ⊗[F] B) *
            τ.baseChange (placeCompletion F v) (xc v : placeCompletion F v ⊗[F] B)) *
          τ.baseChange (placeCompletion F v) (t : placeCompletion F v ⊗[F] B) := by
    change (1 : placeCompletion F v) ⊗ₜ[F] (D : B) *
      τ.baseChange (placeCompletion F v) ((1 : placeCompletion F v) ⊗ₜ[F] (D : B)) = _
    rw [FirstKindInvolution.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← hD,
      hty, hmval]
  obtain ⟨u, hu, hδu⟩ := exists_unitary_conj_of_congruent (τ.baseChange (placeCompletion F v))
    (g v) (δ v) (xc v) t Dv (hxδ v) ht hDv
  refine ⟨u, hu, ?_⟩
  rw [hδu]
  congr 2
  change ((1 : placeCompletion F v) ⊗ₜ[F] ((D⁻¹ : Bˣ) : B)) *
      ((1 : placeCompletion F v) ⊗ₜ[F] (γ : B)) * ((1 : placeCompletion F v) ⊗ₜ[F] (D : B)) =
    (1 : placeCompletion F v) ⊗ₜ[F] (((D⁻¹ : Bˣ) : B) * γ * D)
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul]

end Langlands.CentralSimple
