import Langlands.Representation.Clifford.Coinduction
import Langlands.BushnellKutzko.ExtensionCharacter
import Langlands.Representation.Finite.MackeyPairing
import Langlands.Representation.Smooth.Transfer.PullbackProof

/-! # Degree and occurrence in coinduction at finite index -/

noncomputable section

namespace Langlands.BushnellKutzko

open Representation Langlands.FiniteRep Langlands.FiniteRep.InducedCharacter
open Langlands.Geometric

universe uG uV uW

variable {G : Type uG} [Group G] {P Q : Subgroup G}
  {V : Type uV} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

private def coordinateRepresentation {J : Type*} [Group J] {Y : Type*}
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y] (ρ : Representation ℂ J Y) :
    Representation ℂ J (Fin (Module.finrank ℂ Y) → ℂ) :=
  (Module.finBasis ℂ Y).equivFun.conjRingEquiv.toMonoidHom.comp ρ

private def coordinateRepresentationEquiv {J : Type*} [Group J] {Y : Type*}
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y] (ρ : Representation ℂ J Y) :
    ρ.Equiv (coordinateRepresentation ρ) :=
  Representation.Equiv.mk (Module.finBasis ℂ Y).equivFun fun g => by
    apply LinearMap.ext
    intro v
    change (Module.finBasis ℂ Y).equivFun (ρ g v) = (Module.finBasis ℂ Y).equivFun
      (ρ g ((Module.finBasis ℂ Y).equivFun.symm ((Module.finBasis ℂ Y).equivFun v)))
    rw [LinearEquiv.symm_apply_apply]

/-- Finite-index coinduction of a finite-dimensional representation has finite-dimensional
carrier. -/
theorem finiteDimensional_coind_of_finiteIndex [P.FiniteIndex] (σ : Representation ℂ P W) :
    FiniteDimensional ℂ (coindV P.subtype σ) := by
  let e := (Langlands.Clifford.coindEquivOfEquiv _ (coordinateRepresentationEquiv σ)).toLinearEquiv.trans
    (coordEquiv P (FDRep.of (coordinateRepresentation σ)))
  let : Finite (RightCoset P) :=
    Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel P).symm
  exact FiniteDimensional.of_injective e.toLinearMap e.injective

/-- The degree of finite-index coinduction is the subgroup index times the inducing degree. -/
theorem finrank_coind_of_finiteIndex [P.FiniteIndex] (σ : Representation ℂ P W) :
    Module.finrank ℂ (coindV P.subtype σ) = P.index * Module.finrank ℂ W := by
  let : Finite (RightCoset P) :=
    Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel P).symm
  let : Fintype (RightCoset P) := Fintype.ofFinite _
  let e := (Langlands.Clifford.coindEquivOfEquiv _ (coordinateRepresentationEquiv σ)).toLinearEquiv.trans
    (coordEquiv P (FDRep.of (coordinateRepresentation σ)))
  exact e.finrank_eq.trans (by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, natCard_rightCoset]
    exact congrArg (P.index * ·) (coordinateRepresentationEquiv σ).toLinearEquiv.finrank_eq.symm)

omit [FiniteDimensional ℂ W] in
/-- Coinduction from a smooth representation of an open finite-index subgroup
is smooth. A common open stabilizer is obtained from finitely many coset values. -/
theorem isSmooth_coind_of_finiteIndex [TopologicalSpace G] [IsTopologicalGroup G]
    [P.FiniteIndex] (σ : Representation ℂ P W) (hP : IsOpen (P : Set G))
    (hσ : IsSmooth σ) : IsSmooth (coind P.subtype σ) := by
  classical
  intro f
  let C := RightCoset P
  let : Finite C := Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel P).symm
  choose U hU using fun q : C => hσ (f.val q.out)
  let U' (q : C) : OpenSubgroup G :=
    ⟨(U q).toSubgroup.map P.subtype, hP.isOpenMap_subtype_val _ (U q).isOpen⟩
  let U'' (q : C) : OpenSubgroup G :=
    (U' q).comap (MulAut.conj q.out).toMonoidHom (by
      change Continuous (fun x : G => q.out * x * q.out⁻¹)
      fun_prop)
  let K := OpenSubgroup.iInfOfFinite U''
  refine ⟨K, ?_⟩
  intro k
  apply Subtype.ext
  funext x
  change f.val (x * k) = f.val x
  let q : C := rightCoset P x
  let a : P := factor P x q rfl
  have ha : (a : G) * q.out = x := factor_mul_out P x q rfl
  have hk : (k : G) ∈ U'' q := OpenSubgroup.iInfOfFinite_le U'' q k.2
  obtain ⟨b, hb, hb'⟩ : q.out * (k : G) * q.out⁻¹ ∈ (U q).toSubgroup.map P.subtype := hk
  have he : (b : G) * q.out = q.out * (k : G) := by
    change (b : G) = q.out * (k : G) * q.out⁻¹ at hb'
    rw [hb', inv_mul_cancel_right]
  have hf : σ b (f.val q.out) = f.val q.out := hU q ⟨b, hb⟩
  calc
    f.val (x * k) = f.val (((a * b : P) : G) * q.out) := by
      rw [← ha, Subgroup.coe_mul, mul_assoc, ← he, mul_assoc]
    _ = σ (a * b) (f.val q.out) := f.property (a * b) q.out
    _ = σ a (f.val q.out) := by rw [map_mul, Module.End.mul_apply, hf]
    _ = f.val x := by rw [← ha]; exact (f.property a q.out).symm

private def mackeyIntertwiner (σ : FDRep ℂ P) (ρ : FDRep ℂ Q)
    {x : G} (f : intertwiningSpace ρ.ρ σ.ρ x) :
    MackeyIntertwining P Q ρ σ x :=
  ⟨f.toLinearMap, fun d => by
    let n : intertwiningDomain Q P x :=
      ⟨stabilizerToInducing P Q x d, by
        change x * (stabilizerToInducing P Q x d : G) * x⁻¹ ∈ Q
        rw [stabilizerToInducing_apply]
        simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using d.val.2,
        (stabilizerToInducing P Q x d).2⟩
    have hn : intertwiningDomainConj Q P x n = d.val := by
      apply Subtype.ext
      simp only [coe_intertwiningDomainConj, n, stabilizerToInducing_apply]
      group
    have hn' : intertwiningDomainIncl Q P x n = stabilizerToInducing P Q x d :=
      Subtype.ext rfl
    have he := f.isIntertwining' n
    change f.toLinearMap ∘ₗ ρ.ρ (intertwiningDomainConj Q P x n) =
      σ.ρ (intertwiningDomainIncl Q P x n) ∘ₗ f.toLinearMap at he
    rw [hn, hn'] at he
    exact he⟩

private theorem exists_intertwiner_to_coind_of_intertwines_small
    {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    (ρ : Representation ℂ Q X) (σ : Representation ℂ P Y)
    {x : G} (hx : Intertwines ρ σ x) :
    ∃ F : ρ.IntertwiningMap ((Representation.coind P.subtype σ).comp Q.subtype), F ≠ 0 := by
  classical
  obtain ⟨f, hf⟩ := hx
  let U := FDRep.of ρ
  let T := FDRep.of σ
  let D := DoubleCoset.Quotient (Q : Set G) (P : Set G)
  let d₀ : D := DoubleCoset.mk Q P x
  let s (d : D) : G := if d = d₀ then x else d.out
  have hs₀ : s d₀ = x := ite_eq_left rfl
  have hs (d : D) : DoubleCoset.mk Q P (s d) = d := by
    by_cases hd : d = d₀
    · rw [hd, hs₀]
    · exact (congrArg (DoubleCoset.mk Q P) (ite_eq_right hd)).trans (DoubleCoset.out_eq' d)
  have hbij : Function.Bijective (fun d : D => DoubleCoset.mk Q P (s d)) := by
    rw [show (fun d : D => DoubleCoset.mk Q P (s d)) = id from funext hs]
    exact Function.bijective_id
  have existsEntry (y : G) (hy : y = x) :
      ∃ L : MackeyIntertwining P Q U T y, L ≠ 0 := by
    subst y
    refine ⟨mackeyIntertwiner T U f, ?_⟩
    intro h
    apply hf
    apply IntertwiningMap.ext
    exact congrArg (fun m : MackeyIntertwining P Q U T x => m.toLinearMap) h
  obtain ⟨L, hL⟩ := existsEntry (s d₀) hs₀
  let e := mackeyIntertwiningEquiv P Q U T s hbij
  let c : ∀ d : D, MackeyIntertwining P Q U T (s d) :=
    Function.update (fun _ => 0) d₀ L
  have hc : c ≠ 0 := by
    intro h
    apply hL
    simpa only [c, Function.update_self, Pi.zero_apply] using congrFun h d₀
  exact ⟨e.symm c, fun h => hc (e.symm.map_eq_zero_iff.mp h)⟩

/-- A nonzero intertwiner at a double coset gives a nonzero map into the
restriction of the coinduction. -/
theorem exists_intertwiner_to_coind_of_intertwines
    (ρ : Representation ℂ Q V) (σ : Representation ℂ P W)
    {x : G} (hx : Intertwines ρ σ x) :
    ∃ F : ρ.IntertwiningMap ((coind P.subtype σ).comp Q.subtype), F ≠ 0 := by
  obtain ⟨f, hf⟩ := hx
  let e₁ := coordinateRepresentationEquiv ρ
  let e₂ := coordinateRepresentationEquiv σ
  let a := compRepresentationEquiv e₁ (intertwiningDomainConj Q P x)
  let b := compRepresentationEquiv e₂ (intertwiningDomainIncl Q P x)
  let f' := b.toIntertwiningMap.comp (f.comp a.symm.toIntertwiningMap)
  have hf' : f' ≠ 0 := by
    intro h
    apply hf
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    change f v = 0
    apply b.injective
    change b (f v) = b 0
    have hz := congrArg (fun m => m (a v)) h
    change b (f (a.symm (a v))) = 0 at hz
    rw [a.symm_apply_apply] at hz
    rw [map_zero, hz]
  obtain ⟨F, hF⟩ := exists_intertwiner_to_coind_of_intertwines_small
    (coordinateRepresentation ρ) (coordinateRepresentation σ) ⟨f', hf'⟩
  let c := compRepresentationEquiv (Langlands.Clifford.coindEquivOfEquiv _ e₂).symm Q.subtype
  refine ⟨c.toIntertwiningMap.comp (F.comp e₁.toIntertwiningMap), fun h => hF ?_⟩
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  change F v = 0
  apply c.injective
  change c (F v) = c 0
  have hz := congrArg (fun m => m (e₁.symm v)) h
  change c (F (e₁ (e₁.symm v))) = 0 at hz
  rw [e₁.apply_symm_apply] at hz
  rw [map_zero, hz]

private def intertwinerOfMackey (σ : FDRep ℂ P) (ρ : FDRep ℂ Q) {x : G}
    (L : MackeyIntertwining P Q ρ σ x) : intertwiningSpace ρ.ρ σ.ρ x :=
  ⟨L.toLinearMap, fun n => by
    let d : orbitStabilizer P Q x :=
      ⟨intertwiningDomainConj Q P x n, by
        change x⁻¹ * (x * (n : G) * x⁻¹) * x⁻¹⁻¹ ∈ P
        rw [show x⁻¹ * (x * (n : G) * x⁻¹) * x⁻¹⁻¹ = n by group]
        exact n.2.2⟩
    have hd : stabilizerToInducing P Q x d = intertwiningDomainIncl Q P x n := by
      apply Subtype.ext
      rw [stabilizerToInducing_apply]
      change x⁻¹ * (x * (n : G) * x⁻¹) * x = n
      group
    have he := L.isIntertwining' d
    change L.toLinearMap ∘ₗ ρ.ρ (intertwiningDomainConj Q P x n) =
      σ.ρ (stabilizerToInducing P Q x d) ∘ₗ L.toLinearMap at he
    rw [hd] at he
    exact he⟩

private theorem exists_intertwines_of_intertwiner_to_coind_small
    {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    (ρ : Representation ℂ Q X) (σ : Representation ℂ P Y)
    (F : ρ.IntertwiningMap ((Representation.coind P.subtype σ).comp Q.subtype)) (hF : F ≠ 0) :
    ∃ x : G, Intertwines ρ σ x := by
  classical
  let U := FDRep.of ρ
  let T := FDRep.of σ
  let D := DoubleCoset.Quotient (Q : Set G) (P : Set G)
  let s (d : D) : G := d.out
  have hbij : Function.Bijective (fun d : D => DoubleCoset.mk Q P (s d)) := by
    rw [show (fun d : D => DoubleCoset.mk Q P (s d)) = id from funext fun d => DoubleCoset.out_eq' d]
    exact Function.bijective_id
  let e := mackeyIntertwiningEquiv P Q U T s hbij
  have hne : e F ≠ 0 := fun h => hF (e.map_eq_zero_iff.mp h)
  obtain ⟨d, hd⟩ : ∃ d, e F d ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  refine ⟨s d, intertwinerOfMackey T U (e F d), fun h => hd ?_⟩
  apply IntertwiningMap.ext
  exact congrArg (fun m : intertwiningSpace ρ σ (s d) => m.toLinearMap) h

/-- A nonzero map into the restriction of a coinduction comes from an intertwiner at some
double coset. -/
theorem exists_intertwines_of_intertwiner_to_coind
    (ρ : Representation ℂ Q V) (σ : Representation ℂ P W)
    (F : ρ.IntertwiningMap ((coind P.subtype σ).comp Q.subtype)) (hF : F ≠ 0) :
    ∃ x : G, Intertwines ρ σ x := by
  let e₁ := coordinateRepresentationEquiv ρ
  let e₂ := coordinateRepresentationEquiv σ
  let c := compRepresentationEquiv (Langlands.Clifford.coindEquivOfEquiv _ e₂) Q.subtype
  let F' := c.toIntertwiningMap.comp (F.comp e₁.symm.toIntertwiningMap)
  have hF' : F' ≠ 0 := by
    intro h
    apply hF
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    change F v = 0
    apply c.injective
    change c (F v) = c 0
    have hz := congrArg (fun m => m (e₁ v)) h
    change c (F (e₁.symm (e₁ v))) = 0 at hz
    rw [e₁.symm_apply_apply] at hz
    rw [map_zero, hz]
  obtain ⟨x, f, hf⟩ := exists_intertwines_of_intertwiner_to_coind_small
    (coordinateRepresentation ρ) (coordinateRepresentation σ) F' hF'
  let a := compRepresentationEquiv e₁ (intertwiningDomainConj Q P x)
  let b := compRepresentationEquiv e₂ (intertwiningDomainIncl Q P x)
  refine ⟨x, b.symm.toIntertwiningMap.comp (f.comp a.toIntertwiningMap), fun h => hf ?_⟩
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  change f v = 0
  apply b.symm.injective
  change b.symm (f v) = b.symm 0
  have hz := congrArg (fun m => m (a.symm v)) h
  change b.symm (f (a (a.symm v))) = 0 at hz
  rw [a.apply_symm_apply] at hz
  rw [map_zero, hz]

end Langlands.BushnellKutzko
