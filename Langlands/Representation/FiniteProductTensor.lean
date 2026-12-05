import Langlands.Representation.Clifford.TensorFactor
import Langlands.Representation.Mirabolic.MixedProducts
import Langlands.Representation.Smooth.Factorization.TwoFactorExistenceProof
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.RepresentationTheory.FDRep

/-! # Finite-dimensional irreducibles of a finite product of groups -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct
open Representation

namespace Langlands

universe uI uG uH uV

open TwoFactorExistence in
private theorem exists_binaryTensorEquiv
    {G : Type uG} {H : Type uH} [Group G] [Group H]
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ (G × H) W) [ρ.IsIrreducible] :
    ∃ (U : FDRep ℂ G) (V : FDRep ℂ H),
      Representation.IsIrreducible U.ρ ∧ Representation.IsIrreducible V.ρ ∧
      Nonempty (Representation.Equiv (MixedProductTensor.external U.ρ V.ρ) ρ) := by
  classical
  have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (G × H)) ρ.asModule
  let : Nontrivial W := ρ.asModuleEquiv.symm.surjective.nontrivial
  have hTop : (⊤ : Subrepresentation (first ρ)) ≠ ⊥ := by
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    intro h
    exact hw (mem_bot_iff.mp (h ▸ mem_top (σ := first ρ) w))
  obtain ⟨U, _, hU⟩ := Clifford.exists_isAtom_le (first ρ) hTop
  have hUi := FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom U hU
  let := hUi
  have hS (f : U.toRepresentation.IntertwiningMap U.toRepresentation) :
      ∃ c : ℂ, f = c • IntertwiningMap.id U.toRepresentation := by
    obtain ⟨c, hc⟩ :=
      Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 f
    exact ⟨c, hc.symm⟩
  obtain ⟨w, hw, hw0⟩ := exists_ne_zero_of_ne_bot hU.1
  let u : U.toSubmodule := ⟨w, hw⟩
  have hu : u ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
  let : FiniteDimensional ℂ (Mult U) := FiniteDimensional.of_injective (evalAt U u)
    (evalAt_injective U hu)
  exact ⟨FDRep.of U.toRepresentation, FDRep.of (multRep U), hUi,
    isIrreducible_multRep U hS hu,
    ⟨(evalHom U).ofBijective ⟨eval_injective U hS,
      eval_surjective U u (subtypeHom U) hw0⟩⟩⟩

/-- Split a product of groups into the factor at `i` and the product over its complement. -/
def finiteProductSplitAt {I : Type uI} [DecidableEq I]
    (G : I → Type uG) [∀ i, Group (G i)] (i : I) :
    (∀ j, G j) ≃* (G i × ∀ j : {j // j ≠ i}, G j) where
  toEquiv := Equiv.piSplitAt i G
  map_mul' _ _ := rfl

private theorem cast_apply_action {G : Type uG} [Group G]
    {U V : FDRep ℂ G} (h : U = V) (g : G) (x : U) :
    LinearEquiv.cast (R := ℂ) (M := fun P : FDRep ℂ G => (P : Type)) h (U.ρ g x) =
      V.ρ g (LinearEquiv.cast (R := ℂ) (M := fun P : FDRep ℂ G => (P : Type)) h x) := by
  subst V
  rfl

private theorem conj_eq_of_tprod {I : Type uI} {V : I → Type uV}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    {W : Type uV} [AddCommGroup W] [Module ℂ W]
    (T : (⨂[ℂ] i, V i) ≃ₗ[ℂ] W) (f : ∀ i, Module.End ℂ (V i)) (A : Module.End ℂ W)
    (h : ∀ x : ∀ i, V i, T (⨂ₜ[ℂ] i, f i (x i)) = A (T (⨂ₜ[ℂ] i, x i))) :
    T.conj (PiTensorProduct.map f) = A := by
  have hcomp : T.toLinearMap ∘ₗ PiTensorProduct.map f = A ∘ₗ T.toLinearMap := by
    apply PiTensorProduct.ext
    ext x
    simpa only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      PiTensorProduct.map_tprod, LinearEquiv.coe_coe] using h x
  apply LinearMap.ext
  intro y
  rw [LinearEquiv.conj_apply_apply]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using
    LinearMap.congr_fun hcomp (T.symm y)

/-- Every finite-dimensional irreducible complex representation of a finite product of
groups is isomorphic to a tensor product of irreducibles of the individual groups. -/
theorem exists_finiteProductTensorEquiv
    {I : Type uI} [Fintype I] {G : I → Type uG} [∀ i, Group (G i)]
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ (∀ i, G i) W) [ρ.IsIrreducible] :
    ∃ (τ : ∀ i, FDRep ℂ (G i)), (∀ i, Representation.IsIrreducible (τ i).ρ) ∧
      ∃ T : (⨂[ℂ] i, (τ i : Type)) ≃ₗ[ℂ] W,
        ∀ g, T.conj (PiTensorProduct.map fun i => (τ i).ρ (g i)) = ρ g := by
  classical
  cases isEmpty_or_nonempty I with
  | inl hI =>
    let := hI
    let : CommGroup (∀ i, G i) :=
      { (inferInstance : Group (∀ i, G i)) with mul_comm := fun _ _ => Subsingleton.elim _ _ }
    let τ (i : I) : FDRep ℂ (G i) := isEmptyElim i
    have hW := Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ
    let E : ℂ ≃ₗ[ℂ] W := LinearEquiv.ofFinrankEq _ _ ((Module.finrank_self ℂ).trans hW.symm)
    let T := (PiTensorProduct.isEmptyEquiv (R := ℂ) (s := fun i => (τ i : Type)) I).trans E
    refine ⟨τ, fun i => isEmptyElim i, T, fun g => ?_⟩
    have hg : g = 1 := Subsingleton.elim _ _
    have hmap : (fun i => (τ i).ρ (g i)) = fun _ => 1 := funext fun i => isEmptyElim i
    rw [hmap, PiTensorProduct.map_one, hg, ρ.map_one]
    ext w
    simp only [LinearEquiv.conj_apply_apply, Module.End.one_apply, LinearEquiv.apply_symm_apply]
  | inr hI =>
    let i := hI.some
    let J := {j : I // j ≠ i}
    let e := finiteProductSplitAt G i
    let ρ' : Representation ℂ (G i × ∀ j : J, G j.1) W := ρ.comp e.symm.toMonoidHom
    let : ρ'.IsIrreducible :=
      (Clifford.isIrreducible_comp_iff ρ e.symm.toMonoidHom
        (fun g => ⟨e g, by simp⟩)).2 inferInstance
    obtain ⟨U, V, hU, hV, ⟨B⟩⟩ := exists_binaryTensorEquiv ρ'
    let := hV
    obtain ⟨rest, hrest, E, hE⟩ :=
      exists_finiteProductTensorEquiv (I := J) (G := fun j => G j.1) V.ρ
    let τ (j : I) : FDRep ℂ (G j) := if h : j = i then h ▸ U else rest ⟨j, h⟩
    have hi : τ i = U := dite_eq_left rfl
    have hj (j : J) : τ j.1 = rest j := dite_eq_right j.2
    let A : τ i ≃ₗ[ℂ] U := LinearEquiv.cast (M := fun P : FDRep ℂ (G i) => (P : Type)) hi
    let C (j : J) : τ j.1 ≃ₗ[ℂ] rest j :=
      LinearEquiv.cast (M := fun P : FDRep ℂ (G j.1) => (P : Type)) (hj j)
    let D := PiTensorProduct.congr C
    let T := (PiTensorProduct.equivPiTensorComplSingletonTensor ℂ
      (fun j => (τ j : Type)) i).trans
      ((TensorProduct.congr (D.trans E) A).trans
        ((TensorProduct.comm ℂ _ _).trans B.toLinearEquiv))
    have hT (x : ∀ j, (τ j : Type)) :
        T (⨂ₜ[ℂ] j, x j) = B (A (x i) ⊗ₜ[ℂ] E (⨂ₜ[ℂ] j : J, C j (x j.1))) := by
      change B ((TensorProduct.comm ℂ _ _) ((TensorProduct.congr (D.trans E) A)
        ((PiTensorProduct.equivPiTensorComplSingletonTensor ℂ (fun j => (τ j : Type)) i)
          (⨂ₜ[ℂ] j, x j)))) = _
      rw [PiTensorProduct.equivPiTensorComplSingletonTensor_tprod]
      change B (A (x i) ⊗ₜ[ℂ] E (PiTensorProduct.congr C (⨂ₜ[ℂ] j : J, x j.1))) = _
      rw [PiTensorProduct.congr_tprod]
    refine ⟨τ, ?_, T, fun g => conj_eq_of_tprod T _ (ρ g) fun x => ?_⟩
    · intro j
      by_cases h : j = i
      · subst j
        rw [hi]
        exact hU
      · exact hj ⟨j, h⟩ ▸ hrest ⟨j, h⟩
    have hA (v : τ i) : A ((τ i).ρ (g i) v) = U.ρ (g i) (A v) := cast_apply_action hi (g i) v
    have hC (j : J) (v : τ j.1) :
        C j ((τ j.1).ρ (g j.1) v) = (rest j).ρ (g j.1) (C j v) :=
      cast_apply_action (hj j) (g j.1) v
    let z := ⨂ₜ[ℂ] j : J, C j (x j.1)
    have hEz := LinearMap.congr_fun (hE (fun j : J => g j.1)) (E z)
    rw [LinearEquiv.conj_apply_apply, E.symm_apply_apply, PiTensorProduct.map_tprod] at hEz
    simp only [hT, hA, hC, hEz]
    have hB := Representation.IntertwiningMap.isIntertwining _ _ B.toIntertwiningMap (e g)
      (A (x i) ⊗ₜ[ℂ] E z)
    change B (U.ρ (g i) (A (x i)) ⊗ₜ[ℂ] V.ρ (fun j : J => g j.1) (E z)) =
      ρ (e.symm (e g)) (B (A (x i) ⊗ₜ[ℂ] E z)) at hB
    rw [e.symm_apply_apply] at hB
    exact hB
termination_by Fintype.card I
decreasing_by
  classical
  exact Fintype.card_subtype_lt (not_not_intro rfl)

end Langlands
