import Langlands.Global.ComplexEmbeddingHighestWeight
import Langlands.Representation.Archimedean.RelativeCohomologyMaps
import Mathlib.Data.List.Sort

/-! # Highest-weight uniqueness and coefficient transport for the unitary cohomology -/

noncomputable section

set_option autoImplicit false

open NumberField
open scoped TensorProduct

namespace Langlands.Global.ArchimedeanGL

open Langlands.Archimedean.VermaShifted Langlands.Automorphic.ComplexPlaceParameter

private theorem rho_real {n : ℕ} (i : Fin n) :
    rho n i = (((n : ℝ) - 1) / 2 - (i.val : ℝ) : ℝ) := by
  simp only [rho, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_one, Complex.ofReal_ofNat]

private theorem shiftedWeight_antitone {n : ℕ} {a : Fin n → ℤ} (ha : Antitone a) :
    Antitone (fun i => ((a i : ℂ) + rho n i).re) := by
  intro i j hij
  have hw : (a j : ℝ) ≤ (a i : ℝ) := by exact_mod_cast ha hij
  have hv : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hij
  simp only [rho_real, Complex.add_re, Complex.ofReal_re, Complex.intCast_re]
  linarith

/-- At each complex embedding, the dominant integral highest weight is uniquely determined
by its infinitesimal character. -/
theorem dominantHighestWeight_unique {F : Type*} [Field F] [NumberField F] [IsTotallyComplex F]
    {n : ℕ} {wt wt' : EmbeddingIndex F → Fin n → ℤ} {χ : EnvelopingCenter F n →ₐ[ℂ] ℂ}
    (hwt : ∀ j, Antitone (wt j)) (hwt' : ∀ j, Antitone (wt' j))
    (h : IsHighestWeightCharacter F n (fun j i => (wt j i : ℂ)) χ)
    (h' : IsHighestWeightCharacter F n (fun j i => (wt' j i : ℂ)) χ) : wt = wt' := by
  funext j i
  have he : upperCharacter n (fun k => (wt j k : ℂ)) =
      upperCharacter n (fun k => (wt' j k : ℂ)) := by
    apply AlgHom.ext
    intro z
    exact (isHighestWeightCharacter_block F n _ χ h j z).symm.trans
      (isHighestWeightCharacter_block F n _ χ h' j z)
  have hp := ((upperCharacter_eq_iff n _ _).mp he).map Complex.re
  simp only [List.map_ofFn] at hp
  have hf := List.Perm.eq_of_pairwise (le := fun a b : ℝ => b ≤ a)
    (fun _ _ _ _ h₁ h₂ => le_antisymm h₂ h₁)
    (List.pairwise_ofFn.mpr fun _ _ hlt => shiftedWeight_antitone (hwt j) hlt.le)
    (List.pairwise_ofFn.mpr fun _ _ hlt => shiftedWeight_antitone (hwt' j) hlt.le) hp
  have hi := congrFun (List.ofFn_injective hf) i
  simp only [Complex.add_re, Complex.intCast_re, add_left_inj] at hi
  exact_mod_cast hi

end Langlands.Global.ArchimedeanGL

namespace Langlands.Automorphic.OperatorRealization

open Langlands.Global Langlands.Global.ArchimedeanGL

variable {F : Type*} [Field F] [NumberField F] [IsTotallyComplex F] {n : ℕ}

private local instance : AddCommGroup (Langlands.Automorphic.RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
private local instance : AddCommGroup (Langlands.Automorphic.ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance :
    AddCommGroup (Langlands.Automorphic.FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance : AddCommGroup (Langlands.Automorphic.AutomorphicForms F n) :=
  Submodule.addCommGroup _
private local instance : AddCommGroup (Langlands.Automorphic.StableAutomorphicFunctions F n) :=
  Submodule.addCommGroup _

variable (S : OperatorRealization F n)

private local instance : AddCommGroup S.Space := Submodule.addCommGroup _

/-- The nonzero realization determines both the infinitesimal character and the dominant
integral weight used to form Clozel's coefficients. -/
theorem highestWeight_unique {f : S.Space} (hf : f ≠ 0)
    {wt wt' : EmbeddingIndex F → Fin n → ℤ} {χ χ' : EnvelopingCenter F n →ₐ[ℂ] ℂ}
    (hχ : S.HasInfinitesimalCharacter χ) (hχ' : S.HasInfinitesimalCharacter χ')
    (hwt : ∀ j, Antitone (wt j)) (hwt' : ∀ j, Antitone (wt' j))
    (h : IsHighestWeightCharacter F n (fun j i => (wt j i : ℂ)) χ)
    (h' : IsHighestWeightCharacter F n (fun j i => (wt' j i : ℂ)) χ') :
    χ = χ' ∧ wt = wt' := by
  have e := HasInfinitesimalCharacter.unique hf hχ hχ'
  exact ⟨e, dominantHighestWeight_unique hwt hwt' h (e.symm ▸ h')⟩

end Langlands.Automorphic.OperatorRealization

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V W W' : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']
variable (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
  {ξK : Representation ℂ K W} {ξK' : Representation ℂ K W'}
  {ξ : L →ₗ⁅ℂ⁆ Module.End ℂ W} {ξ' : L →ₗ⁅ℂ⁆ Module.End ℂ W'}

private def tensorCoefficientIntertwiner (e : W ≃ₗ[ℂ] W')
    (hK : ∀ k w, e (ξK k w) = ξK' k (e w))
    (hL : ∀ X w, e (ξ X w) = ξ' X (e w)) :
    coefficientIntertwiners (ρ.tprod ξK) (lieTensorRepresentation π ξ)
      (ρ.tprod ξK') (lieTensorRepresentation π ξ') := by
  let t := TensorProduct.congr (LinearEquiv.refl ℂ V) e
  refine ⟨t.toLinearMap, mem_coefficientIntertwiners.mpr ⟨?_, ?_⟩⟩
  · intro k z
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul v w =>
      simp only [t, Representation.tprod_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply, hK]
  · intro X z
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul v w =>
      simp only [t, LinearEquiv.coe_coe, lieTensorRepresentation_tmul, map_add,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply, hL]

/-- An equivalence of coefficient systems induces an equivalence on tensor cohomology for
the same Harish-Chandra module. -/
def tensorCohomologyCoefficientEquiv (P : HarishChandraPair K L)
    (e : W ≃ₗ[ℂ] W') (hK : ∀ k w, e (ξK k w) = ξK' k (e w))
    (hL : ∀ X w, e (ξ X w) = ξ' X (e w)) (q : ℕ) :
    P.tensorCohomology ρ π ξK ξ q ≃ₗ[ℂ] P.tensorCohomology ρ π ξK' ξ' q := by
  have hK' (k : K) (w : W') : e.symm (ξK' k w) = ξK k (e.symm w) := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, hK, LinearEquiv.apply_symm_apply]
  have hL' (X : L) (w : W') : e.symm (ξ' X w) = ξ X (e.symm w) := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, hL, LinearEquiv.apply_symm_apply]
  let f := tensorCoefficientIntertwiner ρ π e hK hL
  let g := tensorCoefficientIntertwiner ρ π e.symm hK' hL'
  have hgf : g.1.comp f.1 = LinearMap.id := by
    apply TensorProduct.ext'
    intro v w
    simp only [g, f, tensorCoefficientIntertwiner, LinearMap.comp_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      LinearEquiv.symm_apply_apply]
  have hfg : f.1.comp g.1 = LinearMap.id := by
    apply TensorProduct.ext'
    intro v w
    simp only [g, f, tensorCoefficientIntertwiner, LinearMap.comp_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      LinearEquiv.apply_symm_apply]
  refine LinearEquiv.ofLinearMap (P.cohomologyMap f q) (P.cohomologyMap g q) ?_ ?_
  · have hh : coefficientIntertwinersComp g f =
        coefficientIntertwinersId (ρ.tprod ξK') (lieTensorRepresentation π ξ') :=
      Subtype.ext hfg
    rw [← P.cohomologyMap_comp, hh, P.cohomologyMap_id]
  · have hh : coefficientIntertwinersComp f g =
        coefficientIntertwinersId (ρ.tprod ξK) (lieTensorRepresentation π ξ) :=
      Subtype.ext hgf
    rw [← P.cohomologyMap_comp, hh, P.cohomologyMap_id]

end Langlands.Archimedean.HarishChandraPair
