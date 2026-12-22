import Langlands.Stabilization.Geometric.Descent.SL2Pair.ModelOrbit
import Langlands.Stabilization.Geometric.Descent.Induction
import Langlands.GroupScheme.Lie.DimensionInduction

/-! # The smaller elliptic case of the quarter-turn centralizer -/

noncomputable section

open CategoryTheory CategoryTheory.CartesianMonoidalCategory _root_.AlgebraicGeometry
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.SpecialLinear.BinaryRoot
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

section Extended

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}

/-- The diagonal of the product of the two changes of basis is one. In
particular one of the intermediate indices contributes in both directions. -/
theorem DistributionBasis.exists_inverse_transfer (D : DistributionBasis ζ S T) (a : D.Γ) :
    ∃ b : D.ΔE, D.inverse a b ≠ 0 ∧ D.transfer b a ≠ 0 := by
  classical
  obtain ⟨p, i⟩ := a
  have h := congrArg ((D.A p).coord i) ((D.B p).linearCombination_repr (D.A p i))
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same] at h
  obtain ⟨j, hj, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  have hj' := Finsupp.mem_support_iff.mp hj
  rw [map_smul, smul_eq_mul, Module.Basis.coord_apply] at ht
  exact ⟨⟨p,j⟩, (Finsupp.embDomain_apply_self (Function.Embedding.sigmaMk p) _ j).trans_ne hj',
    (Finsupp.embDomain_apply_self (Function.Embedding.sigmaMk p) _ i).trans_ne
      (right_ne_zero_of_mul ht)⟩

theorem CoefficientFamilies.extended_of_elliptic (C : CoefficientFamilies D) :
    D.Γell ⊆ C.ΓEell := by
  intro a ha
  obtain ⟨b, hb, ht⟩ := D.exists_inverse_transfer a
  exact ⟨b, Or.inl ⟨a, ha, hb⟩, ht⟩

end Extended

namespace Descent.SL2Pair

private theorem second_proper : ¬ IsIso (prodInr (factor ℚ) (factor ℚ)) := by
  intro hi
  let j := prodInr (factor ℚ) (factor ℚ)
  let y := rationalPoints.map (inv j) (c ℚ)
  have he : rationalPoints.map j y = c ℚ := by
    unfold y
    rw [rationalPoints.map_apply, rationalPoints.map_apply,
      Category.assoc, ← Grp.comp_hom_hom, IsIso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  have h1 : (coordinates ℚ (rationalPoints.map j y)).1 = 1 := by
    unfold coordinates j
    rw [MulEquiv.trans_apply, rationalPoints.map_apply, prodInr, comp_homOfPoints]
    let e := productPointsEquiv (factor ℚ) (factor ℚ) (Over.mk (𝟙 (Spec (CommRingCat.of ℚ))))
    change rationalMatrixEquiv ℚ (e (e.symm (1, y))).1 = _
    rw [MulEquiv.apply_symm_apply]
    exact map_one _
  rw [he, c, MulEquiv.apply_symm_apply] at h1
  have h01 := congrArg (fun a => a.val 0 1) h1
  norm_num [rotation, Matrix.one_apply] at h01

variable (hc : CentralizerStatement) (h : Hilbert90Statement.{0})
    (hr : RestrictedProductStatement.{0})

local notation "H₀" => modelGlobal hc h hr
local notation "G₀" => globalGroup ℚ h hr

theorem modelStrictlySmaller : StrictlySmaller (H₀) (G₀) := by
  let : Smooth (group ℚ).X.hom := (component ℚ).reductive.smooth
  let : IsAffineHom (group ℚ).X.hom := (component ℚ).reductive.isAffineHom
  let : ConnectedSpace (group ℚ).X.left := (component ℚ).reductive.connectedSpace
  let : Smooth (factor ℚ).X.hom := (factorComponent ℚ).reductive.smooth
  let : IsAffineHom (factor ℚ).X.hom := (factorComponent ℚ).reductive.isAffineHom
  intro i j
  change Langlands.GroupScheme.Lie.dimension (factor ℚ) < Langlands.GroupScheme.Lie.dimension (group ℚ)
  exact Lie.dimension_lt_of_proper_closedSubgroup (G := group ℚ) (H := factor ℚ) (prodInr (factor ℚ) (factor ℚ))
    (IsClosedSubgroup.of_comp_eq_id _ (snd (factor ℚ) (factor ℚ))
      (CoverPreimage.prodInr_snd _ _)) second_proper

variable (S : Finset (Place ℚ))
    {T : GeometricTests (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S}
    (D : DistributionBasis (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S T)
    (C : CoefficientFamilies.{0,v,w,r} D)

/-- The actual smaller case with identity quotient and trivial central character. -/
def modelCase : EllipticCase.{0,v,w,r} ℚ where
  group := H₀
  quotient := H₀
  projection := TrivialQuotient.globalExtension (H₀)
  character := TrivialQuotient.globalCharacter (H₀)
  S := S
  tests := T
  basis := D
  coefficients := C

variable (hj : JordanStatement.{0}) (hS : essentialPlaces ℚ ⊆ S)

local notation "α₀" => modelIndex hc h hr S hj hS D

theorem modelIndex_mem_ΓEunip : (α₀) ∈ C.ΓEunip := by
  obtain ⟨he, hu⟩ := modelIndex_mem_ΓellUnip hc h hr S hj hS D
  exact ⟨C.extended_of_elliptic he, hu⟩

theorem modelIndex_comparison {X : Set (EllipticCase.{0,v,w,r} ℚ)}
    (hX : modelCase hc h hr S D C ∈ X) (ih : InductionHypothesis (G₀) X) :
    C.aEndEll (α₀) = C.aEll (α₀) := by
  have hC : C.EllipticComparison := ih _ hX (.inl (modelStrictlySmaller hc h hr))
  exact hC.1 _ (modelIndex_mem_ΓEunip hc h hr S D C hj hS).1
    (modelIndex_admissible hc h hr S hj hS D)

theorem modelTerm_comparison {X : Set (EllipticCase.{0,v,w,r} ℚ)}
    (hX : modelCase hc h hr S D C ∈ X) (ih : InductionHypothesis (G₀) X)
    (ha : ConjugationCompatible ((modelDescendant hc h hr S).testValues T)
      (D.invariantUnipAt ((H₀).indices S ()))) :
    let e := modelGlobalIso hc h hr
    let haS := fun w => hS (infinite_mem_essentialPlaces ℚ w)
    shearTerm e h hr S hj haS hc D ha C.aEndEll = shearTerm e h hr S hj haS hc D ha C.aEll := by
  dsimp only
  rw [modelTerm_aEndEll, modelTerm_aEll]
  exact modelIndex_comparison hc h hr S D C hj hS hX ih

end Descent.SL2Pair
end Langlands.Stabilization.Geometric
