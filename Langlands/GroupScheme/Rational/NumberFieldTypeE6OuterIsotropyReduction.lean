import Langlands.GroupScheme.Rational.NumberFieldTypeE6BranchOfIsotropy
import Langlands.GroupScheme.Rational.NumberFieldTypeE6QuadraticLeviIsotropy
import Langlands.GroupScheme.Rational.TypeE6NodeMarkingFromRoots
import Langlands.GroupScheme.Rational.TypeE6OuterQuadraticStarField
import Langlands.GroupScheme.SimplyConnected.LocalRankOneE6Exclusion

/-! # Isotropy of outer E₆ from isotropy over the quadratic star field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField
open Langlands.CartanE6Root

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private local instance affineBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

private local instance finiteTypeBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [LocallyOfFiniteType G.X.hom] : LocallyOfFiniteType ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹LocallyOfFiniteType G.X.hom›

private theorem TitsIndexData.typeE6Center_distinguished_of_trivialStar
    {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G)
    (e : d.Vertex ≃ Fin 6) (hsc : IsSimplyConnected G)
    (hE : ∀ a b, d.cartan a b = CartanMatrix.E 6 (e a) (e b))
    (hstar : d.StarIsTrivial) (h₁ : e.symm 1 ∈ d.distinguishedVertices) :
    e.symm 3 ∈ d.distinguishedVertices := by
  classical
  by_contra h₃
  obtain ⟨h₂, h₄, h₅₀, hmove⟩ := typeE6NodeMarking k G d e hE hsc h₁ h₃
  have h₀ : e.symm 0 ∉ d.distinguishedVertices := by
    intro hmark
    obtain ⟨σ, hσ⟩ := hmove hmark
    exact (by decide : (0 : Fin 6) ≠ symmetry 0)
      (e.symm.injective ((hstar σ (e.symm 0)).symm.trans (hσ 0)))
  have h₅ : e.symm 5 ∉ d.distinguishedVertices := fun h => h₀ (h₅₀.mp h)
  have hmarks (a : d.Vertex) : a ∈ d.distinguishedVertices ↔ (e a).val = 1 := by
    obtain ⟨j, rfl⟩ := e.symm.surjective a
    rw [Equiv.apply_symm_apply]
    fin_cases j <;> simp [h₀, h₁, h₂, h₃, h₄, h₅]
  exact d.not_hasRankOneE6BranchIndex hsc ⟨⟨e, hE, hmarks⟩, hstar⟩

/-- Over a totally complex number field, an outer E₆ form is isotropic if its
scalar extension to the fixed field of the star kernel is isotropic. -/
def NumberFieldTotallyComplexOuterTypeE6IsotropyReductionStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F], IsTotallyComplex F →
    ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G) (e : d.Vertex ≃ Fin 6),
      IsSimplyConnected G → (∀ a b, d.cartan a b = CartanMatrix.E 6 (e a) (e b)) →
      ¬ d.StarIsTrivial →
      ¬ IsAnisotropic ((GroupScheme.baseChange (algebraBaseMap F d.starField)).obj G) →
      ¬ IsAnisotropic G

theorem numberFieldTotallyComplexOuterTypeE6IsotropyReduction :
    NumberFieldTotallyComplexOuterTypeE6IsotropyReductionStatement.{u} := by
  intro F _ _ hF G _ _ d e hsc hE houter hIsoK
  let K := d.starField
  obtain ⟨hquad, hgal, p, f, hcart, hInnerK⟩ := typeE6OuterQuadraticStarField F G d e hE houter
  let : IsGalois F K := hgal
  let : Algebra.IsQuadraticExtension F K := hquad
  have hdeg : Module.finrank F K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two F K
  let : FiniteDimensional F K := .of_finrank_pos (by rw [hdeg]; decide)
  let : NumberField K := NumberField.of_module_finite F K
  let : IsTotallyComplex F := hF
  have hK : IsTotallyComplex K := isTotallyComplex_of_algebra F K
  let : Algebra K (SeparableClosure K) := (separableClosure K (AlgebraicClosure K)).algebra
  let GK := (GroupScheme.baseChange (algebraBaseMap F K)).obj G
  have hscK : IsSimplyConnected GK := isSimplyConnectedFieldExtension F K G hsc
  have h₁ := p.typeE6Branch_distinguished_of_not_isAnisotropic hK f hscK hcart hIsoK
  have h₃ := p.typeE6Center_distinguished_of_trivialStar f hscK hcart hInnerK h₁
  exact numberFieldTotallyComplexTypeE6QuadraticLeviIsotropy F K hF hdeg G hsc p f
    hcart hInnerK h₁ h₃

end Langlands.GroupScheme
