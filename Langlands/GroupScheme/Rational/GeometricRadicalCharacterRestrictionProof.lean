import Langlands.GroupScheme.Rational.GeometricRadicalCharacterRestrictionStatement
import Langlands.GroupScheme.Rational.ReductiveRadicalCenterProof
import Langlands.GroupScheme.Rational.CharacterRestrictionProof
import Langlands.GroupScheme.Absolute.CocharacterDescentGroup
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Langlands.GroupScheme.Torus.SplitReflection
import Langlands.GroupScheme.SubgroupFunctor.OpenEquality

/-! # Full-rank restriction of geometric characters to the radical -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- Base change embeds rational characters in geometric characters, and the
geometric solvable radical detects geometric characters with finite-index image. -/
theorem geometricRadicalCharacterRestriction :
    GeometricRadicalCharacterRestrictionStatement.{u} := by
  intro k _ G R r hG hR
  let b := toAlgebraicClosure k
  let B := GroupScheme.baseChange b
  let rbar := B.map r
  let : (Over.pullback b).Faithful :=
    GaloisCocharacterDescent.faithful_algebraPullback k (AlgebraicClosure k)
  refine ⟨rationalCharacters.baseChange_injective b G, ?_⟩
  obtain ⟨hT, hc, _⟩ := reductiveRadicalCenter k G R r hG hR
  have hTbar : IsTorus (B.obj R) := IsTorus.baseChange hT
  have hSbar : IsSplitTorus (B.obj R) :=
    hTbar.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting
  have hcbar : IsCentral rbar := hc.baseChange b
  have hr : IsSolvableRadical rbar := hR.2
  let : IsClosedImmersion rbar.hom.hom.left := hr.isClosedSubgroup
  let : Mono rbar.hom.hom := Over.mono_of_mono_left _
  let A := hcbar.commGroupScheme
  have hA : IsSplitComponent (A := A) rbar := by
    refine ⟨⟨⟨hSbar, hr.isClosedSubgroup⟩, hcbar⟩, ?_⟩
    intro A' i hi f hf
    let : IsClosedImmersion i.hom.hom.left := hi.1.2
    let : Mono i.hom.hom := Over.mono_of_mono_left _
    have hle : SubgroupFunctor.range i ≤ SubgroupFunctor.range rbar :=
      ReductiveGeometricSolvableRadical.range_le_of_isSolvableRadical hr A' i
        hi.1.1.isTorus hi.1.2 hi.2
    exact SubgroupFunctor.isIso_factor_of_range_eq rbar i f hf
      (le_antisymm (SubgroupFunctor.range_le_of_factor f hf) hle)
  exact characterRestriction (AlgebraicClosure k) _ hG.baseChange_toAlgebraicClosure A rbar hA

end Langlands.GroupScheme
