import Langlands.AbelianScheme.RegularModel.ExceptionalCurveNumerical
import Langlands.AbelianScheme.RegularModel.IntegralCurveProjectiveLine

/-! # The numerical recognition of an exceptional curve of the first kind -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

open Scheme.Modules

/-- A presentation as a projective line over the constants, for a morphism
`j` from a scheme over `k`. It identifies the pullback of the kernel ideal
module with the pullback of `𝒪(1)` and records degree minus one for the pullback
of the dual ideal module. For an effective Cartier inclusion these modules
are the conormal and normal bundles. -/
structure ExceptionalCurvePresentation {k : Type u} [Field k]
    {E X : Scheme.{u}} (p : E ⟶ Spec (.of k)) (j : E ⟶ X) where
  constants : Type u
  [field : Field constants]
  [algebra : Algebra k constants]
  finite : letI := field; letI := algebra; FiniteDimensional k constants
  base : E ⟶ Spec (.of constants)
  over_original : letI := algebra; base ≫ Spec.algebraMap k constants = p
  proper : IsProper base
  projectiveLineIso : E ≅ ProjectiveLine (Spec (.of constants))
  over_constants : projectiveLineIso.hom ≫ ProjectiveLine (Spec (.of constants)) ↘
    Spec (.of constants) = base
  conormal : Nonempty (ProjectiveSpace.twistRestrict projectiveLineIso.hom 1 ≅
    (pullback j).obj j.ker.toModules)
  globalSectionsBijective : letI := field; letI : E.Over (Spec (.of constants)) := ⟨base⟩
    Scheme.GlobalSectionsBijective constants E
  genus_zero : letI := field; letI : E.Over (Spec (.of constants)) := ⟨base⟩
    E.arithmeticGenus constants = 0
  normal_degree : letI := field; letI : E.Over (Spec (.of constants)) := ⟨base⟩
    ((pullback j).obj j.ker.toModulesᵛ).degree constants = -1

/-- An integral proper scheme of dimension at most one with genus zero admits
the indicated projective-line presentation if its morphism `j` has invertible
kernel ideal and the pullback of the dual ideal module has degree minus the
constant-field degree. -/
theorem exists_projectiveLine_conormal_of_numerical {k : Type u} [Field k]
    {E X : Scheme.{u}} [IsIntegral E] (p : E ⟶ Spec (.of k)) [IsProper p]
    (j : E ⟶ X) (hJ : j.ker.IsInvertible) (hdim : topologicalKrullDim E ≤ 1)
    (hg : letI : E.Over (Spec (.of k)) := ⟨p⟩; E.arithmeticGenus k = 0)
    (hd : letI : E.Over (Spec (.of k)) := ⟨p⟩
      letI := p.ΓAlgebra
      ((pullback j).obj j.ker.toModulesᵛ).degree k = -(Module.finrank k Γ(E, ⊤) : ℤ)) :
    Nonempty (ExceptionalCurvePresentation p j) := by
  let N := (pullback j).obj j.ker.toModulesᵛ
  let L := (pullback j).obj j.ker.toModules
  obtain ⟨κ, hκ, hAlg, q, hfin, hq, hproper, hΓ, hgκ, hdκ⟩ :=
    exists_constantField_genus_zero_degree_neg_one p N hg hd
  let : E.Over (Spec (.of κ)) := ⟨q⟩
  have : IsProper (E ↘ Spec (.of κ)) := hproper
  have := hJ.isInvertible_toModules
  have := hJ.isInvertible_dual_toModules
  obtain ⟨u⟩ := nonempty_tensorObj_dual_iso_unit j.ker.toModules
  obtain ⟨t⟩ := nonempty_pullback_tensorObj_iso j j.ker.toModules j.ker.toModulesᵛ
  have eU : L ⊗ N ≅ 𝟙_ E.Modules :=
    t.symm ≪≫ (pullback j).mapIso u ≪≫ pullbackObjUnitIso j
  have hsum : L.degree κ + N.degree κ = 0 := by
    rw [← integralCurve_degree_tensorObj q hdim L N, degree_congr κ eU]
    exact degree_unit κ
  have hL : L.degree κ = 1 := by omega
  let e := projectiveLineIsoOfDegreeOne hdim hgκ L hL
  exact ⟨{
    constants := κ
    field := hκ
    algebra := hAlg
    finite := hfin
    base := q
    over_original := hq
    proper := hproper
    projectiveLineIso := e.1
    over_constants := e.2.1
    conormal := e.2.2
    globalSectionsBijective := hΓ
    genus_zero := hgκ
    normal_degree := hdκ }⟩

end Langlands.AbelianScheme
