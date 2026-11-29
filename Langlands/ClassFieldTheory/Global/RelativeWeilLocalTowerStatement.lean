import Langlands.ClassFieldTheory.Global.LocalRelativeWeilMap
import Langlands.Global.Arithmetic.HenniartGlobalizationStatement

/-! # Local maps into relative Weil groups in a tower

A proposition definition comparing local-to-relative Weil maps for a tower
`F ⊆ K ⊆ E` of number fields with `E/F` finite Galois (Tate 1979, §1.2 and
(1.6.1)). Nothing is proved here.
-/

set_option autoImplicit false

universe u

namespace Langlands.ClassFieldTheory.Global.RelativeWeilGroup

open NumberField Langlands.Global Langlands.Global.CompletionPadic
open Langlands.Weil.Local LocalFactor.RankOne LocalClassField
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

/-- For compatible finite places `v`, `w`, `t` of `F ⊆ K ⊆ E` with `E/F` Galois and
a class family compatible with restriction: given a local Weil map
`ι : W_{F_v} → W_{E/F}` at `t` and a geometric reciprocity candidate for `E_t` in the
package over `K_w`, there are a local Weil map `ψ : W_{K_w} → W_{E/K}` at `t` for that
candidate and `s ∈ W_{E/F}` such that `ψ` followed by the intermediate-field
inclusion is `ι` along the completion Weil map `W_{K_w} → W_{F_v}`, conjugated by `s`
(Tate 1979, §1.2 and (1.6.1)). -/
def LocalRelativeWeilMapTowerStatement : Prop :=
  ∀ (c : FundamentalClass.ClassFamily.{u}) (h : FundamentalClass.Restriction c)
    (F K E : Type u) [Field F] [NumberField F] [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra F K] [Algebra F E] [Algebra K E]
    [IsScalarTower F K E] [IsGalois F E]
    (v : Global.FinitePlace F) (w : Global.FinitePlace K) (t : Global.FinitePlace E)
    [w.asIdeal.LiesOver v.asIdeal] [t.asIdeal.LiesOver w.asIdeal] [t.asIdeal.LiesOver v.asIdeal]
    (e : ReciprocityCandidate (towerPadicField v t))
    (ι : localWeilGroup (padicField v) →ₜ* RelativeWeilGroup c F E)
    (e' : ReciprocityCandidate (towerPadicField w t)),
    IsLocalRelativeWeilMap v t e ι →
    GeometricWeilReciprocityRelation (towerPadicField w t)
      (towerPadicField w t).canonicalTopologicalData e' →
    letI : IsGalois K E := IsGalois.tower_top_of_isGalois F K E
    ∃ (s : RelativeWeilGroup c F E)
      (ψ : localWeilGroup (padicField w) →ₜ* RelativeWeilGroup c K E),
      IsLocalRelativeWeilMap w t e' ψ ∧
        ∀ g : localWeilGroup (padicField w), restrictionInclusion c F E K h (ψ g) =
          s * ι (completionWeilMap v w
            ((padicFieldAtWeilEquiv w (residuePrime_eq v w)).symm g)) * s⁻¹

end Langlands.ClassFieldTheory.Global.RelativeWeilGroup
