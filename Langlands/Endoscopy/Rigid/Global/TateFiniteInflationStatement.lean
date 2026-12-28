import Langlands.Endoscopy.Rigid.Global.TateFinite
import Langlands.ClassFieldTheory.Global.IdeleFiniteTower

namespace Langlands.Endoscopy.Rigid.Global

open NumberField IsDedekindDomain Galois ClassFieldTheory.Global
open Langlands.Global.AdelicFunctoriality
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

universe u

attribute [local instance] Index.localIdeleAction

/-- The one-coordinate finite local comparison in a tower of indices. -/
def TateFiniteInflationStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (i j : Index F) (h : i ≤ j) [Algebra i.field j.field] [IsScalarTower F i.field j.field]
    [IsScalarTower i.field j.field (AlgebraicClosure F)] (v : HeightOneSpectrum (𝓞 F)),
    let w := (i.finiteAbove ι v).val
    let u := (j.finiteAbove ι v).val
    let p := quotMap (Index.atPlace_le ι h (.inr v))
    u.asIdeal.LiesOver w.asIdeal ∧
      ∃ b : (j.atPlace ι (.inr v)).Quot → IdeleGroup (𝓞 j.field) j.field, ∀ d e,
        IdeleGroup.ofAdicCompletion (𝓞 j.field) j.field u
          (ideleCoordinate u (ideleInclusion (i.tateFinite ι v (p d, p e)))) * b (d * e) =
          b d * (d • b e) * (j.tateFinite ι v (d, e)) ^ (fibre (Index.atPlace_le ι h (.inr v)) 1).card

end Langlands.Endoscopy.Rigid.Global
