import Langlands.Ngo.Nonstandard.TorusHaar
import Langlands.Representation.Plancherel.RationalCharacterValuation

/-! # The positive subgroup of a torus over a local field -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj ValuativeRel Topology
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.Cohomology

namespace Langlands.Endoscopy.Weighted

universe u

/-- The subgroup of topologically unipotent points, defined using the residue prime. -/
def torusPositive {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffine T.X.left] (hT : IsTorus T.toGrp) : Subgroup (rationalPoints T.toGrp) := by
  letI : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  have : Smooth T.toGrp.X.hom := hT.smooth
  letI : IsTopologicalGroup (rationalPoints T.toGrp) := rationalPoint_isTopologicalGroup F T.toGrp
  refine ⟨⟨⟨{x | Tendsto (fun n : ℕ => x ^ (ringChar 𝓀[F] ^ n)) atTop (𝓝 1)}, ?_⟩, ?_⟩, ?_⟩
  · intro x y hx hy
    simpa only [Set.mem_ofPred_eq, mul_pow, one_mul] using hx.mul hy
  · simpa only [Set.mem_ofPred_eq, one_pow] using (tendsto_const_nhds (x := (1 : rationalPoints T.toGrp))
      (f := (atTop : Filter ℕ)))
  · intro x hx
    simpa only [Set.mem_ofPred_eq, inv_pow, inv_one] using hx.inv

/-- Intrinsic characterization of the pro-p kernel used in the torus measure. -/
def TorusPositiveStatement {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffine T.X.left] (hT : IsTorus T.toGrp) : Prop :=
  letI : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  let P := torusPositive T hT
  let K := Plancherel.rationalCommonNormKernel T.toGrp
  let p := ringChar 𝓀[F]
  IsOpen (P : Set (rationalPoints T.toGrp)) ∧ IsProPSubgroup p P ∧ P ≤ K ∧
    (∀ V : Subgroup (rationalPoints T.toGrp), IsProPSubgroup p V → V ≤ P) ∧
    ∀ V : Subgroup (rationalPoints T.toGrp), IsOpen (V : Set (rationalPoints T.toGrp)) →
      IsProPSubgroup p V → V ≤ K → p.Coprime (V.relIndex K) → V = P

end Langlands.Endoscopy.Weighted
