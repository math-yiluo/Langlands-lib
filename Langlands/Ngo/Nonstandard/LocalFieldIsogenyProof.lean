import Langlands.Ngo.Nonstandard.PowerInverseProof
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

/-! # Local isomorphisms on rational points of groups with integral models -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Ngo.Nonstandard

universe u

/-- The generic fibre is locally of finite type by base change, hence so is `G`. -/
private lemma locallyOfFiniteType_of_model {R F : Type u} [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (M : IntegralModel R F G) : LocallyOfFiniteType G.X.hom := by
  have : LocallyOfFiniteType M.genericFibre.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd M.group.X.hom (Spec.algebraMap R F)))
  have : IsIso M.genericIso.inv.hom.hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map M.genericIso.inv.hom.hom))
  rw [← Over.w M.genericIso.inv.hom.hom]
  infer_instance

/-- The two morphisms induce local isomorphisms for the canonical rational-point topologies. -/
theorem localFieldIsogeny (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine H.X.left] (f : G ⟶ H) (g : H ⟶ G) (n : ℕ) :
    LocalFieldIsogenyStatement F f g n := by
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : TopologicalSpace (rationalPoints H) := rationalPointTopology F H.X
  rintro ⟨M⟩ ⟨N⟩ hn hgf hfg
  have : LocallyOfFiniteType G.X.hom := locallyOfFiniteType_of_model M
  have : LocallyOfFiniteType H.X.hom := locallyOfFiniteType_of_model N
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  have : T2Space (rationalPoints H) := rationalPoint_t2Space F H
  have : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  have : IsTopologicalGroup (rationalPoints H) := rationalPoint_isTopologicalGroup F H
  exact powerInverse (rationalPoints.map f) (rationalPoints.map g) (ringChar 𝓀[F]) n
    ⟨M.localFieldCongruenceOpenSubgroup 1, M.localField_isProP_congruenceSubgroupAt 1⟩
    ⟨N.localFieldCongruenceOpenSubgroup 1, N.localField_isProP_congruenceSubgroupAt 1⟩
    hn (continuous_rationalPointMap F f.hom.hom) (continuous_rationalPointMap F g.hom.hom) hgf hfg

end Langlands.Ngo.Nonstandard
