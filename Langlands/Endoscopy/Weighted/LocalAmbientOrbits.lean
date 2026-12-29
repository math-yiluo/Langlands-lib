import Langlands.Endoscopy.Weighted.AmbientLieClasses
import Langlands.Endoscopy.Weighted.ToralClasses
import Langlands.Endoscopy.Weighted.LocalChamberEquiv
import Langlands.GroupScheme.Lie.TorusElementCentralizer
import Langlands.GroupScheme.Rational.MaximalSplitTorusCentralizer
import Langlands.GroupScheme.IntegralModel.Multiplicative

/-! # Ambient stable orbit of the local Lie family -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie
open Nonstandard Langlands.Ngo.Nonstandard CommutingPerturbation StableOrbit
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie RationalLie

universe u v w
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

/-- A toral full centralizer of a vector in a cocharacter Levi lies in
that Levi, as a subgroup functor on all test schemes. -/
theorem GeometricLie.toralCentralizer_le {F : Type u} [Field F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [IsAffineHom M.X.hom] [LocallyOfFiniteType G.X.hom] {i : M ⟶ G}
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    (hi : (Dynamic.centralizer χ).IsRepresentedBy i) (x : RationalLie.Space M)
    (ht : ToralCentralizer G (Lie.targetMapLinear i F x).toMul) :
    Lie.elementCentralizer G (Lie.targetMapLinear i F x).toMul ≤ SubgroupFunctor.range i := by
  have : IsAffineHom (Gm (Spec (CommRingCat.of F))).toGrp.X.hom := isAffineHom_gm _
  obtain ⟨T, j, -, hj⟩ := ht
  have hc := (Lie.range_le_elementCentralizer_iff_mem_torusCentralizerLie χ
    (Lie.targetMapLinear i F x).toMul).mpr (by
      rw [Lie.mem_torusCentralizerLie, torusCentralizer_gm_eq_dynamicCentralizer, ← hi.2]
      exact ⟨x.toMul.val, rfl⟩)
  rw [← hj.2, hi.2, ← torusCentralizer_gm_eq_dynamicCentralizer]
  exact range_le_torusCentralizer_of_factor χ j (hj.factorHom χ hc) (hj.factorHom_comp χ hc)

namespace LocalLieFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
    (b : RegularParameter π ρ S)

local notation "K" => SeparableClosure F

/-- The rational base vector for the ambient stable class. -/
def ambientBaseVector : RationalLie.Space C.G := Lie.targetMapLinear C.i F (U.y b)

theorem ambientBase_toral : ToralCentralizer C.G (U.ambientBaseVector b).toMul := by
  obtain ⟨X, hX⟩ := toralOrbit_surjective S b.val
  obtain ⟨m, hm⟩ := U.base_diagonalizes hX
  exact hm.ambient (toralRegular_of_toralOrbit b hX)

theorem ambientBase_centralizer :
    Lie.elementCentralizer C.G (U.ambientBaseVector b).toMul ≤ SubgroupFunctor.range C.i :=
  toralCentralizer_le ((C.centralizer_iff _).mpr (C.chart_zeros 0)) (U.y b)
    (U.ambientBase_toral b)

/-- The chosen class representatives in the weighted integral are exactly one per
rational ambient orbit in the separable stable class of the base vector. -/
theorem ambientBase_representatives : LieOrbitRepresentatives (rationalPoints C.G)
    (rationalStableOrbit (extend K C.G (U.ambientBaseVector b))) (U.family.data b).point := by
  have hi := (C.centralizer_iff _).mpr (C.chart_zeros 0)
  have hs : isotropy (Points K C.G) (extend K C.G (U.ambientBaseVector b)) ≤
      leviPoints K (C.torusMap (C.chartVector 0)) := by
    intro g hg
    exact hi.2.le _ (U.ambientBase_centralizer b _
      ((Lie.mem_elementCentralizer_adjoint_iff C.G (U.ambientBaseVector b).toMul g).mpr hg))
  exact ambientRepresentatives C.redG hi (U.y b) hs (U.orbit b).A

theorem ambientBase_transport (c : LeviClasses (U.y b)) :
    ambientTransporter C.i (U.y b) (U.orbit b).A c • (extend K C.G (U.ambientBaseVector b)).val =
      (extend K C.G ((U.family.data b).point c)).val :=
  ambientTransporter_smul C.i (U.y b) (U.orbit b).A c

end LocalLieFamily
end Langlands.Endoscopy.Weighted
