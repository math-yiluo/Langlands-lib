import Langlands.Endoscopy.Weighted.LocalAmbientOrbits
import Langlands.Endoscopy.Weighted.OrdinaryChart
import Langlands.Endoscopy.Weighted.ScalarInvariant
import Langlands.GroupScheme.Lie.CommutingSemisimpleTorus
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # The ordinary torus and its cocycles in the ambient group -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalLieFamily.OrdinaryChart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie
open Nonstandard StableOrbit LocalDuality GroupScheme.Lie
open scoped CategoryTheory.MonObj ValuativeRel RationalLie GeometricLie

universe u v w
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    {b : RegularParameter π ρ S} {X : ToralPoint D (SeparableClosure F)}
    (A : OrdinaryChart U b X)

local notation "K" => SeparableClosure F

/-- The ordinary chart's torus in the ambient group. -/
def ambient : A.T.toGrp ⟶ C.G := A.j ≫ C.i

theorem ambient_represents :
    (elementCentralizer C.G (U.ambientBaseVector b).toMul).IsRepresentedBy A.ambient := by
  have hi := ((C.centralizer_iff _).mpr (C.chart_zeros 0)).1
  have hj := A.hj.1
  refine ⟨inferInstanceAs (Mono (A.j.hom.hom ≫ C.i.hom.hom)), le_antisymm ?_ ?_⟩
  · intro W g hg
    obtain ⟨v, rfl⟩ := SubgroupFunctor.mem_range.mp hg
    have hv : v ≫ A.j.hom.hom ∈ (elementCentralizer C.M (U.y b).toMul).carrier W :=
      (A.hj.pointsEquiv W v).property
    intro R _ _ a
    change Commute (constant C.G (a ≫ v ≫ (A.j ≫ C.i).hom.hom))
      (lieKernelMap C.G (Algebra.ofId F R) (targetMap C.i F (U.y b).toMul)).val
    rw [Grp.comp_hom_hom, ← Category.assoc v, ← Category.assoc a,
      commute_constant_iff, lieKernelMap_target, ← targetMap_conjugation]
    exact congrArg (targetMap C.i R) ((commute_constant_iff _ _ _).mp (hv R a))
  · intro W g hg
    obtain ⟨v, rfl⟩ := SubgroupFunctor.mem_range.mp (U.ambientBase_centralizer b W hg)
    have hv := mem_elementCentralizer_of_comp_mono C.i hi (U.y b).toMul v hg
    obtain ⟨t, ht⟩ := SubgroupFunctor.mem_range.mp (A.hj.2.ge _ hv)
    exact SubgroupFunctor.mem_range.mpr ⟨t, by rw [ambient, Grp.comp_hom_hom, ← Category.assoc, ht]⟩

theorem ambient_maximal : IsMaximalTorus A.ambient := by
  obtain ⟨T, j, hm, hj⟩ := U.ambientBase_toral b
  have h := hm.iso_comp (A.ambient_represents.isoOfIsRepresentedBy hj)
  rwa [SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp] at h

/-- A cocycle whose ambient image is the coboundary of the chosen Levi
transporter is precisely the cocycle used to compute the ordinary class. -/
theorem cocycle_eq (c : LeviClasses (U.y b))
    (z : TwistedConjugacy.Cocycle Gal(K/F) (Points K A.T.toGrp))
    (hz : ∀ σ : Gal(K/F), z.val σ ≫ A.ambient.hom.hom =
      (ambientTransporter C.i (U.y b) (U.orbit b).A c)⁻¹ *
        (σ • ambientTransporter C.i (U.y b) (U.orbit b).A c)) :
    z = centralizerCocycle K C.M (U.y b) A.j A.hj ((U.orbit b).A.repr c) := by
  apply Subtype.ext
  funext σ
  apply A.ambient_represents.1.right_cancellation
  rw [hz, ambient, Grp.comp_hom_hom, ← Category.assoc, centralizerCocycle_comp]
  let f := C.M.affinePointsTarget C.i (CommAlgCat.of F K)
  let p := ((U.orbit b).A.repr c).val
  change _ = f (p⁻¹ * σ • p)
  rw [map_mul, map_inv]
  exact congrArg ((f p)⁻¹ * ·) (DFunLike.congr_fun
    (C.M.affinePointsTarget_naturality C.i (CommAlgCat.ofHom σ.toAlgHom)) p)

end Langlands.Endoscopy.Weighted.LocalLieFamily.OrdinaryChart
