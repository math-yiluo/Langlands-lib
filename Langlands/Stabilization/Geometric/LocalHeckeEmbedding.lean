import Langlands.Stabilization.Geometric.LeviPlaceTests
import Langlands.Stabilization.Geometric.LeviComponentEmbedding
import Langlands.Stabilization.Ordinary.Spectral.CentralValuationFibres

/-! # Compact local Hecke functions as measured tests -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula.Ordinary
open Langlands.AlgebraicGeometry.PointTopology _root_.AlgebraicGeometry Topology
open Langlands.Global.AdelicGroupPoints Langlands.Plancherel Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open scoped Classical CategoryTheory.MonObj

universe u w
namespace Langlands.Stabilization.Geometric
open GeometricTests LocalLeviTests
attribute [local instance] Component.pointTopology RationalTest.component_affine
  RationalTest.component_finiteType RationalTest.component_group RationalTest.component_hausdorff
  RationalTest.component_locallyCompact RationalTest.component_disconnected

section Local
variable {k : Type u} [Field k] [CharZero k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (C : Component k)

/-- The kernel in logarithmic coordinates is the common norm kernel of rational characters. -/
theorem Component.padicChart_kernel :
    (C.padicChart.kernel : Set C.points) = rationalCommonNormKernel C.G := by
  rw [← rationalNormLogarithm_ker]
  ext x
  rw [SetLike.mem_coe, SetLike.mem_coe, MonoidHom.mem_ker]
  have hq : (1 : ℝ) < (LocalField.residueCardinality k : ℝ) := by
    exact_mod_cast LocalField.residueCardinality_gt_one k
  change (-Real.log (LocalField.residueCardinality k : ℝ)) •
      (rationalNormLogarithm C.G x).toAdd = 0 ↔ _
  rw [smul_eq_zero, or_iff_right (neg_ne_zero.mpr (Real.log_pos hq).ne')]
  rfl

theorem Component.compact_central_fibre {Z : Subgroup C.points} (hZ : IsClosed (Z : Set C.points))
    (hz : Z ≤ Subgroup.center C.points) (b : RealCharacterDual k C.G) :
    IsCompact ((Z : Set C.points) ∩ (fun x => C.padicChart.linear (Additive.ofMul x)) ⁻¹' {b}) := by
  apply Ordinary.Spectral.compact_height_fibre
  rw [C.padicChart_kernel, ← Ordinary.Spectral.ordinaryChart_kernel C.reductive]
  exact Ordinary.Spectral.compact_central_kernel C.reductive hZ hz

end Local

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character} {K : ArchCompact W V}

theorem LocalLeviTests.centralImage_closed (W : GlobalCentralTorus M) (v : Place F)
    (j : (M.localGroup v).Index) : IsClosed (centralImage W v j : Set ((M.localGroup v).component j).points) := by
  let : IsAffine (W.localTorus v).Z.X.left := (W.localTorus v).induced.isAffine
  have : IsClosedImmersion ((W.localTorus v).embed j).hom.hom.left := (W.localTorus v).closed _
  exact (isClosedEmbedding_rationalPointMap (AtPlace F v) ((W.localTorus v).embed j).hom.hom).isClosed_range

private local instance (v : FinitePlace F) : ValuativeRel (AtPlace F (.inr v)) :=
  (CompletionPadic.topologicalData v).valuativeRel
private local instance (v : FinitePlace F) : IsNonarchimedeanLocalField (AtPlace F (.inr v)) :=
  (CompletionPadic.topologicalData v).localField

namespace LeviPlaceTests
variable (D : LeviPlaceTests.{u,w} ζ K)

theorem ordinary_eq (i : V) : D.ordinary i = localHecke ζ K i := by
  rcases i with ⟨v|v,hv⟩
  · rfl
  apply le_antisymm
  · rintro _ ⟨g,hg,rfl⟩
    exact ⟨LocalLeviTests.hecke D.unitary v (D.chart v hv) (D.frame ⟨.inr v,hv⟩) K hv g,
      fun j => (mem_centralCompact.mp ((Submodule.mem_iInf _).mp hg j)).2⟩
  intro f hf
  let χ := imageCharacter D.unitary (.inr v)
  let g := fun (j : (M.localGroup (.inr v)).Index) (x : ((M.localGroup (.inr v)).component j).points) =>
    f ⟨j,x⟩
  have hg (j) : ∃ a ∈ centralCompact ((M.localGroup (.inr v)).component j).padicChart
      (centralImage W (.inr v) j) (χ j), a.val = g j := by
    have hz := RationalTest.center_le (W.localTorus (.inr v)) j
    refine exists_mem_centralCompact _ _ (Component.compact_central_fibre _
      (centralImage_closed W (.inr v) j) hz) ?_ ?_ (hf.2 j)
    · refine level_of_scalar_translates hz ((IsLocallyConstant.iff_eventually_eq _).mpr
        (hf.1.smooth j)) ?_ (hf.2 j)
      rintro _ ⟨z,rfl⟩
      exact ⟨_,fun x => hf.1.central j x z⟩
    · intro z x
      obtain ⟨t,rfl⟩ := (identify W (.inr v) j).surjective z
      unfold χ
      rw [imageCharacter_apply]
      exact hf.1.central j x t
  choose a ha he using hg
  refine ⟨fun j => ⟨a j,(mem_centralCompact.mp (ha j)).1⟩,
    (Submodule.mem_iInf _).mpr fun j => ha j, ?_⟩
  funext x
  exact congrFun (he x.1) x.2

theorem localHecke_le_range (i : V) : localHecke ζ K i ≤ LinearMap.range (D.embed i) := by
  rw [← D.ordinary_eq i]
  rcases i with ⟨v|v,hv⟩
  · exact fun f hf => ⟨⟨f,hf⟩,rfl⟩
  rintro _ ⟨f,_,rfl⟩
  exact ⟨f,rfl⟩

/-- The canonical inclusion preserves the actual function at every point. -/
def fromHecke (i : V) : localHecke ζ K i →ₗ[ℂ] (D.tests i).Test :=
  ((D.embed i).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (D.faithful i))).choose.comp
    (localHecke ζ K i).subtype

theorem embed_fromHecke (i : V) : (D.embed i).comp (D.fromHecke i) = (localHecke ζ K i).subtype := by
  let h := (D.embed i).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (D.faithful i))
  apply LinearMap.ext
  intro f
  obtain ⟨g,hg⟩ := D.localHecke_le_range i f.property
  change D.embed i (h.choose f.val) = f.val
  rw [← hg]
  exact congrArg (D.embed i) (LinearMap.congr_fun h.choose_spec g)

end LeviPlaceTests
end Langlands.Stabilization.Geometric
