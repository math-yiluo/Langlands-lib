import Langlands.Endoscopy.Weighted.PinnedFramePosition
import Langlands.Endoscopy.Weighted.AlignedLie

/-! # A single regularity test and a common central translation -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped ValuativeRel CategoryTheory.MonObj
namespace Langlands.Endoscopy.Weighted
open GroupScheme RationalLie GeometricLie StableToralClassProof
open scoped GroupScheme.Lie.FieldLie RationalLie GeometricLie
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency.types false

/-- Geometric conjugacy preserves both the nonzero discriminant and the
maximal torus representing the full centralizer. -/
theorem RationalLie.RegularTorus.of_geometric_conjugacy {F K : Type} [Field F] [CharZero F]
    [Field K] [Algebra F K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
    {x y : Space G} (hx : RegularTorus x) (hy : LieConjugateOver K x y) : RegularTorus y := by
  obtain ⟨g, hg⟩ := hy
  refine ⟨?_, ?_⟩
  · have h : lieDiscriminant F y = lieDiscriminant F x := by
      apply (algebraMap F K).injective
      rw [← discriminant_extend, ← discriminant_extend, ← hg, discriminant_adjoint]
    exact h.trans_ne hx.1
  obtain ⟨T, t, ht, hc⟩ := hx.2
  have hid : IsClosedSubgroup (𝟙 G) := by
    change IsClosedImmersion (𝟙 G.X.left)
    infer_instance
  let Z := lieKernelMapLinear G (Algebra.ofId F K) x
  let v : G.affinePoints (CommAlgCat.of F K) := g
  have hu : (G.affinePointsTarget (𝟙 G) (CommAlgCat.of F K)).range = ⊤ := by
    apply MonoidHom.range_eq_top.mpr
    intro a
    exact ⟨a, Category.comp_id a⟩
  apply DiagramFrameOrbit.regular hid hid ht y Z v
  · rw [hu, Subgroup.map_top, MonoidHom.range_eq_top.mpr (MulAut.conj v).surjective]
  · rw [hu, inf_top_eq, Category.comp_id]
    ext a
    symm
    change a ∈ (SubgroupFunctor.range t).carrier ((algSpec (CommRingCat.of F)).obj
      (op (CommAlgCat.of F K))) ↔ _
    rw [hc.2, Lie.mem_elementCentralizer_adjoint_iff, MulAction.mem_stabilizer_iff]
    rfl
  · rw [leviLieTransport, Lie.targetMapLinear_id, LinearMap.id_apply]
    exact hg.symm

private theorem central_bracket {F : Type} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {x : Space G}
    (hx : Lie.elementCentralizer G x.toMul = ⊤) (y : Space G) : ⁅x, y⁆ = 0 := by
  let c := Lie.finiteCoordinates G
  have hy : y ∈ Lie.elementCentralizerLie G x.toMul := by
    rw [Lie.elementCentralizerLie_eq_top_of_elementCentralizer_eq_top G x.toMul hx]
    exact Submodule.mem_top
  apply (c.equiv (.of (CommRingCat.of F) F)).injective
  rw [← Lie.adjointDifferentialLieHom_apply_bracket, map_zero]
  exact (Lie.mem_elementCentralizerLie_iff_adjointDifferential_self c x.toMul y.toMul).mp hy

private theorem regular_image {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    [IsAlgClosed K] {G H M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom M.X.hom]
    {i : M ⟶ G} {j : M ⟶ H} (a : LeviPreimage.Aligned K i j)
    (hG : IsConnectedReductive G) (hH : IsConnectedReductive H) {x y : Space M}
    (hx : RegularTorus (Lie.targetMapLinear i F x)) (hy : LieConjugateOver K x y) :
    RegularTorus (Lie.targetMapLinear j F y) := by
  have := hG.smooth
  have := hH.smooth
  apply (a.regular hG x hx).of_geometric_conjugacy (K := K)
  obtain ⟨g, hg⟩ := hy
  refine ⟨g ≫ j.hom.hom, ?_⟩
  rw [lieKernelMapLinear_targetMapLinear, adjoint_comp_targetMapLinear, hg,
    lieKernelMapLinear_targetMapLinear]

namespace Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

universe a b d e w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

namespace PinnedLevi.GeometricTarget.CompactFamily
open Langlands.Geometry.Building TwistedConjugacy DiagramTwistedPointProof
open DiagramFrame.Logarithm.Parameter.Family

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  {W : GeometricTarget J C} {j : P.L.rows.regular} {hp : D.HasPinning}
  {I : DiagramJordan D (W.point (P.L.q j.val))}
  {x : C.O.diagramLocus (W.point (P.L.q j.val))} {Q : DiagramFrame D}
  {K : W.CompactFamily j hp I x Q} {i : {k // K.pairs.survives k}}
  {R : K.Descent i} (H : R.Covers)

namespace Descent.Covers
local notation "Ω" => SeparableClosure F
local notation "M₁" => R.placement.lower
local notation "N₀" => H.attached i

/-- The single base vector in the reference connected centralizer. -/
def BaseRegular : Prop :=
  RegularTorus (Lie.targetMapLinear ((M₁).f ≫ (N₀).large) F (M₁).x)

variable (y : Fin (Nat.card {k // K.pairs.survives k}))
local notation "N₁" => H.attached (R.common.z y)

theorem regular_at (hr : H.BaseRegular) (q : R.placement.lower.Classes) :
    RegularTorus (Lie.targetMapLinear ((M₁).f ≫ (N₁).large) F ((M₁).point q)) := by
  have : IsAlgClosed Ω := IsSepClosed.isAlgClosed_of_perfectField Ω
  exact regular_image (x := (M₁).x) (((N₀).aligned (N₁)).restrict (M₁).f)
    (N₀).reductive (N₁).reductive hr ((M₁).small.mem q)

/-- The cover is identified over the smaller Levi and the chosen lift of
the reference base vector is respected. -/
structure CompatibleChart where
  C : Attached.PositionChart
    (S := R.common) (b := y) (M₁) (N₁)
  e : H.base.cover.P ≅ C.M.group
  proj : H.base.cover.f ≫ C.e.hom = e.hom ≫ C.shift.D.f
  lift : Lie.targetMapLinear e.hom F H.base.lift.w = C.u

namespace CompatibleChart
variable {H y} (B : H.CompatibleChart y)

theorem translation : Lie.targetMapLinear B.C.e.hom F H.base.lift.z = B.C.shift.Z := by
  have he := (congrArg (Lie.targetMapLinear B.C.e.hom F) H.base.lift.image).trans B.C.base
  rw [map_add] at he
  have h := congrArg (fun f => Lie.targetMapLinear f F H.base.lift.w) B.proj
  simp only [Lie.targetMapLinear_comp, LinearMap.comp_apply, B.lift] at h
  exact add_left_cancel ((congrArg (· + Lie.targetMapLinear B.C.e.hom F H.base.lift.z) h.symm).trans he)

theorem central (z : Space (N₁).point.D) :
    ⁅B.C.L₁.exponentialVector B.C.low.hom B.C.shift.Z, z⁆ = 0 := by
  rw [← B.translation, B.C.vector]
  have := (N₁).reductive.smooth
  exact central_bracket (H.realization (R.common.z y)).central z

def position (hr : H.BaseRegular) := B.C.position B.central (H.regular_at y hr)

end CompatibleChart
end Descent.Covers
end PinnedLevi.GeometricTarget.CompactFamily
end Unramified
end Langlands.Endoscopy.Weighted
