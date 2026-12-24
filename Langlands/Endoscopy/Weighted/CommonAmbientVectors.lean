import Langlands.Endoscopy.Weighted.CommonLift
import Langlands.Endoscopy.Weighted.DiagramMatchingConstruction
import Langlands.Endoscopy.Weighted.DiagramLeviShiftProof
import Langlands.Endoscopy.Weighted.DiagramLeviCoverProof

/-! # Common representatives in the ambient pinned group -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular} {s c h b₀ g : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
set_option maxHeartbeats 1600000
open DiagramLieCoverTorus DiagramLieCoverClass DiagramLeviCoverProof
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

namespace CommonTwists
variable {v₀ : DiagramPinned F (SeparableClosure F)}
    {J : DiagramJordan D gamma} {Q₁ : DiagramUnramified O J.ε} {A₁ : DiagramLeviPosition L v₀}
    (T : DiagramMatchingConstruction C M j J Q₁ U A₁)

/-- Inclusion of the ordinary common Levi into the pinned ambient group. -/
def ambientInclusion := T.twists.shift.face.incl ≫ T.lower.incl

private theorem push_inner (y : Ω ⊗[ℤ] g.datum.Y) :
    T.lower.push.toLinearMap.baseChange Ω (T.shift.inner.toLinearMap.baseChange Ω y) = y := by
  have h : T.lower.push.toLinearMap ∘ₗ T.shift.inner.toLinearMap = LinearMap.id :=
    LinearMap.ext T.second
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h, LinearMap.baseChange_id,
    LinearMap.id_apply]

/-- The shift at the small Levi maps to the original central element,
including its component in the center of the ambient group. -/
theorem ambient_center (R₁ : T.twists.Refined) :
    Lie.targetMapLinear (ambientInclusion T) F R₁.Z₀ = T.matching.parameter.q.2 := by
  obtain ⟨w, hw, hz⟩ := R₁.transports
  have hc : T.twists.shift.face.push.toLinearMap.baseChange Ω
      ((centralLattice T.twists.lower.datum).subtype.baseChange Ω
        (T.twists.shift.small.center.baseChange Ω w)) =
      (centralLattice T.n.datum).subtype.baseChange Ω (T.shift.center.baseChange Ω w) := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    exact DiagramLeviShiftProof.baseChange_comm T.twists.shift.center w
  apply Lie.lieKernelMapLinear_base_injective F Ω g.group
  rw [ambientInclusion, Lie.targetMapLinear_comp, LinearMap.comp_apply,
    lieKernelMapLinear_targetMapLinear, lieKernelMapLinear_targetMapLinear, central_eq hz,
    central_eq hw, diagramCentralVector, ← vec_torus T.twists.shift.face.torus, hc,
    DiagramLeviShiftProof.subtype_center, ← vec_torus T.lower.torus, push_inner T]
  rfl

/-- All the ordinary representatives map into the same regular ambient
class. First insert the smaller cover into the inner Levi, then take the
central shift and use the comparison of cocharacters at the lower face. -/
theorem ambient_class (R₁ : T.twists.Refined) (q : T.twists.Classes) :
    Lie.targetMapLinear (ambientInclusion T) F (T.twists.representative q) ∈
      stableToralClass g.pin (diagramToralPoint g.datum Ω
        (diagramSecondCoordinates Ω L.C (R₁.u, R₁.v, R₁.w))) := by
  obtain ⟨-, hmap, Z, hz, hZ, hcomm, -⟩ := T.twists.identifies
  have hu : (stableToralClass h.pin (L.barredPoint R₁.u R₁.v)).Nonempty :=
    ⟨R₁.Ybar, R₁.source⟩
  have he := (diagramLeviShift T.twists.shift.small R₁.u R₁.v R₁.w R₁.regular _ R₁.central hu).2.1
  have heq := he.unique hz R₁.transports
  subst Z
  let i : T.twists.Twists := ⟨0, T.twists.family.classes.pos⟩
  have hm : T.twists.representative q ∈ R₁.toShift.shifted.locus := (R₁.refinement i).reps.mem q
  obtain ⟨Y, hy, hY⟩ := R₁.toShift.shifted.shift_bij.surjOn hm
  rw [← R₁.toShift.stable_eq] at hy
  have hy' := hmap hy
  rw [R₁.barred] at hy'
  have hx := ((diagramLeviShift T.shift R₁.u R₁.v R₁.w R₁.regular _ R₁.central hu).2.2 _ hZ).2.1.mapsTo hy'
  rw [← hcomm, show T.twists.shift.small.shift R₁.Z₀ Y = T.twists.representative q from hY] at hx
  obtain ⟨u, hu'⟩ := (mem_iff_vec T.n.pin _ _).mp hx
  rw [ambientInclusion, Lie.targetMapLinear_comp, LinearMap.comp_apply]
  apply (mem_iff_vec g.pin _ _).mpr
  refine ⟨u ≫ T.lower.incl.hom.hom, ?_⟩
  rw [lieKernelMapLinear_targetMapLinear, adjoint_target, hu', DiagramShiftData.point,
    ← vec_torus T.lower.torus, push_inner T]

open DiagramInnerClassProof

def ambientCoverInclusion := T.twists.face.face.incl ≫ T.upper.incl

/-- Toral parameter on the simply connected cover of the whole ambient group. -/
def ambientCoverPoint (R₁ : T.twists.Refined) : ToralPoint v₀.datum Ω :=
  diagramToralPoint v₀.datum Ω (A₁.e.toLinearMap.baseChange Ω
    (L.C.h.toLinearMap.baseChange Ω (diagramBarredCoordinates Ω L.C (R₁.u, R₁.v))))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private theorem cover_eval (A₁ : DiagramLeviPosition L v₀) (i : v₀.datum.I)
    (x : Ω ⊗[ℤ] L.E.Y) :
    diagramToralPoint v₀.datum Ω (A₁.e.toLinearMap.baseChange Ω x) (v₀.datum.datum.root i) =
      diagramToralPoint g.datum Ω (L.C.e.baseChange Ω x)
        (g.datum.datum.root (A₁.index i)) := by
  induction x using TensorProduct.inductionOn with
  | tmul c y =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, diagramToralPoint_tmul,
      diagramToralPoint_tmul]
    have hy := A₁.cover.roots i (A₁.e y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      RootPairing.root'] at hy ⊢
    exact congrArg (fun t : ℤ => c * (t : Ω)) hy.symm
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, hx, hy]

theorem ambientCoverPoint_regular (R₁ : T.twists.Refined) :
    ToralRegular (ambientCoverPoint T R₁) := by
  intro i
  have h := R₁.regular (A₁.index i)
  rw [DiagramInnerClassProof.second_eq, map_add, LinearMap.add_apply, diagramToralPoint_central, add_zero,
    ← cover_eval A₁ i] at h
  exact h

theorem ambient_cover_class (R₁ : T.twists.Refined) (k : R₁.Index) :
    Lie.targetMapLinear (ambientCoverInclusion T) F (R₁.point k) ∈
      stableToralClass v₀.pin (ambientCoverPoint T R₁) := by
  have hm := T.twists.identifies.2.1 (R₁.reps.mem k)
  obtain ⟨hpoint, -, -, hc⟩ := (diagramInnerClass T.inner).2.2 R₁.u R₁.v R₁.w R₁.regular
  rw [R₁.barred, (hc ⟨R₁.Ybar, R₁.source⟩).2.1, hpoint, LinearMap.baseChange_comp,
    LinearMap.comp_apply] at hm
  obtain ⟨u, hu⟩ := (mem_iff_vec T.p.pin _ _).mp hm
  rw [ambientCoverInclusion, Lie.targetMapLinear_comp, LinearMap.comp_apply]
  apply (mem_iff_vec v₀.pin _ _).mpr
  refine ⟨u ≫ T.upper.incl.hom.hom, ?_⟩
  have he : T.upper.push.toLinearMap ∘ₗ T.inner.inner.toLinearMap = A₁.e.toLinearMap :=
    LinearMap.ext T.first
  rw [lieKernelMapLinear_targetMapLinear, adjoint_target, hu, ← vec_torus T.upper.torus,
    ambientCoverPoint, ← he, LinearMap.baseChange_comp, LinearMap.comp_apply]

end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
