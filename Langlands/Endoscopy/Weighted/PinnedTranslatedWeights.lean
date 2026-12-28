import Langlands.Endoscopy.Weighted.DiagramTranslatedAction
import Langlands.Endoscopy.Weighted.DiagramPinnedOriginProof
import Langlands.Endoscopy.Weighted.DiagramUnramifiedProof

/-! # The adjoint action of the original centralizer point in pinned coordinates -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures
open DiagramUnramifiedCharts

attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

universe a b d e v w

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

namespace PinnedLevi
open Langlands.Geometry.Building TwistedConjugacy
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
open DiagramPinnedOriginProof DiagramUnramifiedProof DiagramOriginalDirection
attribute [local instance] DiagramOriginalDirection.affineEndo finiteEndo finiteAmbient

namespace Base
variable {Q : DiagramUnramified C.O ε} (z : Base J Q)

local notation "g₀" => D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 Q.pair.g₀
local notation "ν₀" => affinePointsTarget D.T.toGrp D.t 𝔸 Q.coordinate.ν
local notation "x₀" => twistRationalMap F D.G z.point.x
local notation "M₀" => D.G.affinePointsTarget m 𝔸

/-- The change of coordinates at the geometric torsion point. -/
theorem torsion_eq : (g₀) * ((x₀) * C.O.x) * (g₀)⁻¹ = (ν₀) := by
  have h := Q.point.transform
  rw [← z.base, Q.point.origin, ← (space T).mul_left] at h
  have hc := (space T).conj_chart C.O.δ ((x₀) * C.O.x) (g₀)⁻¹
  have hg : (space T).ad C.O.δ (g₀) = (g₀) := by
    change ((space T).ad C.O.δ).toMonoidHom _ = _
    rw [C.O.action]
    exact conjugator_fixed Q.pair
  rw [TraceFormula.twistedConj_apply, inv_inv, map_inv, hg] at hc
  exact ((space T).left_bijective C.O.δ).injective (hc.symm.trans h)

private theorem moved {B : Type} [Group B] (g x t u d : B)
    (h : g * (x * t⁻¹) * g⁻¹ = u) (hd : t * d * t⁻¹ = g) :
    g * x = u * t * d := by
  rw [← h, ← hd]
  group

/-- The pinning correction is on the left of the rational origin action. -/
theorem translated_eq : (M₀) (g₀) * (M₀) (x₀) =
    (M₀) (ν₀) * correction T * G.affinePointsTarget T.δ.hom 𝔸 ((M₀) (g₀)) := by
  apply moved
  · have h := congrArg (M₀) z.torsion_eq
    rw [map_mul, map_mul, map_mul, map_inv, C.compatible.correction, L.geometric_correction] at h
    exact h
  · rw [← pinned_action, target_comm J.action, conjugator_fixed]

private theorem transport {B : Type} [Group B] (d : B →* B) (g x t u y : B)
    (h : g * x = u * t * d g) :
    g * (x * d y * x⁻¹) * g⁻¹ = u * (t * d (g * y * g⁻¹) * t⁻¹) * u⁻¹ := by
  rw [map_mul, map_mul, map_inv]
  calc
    _ = (g * x) * d y * (g * x)⁻¹ := by group
    _ = _ := by rw [h]; group

private theorem coeff_adjoint (y : G.affinePoints 𝔸) :
    G.affinePointsTarget z.point.adjoint.hom 𝔸 y =
      (M₀) (x₀) * G.affinePointsTarget T.δ.hom 𝔸 y * ((M₀) (x₀))⁻¹ := by
  let x := rationalPoints.map m z.point.x
  have hc : G.constantPoint x (SplitExistence.extPoint Ω) = twistRationalMap F G x := by
    apply Over.OverMorphism.ext
    change baseMap F Ω ≫ x.left = baseMap F Ω ≫ (rationalCoeffEquiv F G x).left
    rw [rationalCoeffEquiv_left]
  rw [← DiagramCompactTorusProof.twistRationalMap_map]
  change y ≫ (T.δ.hom ≫ (G.innerIso x).hom).hom.hom = _
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]
  erw [hc]
  rfl

variable (Q) in
/-- Ambient geometric conjugator induced by the given point of the cover. -/
def conjugator : (𝔹).obj G ≅ (𝔹).obj G :=
  ((𝔹).obj G).innerIso (rationalPoints.map ((𝔹).map m) (GeometricLie.sectionOver Ω (g₀)))

private theorem comp_map {k : Type} [Field k] {R S H : GroupScheme (Spec (CommRingCat.of k))}
    (f : R ⟶ S) (g : S ⟶ H) (x : rationalPoints R) :
    rationalPoints.map (f ≫ g) x = rationalPoints.map g (rationalPoints.map f x) := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

private theorem coeff_inner {k K : Type} [Field k] [Field K] [Algebra k K]
    {R : GroupScheme (Spec (CommRingCat.of k))} (u y : rationalPoints (baseChanged k K R)) :
    baseChangeCoeffEquiv k K R (rationalPoints.map ((baseChanged k K R).innerIso u).hom y) =
      baseChangeCoeffEquiv k K R u * baseChangeCoeffEquiv k K R y * (baseChangeCoeffEquiv k K R u)⁻¹ := by
  rw [rationalPoints_map_innerIso]
  change baseChangeCoeffEquiv k K R (u * y * u⁻¹) = _
  rw [map_mul, map_mul, map_inv]

local notation "c₀" => baseChangeCoeffEquiv F Ω G

variable (Q) in
private theorem coeff_conj (y : rationalPoints ((𝔹).obj G)) :
    (c₀) (rationalPoints.map (conjugator Q).hom y) = (M₀) (g₀) * (c₀) y * ((M₀) (g₀))⁻¹ := by
  rw [conjugator, coeff_inner, baseChangeCoeffEquiv_map, sectionOver_eq, MulEquiv.apply_symm_apply]

variable (p : DiagramOriginalPinning T)

private theorem coeff_translate (ν : affinePoints D.T.toGrp 𝔸) (y : rationalPoints ((𝔹).obj G)) :
    (c₀) (rationalPoints.map (p.translate ν) y) =
      (M₀) (affinePointsTarget D.T.toGrp D.t 𝔸 ν) *
        G.affinePointsTarget T.pinning.θ.asIso.hom 𝔸 ((c₀) y) *
        ((M₀) (affinePointsTarget D.T.toGrp D.t 𝔸 ν))⁻¹ := by
  rw [DiagramOriginalPinning.translate, comp_map, coeff_inner, ← comp_map, p.torus,
    ← Functor.map_comp, baseChangeCoeffEquiv_map]
  erw [baseChangeCoeffEquiv_map F Ω (D.t ≫ m), MulEquiv.apply_symm_apply, target_comp]

/-- The adjoint action on the connected centralizer transports by the same
conjugator that identifies the fixed tori. -/
theorem adjoint_square : (𝔹).map z.point.adjoint.hom ≫ (conjugator Q).hom =
    (conjugator Q).hom ≫ p.translate Q.coordinate.ν := by
  apply DiagramCompactTorusProof.ext_points p.pin.isConnectedReductive p.pin.isConnectedReductive
  intro y
  apply (c₀).injective
  rw [comp_map, comp_map, coeff_conj, coeff_translate, coeff_conj, baseChangeCoeffEquiv_map,
    z.coeff_adjoint, pinned_action]
  exact transport _ _ _ _ _ _ z.translated_eq

theorem torus_square :
    (((𝔹).map (Q.torus.a ≫ z.direction.i)) ≫ (𝔹).map z.point.incl) ≫ (conjugator Q).hom =
      CommGroupScheme.groupHom (p.fixedMap Q) ≫ p.pin.inclusion := by
  let g := GeometricLie.sectionOver Ω (g₀)
  have h := Q.pair.conjG
  unfold GeometricLie.ConjugatesTori at h
  change (_ ≫ _) ≫ (((𝔹).obj G).innerIso (g ≫ ((𝔹).map m).hom.hom)).hom =
    (((𝔹).map Q.torus.w ≫ CommGroupScheme.groupHom Q.pair.c.hom) ≫
      CommGroupScheme.groupHom p.chart.hom) ≫ p.pin.inclusion
  rw [Category.assoc _ (CommGroupScheme.groupHom p.chart.hom), p.torus,
    Category.assoc ((𝔹).map Q.torus.w),
    ← Category.assoc (CommGroupScheme.groupHom Q.pair.c.hom), h, Category.assoc ((𝔹).map Q.pair.s),
    GroupScheme.innerIso_hom_comp, ← Functor.map_comp, Category.assoc Q.torus.a,
    z.direction.square, ← Category.assoc Q.torus.a, Q.torus.square]
  simp only [Functor.map_comp, Category.assoc, g]

private theorem actual_weights : Set.range z.direction.secondPin.rootDatum.root' =
    diagramFixedWeights ((𝔹).map (Q.torus.a ≫ z.direction.i) ≫ (𝔹).map z.point.incl)
      ((𝔹).map z.point.adjoint.hom) := by
  have hf : IsConnectedFixed (Aut.of z.point.adjoint) z.point.incl :=
    ⟨inferInstance, z.point.fixed, z.point.fix, identityComponentι z.point.fixed,
      z.point.represents, inferInstance, rfl⟩
  exact DiagramFixedWeights.root_range (S := (CommGroupScheme.baseChange
    (algebraBaseMap F Ω)).obj Q.torus.W) (hf.baseChange (algebraBaseMap F Ω))
    ((𝔹).map (Q.torus.a ≫ z.direction.i)) z.direction.secondPin.isRootDatum

/-- The actual root support at the torsion point, before applying any orbit calculation. -/
theorem fixed_weights :
    Set.range (z.direction.targetPinned z.direction.secondPin.base).datum.datum.root' =
      diagramFixedWeights (CommGroupScheme.groupHom (p.fixedMap Q) ≫ p.pin.inclusion)
        (p.translate Q.coordinate.ν) := by
  refine z.actual_weights.trans ?_
  exact DiagramFixedWeights.conjugate (S := (CommGroupScheme.baseChange
    (algebraBaseMap F Ω)).obj Q.torus.W) (conjugator Q) (z.torus_square p) (z.adjoint_square p)

/-- Ambient endoscopy and toral regularity now give the two centralizer tests. -/
def tests (h : p.Lift) (hs : DiagramTwistedSupportStatement)
    {s : p.datum.Y →+ Additive ℂˣ} (he : p.ReferenceEndoscopy s)
    {gamma : D.H.affinePoints 𝔸} (hr : p.ToralRegular gamma) :
    z.direction.RootTests p gamma :=
  (he.ambient z.direction).tests (h.signed z.direction hs hr (z.fixed_weights p))

end Base

namespace GeometricTarget
variable (W : GeometricTarget J C) (j : P.L.rows.regular)
  (hp : D.HasPinning) (row : W.Row j)
  (classes : DiagramMatchingClassesStatement.{a,b,d,e,0,0}) (hn : D.HasRootNorms)
local notation "γ₀" => W.point (P.L.q j.val)

include row classes hn in
/-- Compact matching from the original torus data. The hypotheses on the
root pairs and on regularity are independent of a centralizer position. -/
theorem compact_of_reference (hf : DiagramPinnedFormStatement) (ht : TorsionCoordinatesStatement)
    (hs : DiagramTwistedSupportStatement) (p : DiagramOriginalPinning T) (h : p.Lift)
    {s : p.datum.Y →+ Additive ℂˣ} (he : p.ReferenceEndoscopy s)
    (hr : p.ToralRegular γ₀) (hc : IsCompactElement γ₀) :
    (C.O.diagramLocus γ₀ = ∅ ∧ W.geometric.matchingLocus j = ∅ ∧ P.locus j = ∅ ∧
      IsEmpty (P.Rep j) ∧ P.L.rows.coeff j = 0 ∧ (P.sums j).transferred = 0) ∨
    ∃ (f : RegularDiagramFibre C.O γ₀) (I : DiagramJordan D γ₀),
      (C.O.diagramLocus γ₀).Nonempty ∧ (C.O.diagramLocus I.ε).Nonempty ∧
      (I.RamifiedClass f (W.rational _) ∨
        ∃ (Z : W.PositionedDiagram j I) (R : W.RootComparison j Z.base)
          (S : Z.Matching hp), S.charts = R.covered.roots.charts) := by
  apply W.compact_of_tests j hp row classes hn hf ht hc
  intro _ _ _ _ _ pos
  obtain ⟨Z⟩ := pos
  exact ⟨Z, p, ⟨Z.base.tests p h hs he hr⟩⟩

end GeometricTarget
end PinnedLevi
end Langlands.Endoscopy.Weighted.Unramified
