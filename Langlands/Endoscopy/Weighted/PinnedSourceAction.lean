import Langlands.Endoscopy.Weighted.PinnedSourceJordan
import Langlands.Endoscopy.Weighted.PinnedTranslatedWeights
import Langlands.Endoscopy.Weighted.CentralizerConjugation
import Langlands.GroupScheme.Dynamic.AffineRepresentability

/-! # The geometric action at a surviving twisted source -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxHeartbeats 4800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe a b d e w u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

namespace PinnedLevi.GeometricTarget
open Langlands.Geometry.Building TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] affineSource affineTarget affineEndo affineFixed

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  {W : GeometricTarget J C} {j : P.L.rows.regular} {hp : D.HasPinning}
  {row : W.Row j}
open Nonstandard GeometricLie DiagramOriginalDirection
local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
open DiagramGeometricClassProof DiagramRemovalProof

variable {n : ℕ} {X : Type u} {S : SurvivingClasses P j (fun _ : Fin n => X)}
  {y : Fin n} {A₁ : ExponentialPosition J L S y} {x : X}
variable {Q : DiagramJordan D (W.point (P.L.q j.val))}
  {B : W.JordanPinning j Q A₁.shift.m}

namespace SourcePlacement
open DiagramPinnedOriginProof
attribute [local instance] DiagramOriginalDirection.affineEndo finiteEndo finiteAmbient

variable (U₁ : SourcePlacement hp row A₁ B x) (p : DiagramOriginalPinning T)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "g₀" => frameConjugator U₁.place.frame
local notation "ν₀" => affinePointsTarget D.T.toGrp D.t 𝔸 U₁.place.ν
local notation "x₀" => twistRationalMap F D.G A₁.P.x
local notation "M₀" => D.G.affinePointsTarget m 𝔸
local notation "c₀" => baseChangeCoeffEquiv F Ω G

/-- The torsion equation in the pinned chart. The composite conjugator
need not itself be fixed by the pinned action. -/
theorem torsion_eq : (g₀) * ((x₀) * C.O.x) = (ν₀) * D.G.affinePointsTarget D.θ.asIso.hom 𝔸 (g₀) := by
  have h := U₁.torsion
  rw [geometric_origin, ← (space T).mul_left, conj_left (space T) (right_origin C.O)] at h
  have he := ((space T).left_bijective C.O.δ).injective h
  change (x₀) * C.O.x = _ at he
  rw [he, ← mul_assoc, mul_inv_cancel_left]

private theorem correct {H : Type} [Group H] (g x t v d : H)
    (h : g * (x * t⁻¹) = v * (t * d * t⁻¹)) : g * x = v * t * d := by
  apply mul_right_cancel (b := t⁻¹)
  simpa only [mul_assoc] using h

theorem translated_eq : (M₀) (g₀) * (M₀) (x₀) =
    (M₀) (ν₀) * correction T * G.affinePointsTarget T.δ.hom 𝔸 ((M₀) (g₀)) := by
  have h := congrArg (M₀) U₁.torsion_eq
  rw [map_mul, map_mul, map_mul, C.compatible.correction, L.geometric_correction,
    ← target_comm J.action, pinned_action] at h
  exact correct _ _ _ _ _ h

/-- The ambient conjugation defined by the two maps of the matching frame. -/
def conjugator : (𝔹).obj G ≅ (𝔹).obj G :=
  ((𝔹).obj G).innerIso ((c₀).symm ((M₀) (g₀)))

/-- The translated pinned action, as an automorphism of the ambient group. -/
def action : Aut ((𝔹).obj G) := Aut.of <| (𝔹).mapIso T.pinning.θ.asIso ≪≫
  ((𝔹).obj G).innerIso (rationalPoints.map p.pin.inclusion
    (rationalPoints.map (CommGroupScheme.groupHom p.chart.hom)
      ((baseChangeCoeffEquiv F Ω D.T.toGrp).symm U₁.place.ν)))

theorem action_hom : (U₁.action p).asIso.hom = p.translate U₁.place.ν := rfl

private theorem transport {B : Type} [Group B] (d : B →* B) (g x t u y : B)
    (h : g * x = u * t * d g) :
    g * (x * d y * x⁻¹) * g⁻¹ = u * (t * d (g * y * g⁻¹) * t⁻¹) * u⁻¹ := by
  rw [map_mul, map_mul, map_inv]
  calc
    _ = (g * x) * d y * (g * x)⁻¹ := by group
    _ = _ := by rw [h]; group

private theorem coeff_adjoint (y : G.affinePoints 𝔸) :
    G.affinePointsTarget A₁.P.adjoint.hom 𝔸 y =
      (M₀) (x₀) * G.affinePointsTarget T.δ.hom 𝔸 y * ((M₀) (x₀))⁻¹ := by
  let x := rationalPoints.map m A₁.P.x
  have hc : G.constantPoint x (SplitExistence.extPoint Ω) = twistRationalMap F G x := by
    apply Over.OverMorphism.ext
    change baseMap F Ω ≫ x.left = baseMap F Ω ≫ (rationalCoeffEquiv F G x).left
    rw [rationalCoeffEquiv_left]
  rw [← DiagramCompactTorusProof.twistRationalMap_map]
  change y ≫ (T.δ.hom ≫ (G.innerIso x).hom).hom.hom = _
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]
  erw [hc]
  rfl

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


private theorem coeff_translate (ν : affinePoints D.T.toGrp 𝔸) (y : rationalPoints ((𝔹).obj G)) :
    (c₀) (rationalPoints.map (p.translate ν) y) =
      (M₀) (affinePointsTarget D.T.toGrp D.t 𝔸 ν) *
        G.affinePointsTarget T.pinning.θ.asIso.hom 𝔸 ((c₀) y) *
        ((M₀) (affinePointsTarget D.T.toGrp D.t 𝔸 ν))⁻¹ := by
  rw [DiagramOriginalPinning.translate, comp_map, coeff_inner, ← comp_map, p.torus,
    ← Functor.map_comp, baseChangeCoeffEquiv_map]
  erw [baseChangeCoeffEquiv_map F Ω (D.t ≫ m), MulEquiv.apply_symm_apply, target_comp]

private theorem coeff_conj (y : rationalPoints ((𝔹).obj G)) :
    (c₀) (rationalPoints.map U₁.conjugator.hom y) = (M₀) (g₀) * (c₀) y * ((M₀) (g₀))⁻¹ := by
  rw [conjugator, coeff_inner, MulEquiv.apply_symm_apply]

theorem adjoint_square : (𝔹).map A₁.P.adjoint.hom ≫ U₁.conjugator.hom =
    U₁.conjugator.hom ≫ p.translate U₁.place.ν := by
  apply DiagramCompactTorusProof.ext_points p.pin.isConnectedReductive p.pin.isConnectedReductive
  intro y
  apply (c₀).injective
  rw [comp_map, comp_map, coeff_conj, coeff_translate, coeff_conj, baseChangeCoeffEquiv_map,
    coeff_adjoint, pinned_action]
  exact transport _ _ _ _ _ _ U₁.translated_eq

private theorem fixed_transport {k : Type} [Field k]
    {H K : GroupScheme (Spec (CommRingCat.of k))} {α β : Aut H} {i : K ⟶ H}
    (h : IsConnectedFixed α i) (e : H ≅ H) (he : α.asIso.hom ≫ e.hom = e.hom ≫ β.asIso.hom) :
    IsConnectedFixed β (i ≫ e.hom) := by
  obtain ⟨hK, R, f, j₀, hf, hj, rfl⟩ := h
  refine ⟨hK, R, f ≫ e.hom, j₀, ?_, hj, (Category.assoc _ _ _).symm⟩
  have hc : endomorphismFixedSubgroup β.asIso.hom =
      (endomorphismFixedSubgroup α.asIso.hom).comap e.inv := by
    have hi : e.inv ≫ α.asIso.hom = β.asIso.hom ≫ e.inv := by
      apply (cancel_mono e.hom).mp
      rw [Category.assoc, he, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hi' := congrArg (fun a : H ⟶ H => a.hom.hom) hi
    have : IsIso e.inv.hom.hom := (inferInstance : IsIso ((Grp.forget _).mapIso e).inv)
    refine SubgroupFunctor.ext fun T₁ => Subgroup.ext fun u => ?_
    rw [SubgroupFunctor.mem_comap, mem_endomorphismFixedSubgroup, mem_endomorphismFixedSubgroup]
    simp only [Grp.comp_hom_hom] at hi'
    rw [Category.assoc, hi', ← Category.assoc, cancel_mono]
  rw [hc]
  exact hf.comp_iso e

/-- Transport the full connected fixed group of the actual source to the
reference torus lift. -/
theorem fixed : IsConnectedFixed (U₁.action p) ((𝔹).map A₁.P.incl ≫ U₁.conjugator.hom) :=
  fixed_transport (A₁.P.connectedFixed.baseChange (algebraBaseMap F Ω)) U₁.conjugator
    (U₁.adjoint_square p)

end SourcePlacement
end PinnedLevi.GeometricTarget
end Langlands.Endoscopy.Weighted.Unramified
