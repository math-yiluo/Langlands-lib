import Langlands.Stabilization.Geometric.UnipotentParabolicQuotients
import Langlands.Stabilization.Geometric.UnipotentLeviOrbitMap
import Langlands.Stabilization.Conventions.WeylComparisonProof
import Langlands.Endoscopy.SimultaneousTransfer.LeviJacobian
import Langlands.Endoscopy.SimultaneousTransfer.LeviDiscriminant
import Langlands.Global.Factors.HeckeEulerProduct
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Langlands.LocalField.PadicResidueNormalization

/-! # Ordinary parabolic integrals in finite Levi coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.AdelicFunctoriality
open Langlands.Endoscopy Langlands.Endoscopy.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj PointInstances WithZero NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.RegularOrbit

variable {F : Type} [Field F] [NumberField F] {w : FinitePlace F}

private theorem normalized_abs (w : FinitePlace F) (x : (FiniteCompletion F w)ˣ) :
    letI := FiniteCompletion.valuativeRel w
    letI := FiniteCompletion.isNonarchimedeanLocalField w
    ‖x.val‖ = LocalField.residueNormalizedAbsoluteValue (FiniteCompletion F w) x.val := by
  suffices ∀ h : @IsNonarchimedeanLocalField (FiniteCompletion F w) _
      (FiniteCompletion.valuativeRel w) _,
      ‖x.val‖ = @LocalField.residueNormalizedAbsoluteValue (FiniteCompletion F w) _
        (FiniteCompletion.valuativeRel w) _ h x.val from this _
  rw [← FiniteCompletion.topologicalData_valuativeRel_eq w]
  intro h
  have hv : (Valued.v : Valuation (FiniteCompletion F w) ℤᵐ⁰) x.val ≠ 0 :=
    (map_ne_zero _).mpr x.ne_zero
  refine Eq.trans ?_
    ((CompletionPadic.topologicalData w).residueNormalizedAbsoluteValue_eq_normalizedAbs x.val).symm
  rw [NumberField.FinitePlace.norm_def,
    (CompletionPadic.topologicalData w).normalizedAbs_of_ne_zero x.ne_zero,
    HeckeEulerProduct.residueCardinality_eq, PadicField.TopologicalData.ord,
    FiniteExtension.topologicalData_discreteValuation,neg_neg,WithZeroMulInt.toNNReal_neg_apply _ hv]
  norm_cast

private local instance valuation (w : FinitePlace F) : ValuativeRel (AtPlace F (.inr w)) :=
  FiniteCompletion.valuativeRel w
private local instance nonarch (w : FinitePlace F) : IsNonarchimedeanLocalField (AtPlace F (.inr w)) :=
  FiniteCompletion.isNonarchimedeanLocalField w
private local instance affineHom {k : Type} [Field k] [CharZero k] (U : Component k) :
    IsAffineHom U.G.X.hom := U.reductive.isAffineHom
private local instance affine {k : Type} [Field k] [CharZero k] (U : Component k) :
    IsAffine U.G.X.left := isAffine_of_isAffineHom U.G.X.hom
private local instance finiteType {k : Type} [Field k] [CharZero k] (U : Component k) :
    LocallyOfFiniteType U.G.X.hom := by
  let := U.reductive.smooth
  infer_instance

variable {C A : LocalTestData (.inr w)} {j : C.I} {l : A.I}

/-- The weight of the ordinary global test data uses the same absolute
value and moving determinant as the local identity twist. -/
theorem weight_eq_sqrtDiscriminant (p : C.Reg j)
    (ho : FiniteGeometricOuterOrder (Iso.refl (C.C j).G))
    (hs : TwistedSemisimple (Iso.refl (C.C j).G) p.val) :
    (C.weight j p : ℂ) = sqrtDiscriminant (Iso.refl (C.C j).G) p.val := by
  obtain ⟨he,hm⟩ := Conventions.weylComparison _ _ (C.C j).reductive
  have hd := (he p.val).symm.trans (hm _ ho _ hs).1
  let x := Units.mk0 _ (weylDiscriminant_ne_zero (C.C j).reductive p.val)
  let y : (FiniteCompletion F w)ˣ := x
  change (Real.sqrt ‖y.val‖ : ℂ) = _
  rw [normalized_abs w y]
  unfold sqrtDiscriminant sqrtMovingDet
  rw [← hd]
  rfl

namespace FiniteLeviChart

variable (L : LeviCoordinates (Iso.refl (A.C l).G) (Iso.refl (C.C j).G))
    (hz : L.z = 1)

attribute [local instance] Component.pointTopology
local instance pointMeasurable (U : Component (AtPlace F (.inr w))) : MeasurableSpace U.points :=
  borel _

variable (dk : Measure (A.K l)) [dk.IsHaarMeasure]

/-- Use the ordinary Levi inclusion, the radical and its Haar measure
from the coordinates, and the compact factor of the ambient test data. -/
def parabolic (hz : L.z = 1) (dk : Measure (A.K l)) [dk.IsHaarMeasure] :
    Parabolic C A j l where
  i := L.chart.i
  inj := L.chart.inj
  U := L.chart.U
  closed := L.chart.closed
  du := L.chart.du
  dk := dk
  action := L.chart.adU
  ad y u := by
    rw [L.chart.restrict,L.origin,hz,mul_one]
    apply mul_right_cancel (b := L.chart.i y)
    rw [mul_assoc,inv_mul_cancel,mul_one]
    have he := TwistedSpace.right_eq_left_ad (rationalTwist (Iso.refl (A.C l).G)) (L.chart.i y) u.val
    change L.chart.i y * rationalPoints.mapEquiv (Iso.refl (A.C l).G) u.val = _ * L.chart.i y at he
    simpa [rationalPoints.mapEquiv_apply,rationalPoints.map_apply] using he.symm
  root := L.chart.root
  pos := L.chart.positive
  modulus := L.chart.modulus

variable {p : C.Reg j} {r : A.Reg l}

theorem toral_of_regular (hr : L.chart.j p.val = r.val)
    (hm : Nonempty (RegularModel (Iso.refl (C.C j).G) p.val))
    (hg : Nonempty (RegularModel (Iso.refl (A.C l).G) r.val)) :
    L.Toral p.val := by
  rw [← hr] at hg
  exact ⟨⟨hm.some.toSemisimpleModel,hm.some.torus⟩,⟨hg.some.toSemisimpleModel,hg.some.torus⟩⟩

theorem jacobian (ht : L.Toral p.val) :
    (parabolic L hz dk).Jacobian p (L.jac p.val) := by
  obtain ⟨h,hc⟩ := (leviJacobian _ _ _ _ L).2 _ ht
  refine ⟨h,fun m => ?_⟩
  have he : (rationalTwist (Iso.refl (C.C j).G)).conj m p.val = m⁻¹ * p.val * m := by
    change m⁻¹ * p.val * rationalPoints.mapEquiv (Iso.refl (C.C j).G) m = _
    simp [rationalPoints.mapEquiv_apply,rationalPoints.map_apply]
  have hm := hc m
  rw [he] at hm
  exact hm

theorem weight (hr : L.chart.j p.val = r.val) (ht : L.Toral p.val) :
    A.weight l r = C.weight j p * ((L.chart.root p.val : ℝ) * (L.jac p.val : ℝ)) := by
  have hh := leviDiscriminant _ _ _ _ L p.val ht
  obtain ⟨⟨m,_⟩,⟨g,_⟩⟩ := ht
  rw [← (leviJacobian _ _ _ _ L).1,NNReal.coe_pow,Real.sqrt_sq (NNReal.coe_nonneg _)] at hh
  have hs : TwistedSemisimple (Iso.refl (A.C l).G) r.val := hr ▸ g.semisimple
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_mul,weight_eq_sqrtDiscriminant r L.finiteOrder hs,
    weight_eq_sqrtDiscriminant p L.leviOrder m.semisimple,← hr,hh,mul_assoc]

/-- With compatible measures there is no extra discriminant multiplier
in the ordinary normalized orbital integral of the constant term. -/
theorem normalized {c : C.OrbitalInputs} {a : A.OrbitalInputs}
    (H : (parabolic L hz dk).Common c a p r) (ht : L.Toral p.val)
    (f : A.Test) (g : C.Test) (hf : Continuous (f l).val)
    (hg : ∀ y, C.eval j y g = (parabolic L hz dk).constant f y) :
    c.orbital ⟨j,p⟩ g = a.orbital ⟨l,r⟩ f := by
  have hr : L.chart.j p.val = r.val := by rw [L.origin,hz,mul_one]; exact H.image
  have hw := weight L hr ht
  refine (H.normalized (jacobian L hz dk ht) f g hf hg 1 ?_).trans (one_mul _)
  rw [one_mul,hw,Complex.ofReal_mul,Complex.ofReal_mul]
  rfl

end FiniteLeviChart
end Langlands.Stabilization.Geometric.RegularOrbit
