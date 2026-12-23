import Langlands.Endoscopy.EllipticSL2.RealImage
import Langlands.Endoscopy.EllipticSL2.SplitStability
import Langlands.Endoscopy.EllipticSL2.OrbitalInversion

/-! # Changing a real elliptic transfer at fixed regular stable orbital integrals -/

noncomputable section

open scoped MatrixGroups ContDiff
open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula

namespace Langlands.Endoscopy.EllipticSL2

open RealSheets

attribute [local instance high] torusTopology orbitMeasurable
attribute [local instance] torus_isTopologicalGroup torus_compact sl2_locallyCompact orbitBorel

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- Pull back smooth compactly supported tests by conjugation by `diag(-1,1)`. -/
def realReflection : Module.End ℂ groupTests where
  toFun f := ⟨f.val ∘ dilate (-1),
    f.property.1.comp_homeomorph (dilateEquiv (-1)).toHomeomorph, by
      obtain ⟨F, hF, he⟩ := f.property.2
      let r : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
        fun p => ((p.1.1, -p.1.2), (p.2.1, -p.2.2))
      have hr : ContDiff ℝ ∞ r := by unfold r; fun_prop
      refine ⟨F ∘ r, hF.comp hr, ?_⟩
      rw [← he]
      funext x
      change F (r (matrixCoords x)) = F (matrixCoords (dilate (-1) x))
      apply congrArg F
      ext <;> simp [r, matrixCoords, dilate_val] <;> ring⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem realReflection_involutive : Function.Involutive realReflection := by
  intro f
  apply Subtype.ext
  funext x
  change f.val (dilate (-1) (dilate (-1) x)) = f.val x
  rw [← dilate_mul, neg_mul_neg, one_mul]
  apply congrArg f.val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dilate_val]

private theorem cont (f : groupTests) : Continuous f.val :=
  test_continuous matrixCoords_proper.continuous f

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]

/-- Equality of the geometric stable sums on every elliptic torus and the individual
orbital integrals on every regular split class. -/
def SameRealRegularIntegrals (f f₀ : groupTests) : Prop :=
  (∀ (K : Type) [Field K] [Algebra ℝ K] [IsGalois ℝ K] [IsAlgClosed K]
    (d : ℝ) [Fact (¬ IsSquare d)] [MeasurableSpace (Torus d)]
    (z : Torus d) (hz : z.val.val.im ≠ 0) (u : ℝˣ) (hu : u ∉ normSubgroup d)
    (dt : Measure (Torus d)) (ν : OrbitMeasures z u), CompatibleOrbits μ dt ν →
      Geometric.stableIntegral K ν f.val (localStatement.2.1 d).1 hz hu =
        Geometric.stableIntegral K ν f₀.val (localStatement.2.1 d).1 hz hu) ∧
  ∀ (δ : SL(2, ℝ)) (r : ℝˣ), (r : ℝ) ≠ ↑r⁻¹ → δ.val.trace = (r : ℝ) + ↑r⁻¹ →
    ∀ (dc : Measure (orbitCentralizer δ)) [dc.IsHaarMeasure] [dc.IsMulRightInvariant]
      (ν : Measure (orbitQuotient δ)), IsCompatible (orbitCentralizer δ) μ dc ν →
        orbitalIntegral δ ν f.val = orbitalIntegral δ ν f₀.val

private theorem ellipticSum_add {d : ℝ} [Fact (¬ IsSquare d)] {z : Torus d}
    (hz : z.val.val.im ≠ 0) (u : ℝˣ) (f g : groupTests) :
    ellipticSum μ u z (f + g).val = ellipticSum μ u z f.val + ellipticSum μ u z g.val := by
  have he (i : Bool) : groupOrbit μ (f + g).val (orbitRep z u i) =
      groupOrbit μ f.val (orbitRep z u i) + groupOrbit μ g.val (orbitRep z u i) :=
    integral_add (integrable_groupOrbit μ hz u i (cont f) f.property.1)
      (integrable_groupOrbit μ hz u i (cont g) g.property.1)
  simp only [ellipticSum, he]
  abel

omit [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))] in
private theorem split_add {δ : SL(2, ℝ)} {r : ℝˣ} (hr : (r : ℝ) ≠ ↑r⁻¹)
    (h : δ.val.trace = (r : ℝ) + ↑r⁻¹) (ν : Measure (orbitQuotient δ))
    [IsFiniteMeasureOnCompacts ν] (f g : groupTests) :
    orbitalIntegral δ ν (f + g).val = orbitalIntegral δ ν f.val + orbitalIntegral δ ν g.val := by
  have he : twistedOrbitFunction (MonoidHom.id _) δ (f + g).val =
      fun q => twistedOrbitFunction (MonoidHom.id _) δ f.val q +
        twistedOrbitFunction (MonoidHom.id _) δ g.val q := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => rfl
  unfold orbitalIntegral twistedOrbitalIntegral
  rw [he]
  exact integral_add (integrable_splitOrbit hr h (cont f) f.property.1)
    (integrable_splitOrbit hr h (cont g) g.property.1)

theorem sameRealRegularIntegrals_of_reflection {f f₀ : groupTests} (k : groupTests)
    (he : f + realReflection k = f₀ + k) : SameRealRegularIntegrals μ f f₀ := by
  constructor
  · intro K _ _ _ _ d _ _ z hz u hu dt ν hν
    have heq : ellipticSum μ u z f.val = ellipticSum μ u z f₀.val := by
      have he' := congrArg (fun w : groupTests => ellipticSum μ u z w.val) he
      have hr : ellipticSum μ u z (realReflection k).val = ellipticSum μ u z k.val :=
        ellipticSum_dilate μ (localStatement.2.1 d).1 hu hz (-1) k.val
      rw [ellipticSum_add μ hz u, ellipticSum_add μ hz u, hr] at he'
      exact add_right_cancel he'
    rw [Geometric.stableIntegral_eq, Geometric.stableIntegral_eq,
      hν.orbitValue_eq hz (cont f) f.property.1, hν.orbitValue_eq hz (cont f) f.property.1,
      hν.orbitValue_eq hz (cont f₀) f₀.property.1, hν.orbitValue_eq hz (cont f₀) f₀.property.1,
      ← add_div, ← add_div]
    exact congrArg (fun a => a / (dt.real Set.univ : ℂ)) heq
  · intro δ r hr h dc _ _ ν hν
    have := hν.regular.toIsFiniteMeasureOnCompacts
    have heq := congrArg (fun w : groupTests => orbitalIntegral δ ν w.val) he
    have hr' : orbitalIntegral δ ν (realReflection k).val = orbitalIntegral δ ν k.val :=
      orbitalIntegral_dilate_split hr h hν (-1) k.val
    rw [split_add hr h ν, split_add hr h ν, hr'] at heq
    exact add_right_cancel heq

variable {d : ℝ} [Fact (¬ IsSquare d)] [MeasurableSpace (Torus d)]
  (a : ℝˣ) (dt : Measure (Torus d)) (t : ℝˣ)

theorem realTransfer_reflection (f : groupTests) :
    realTransfer a μ dt t (realReflection f) = -realTransfer a μ dt t f := by
  apply Subtype.ext
  refine eq_of_eqOn_regular (test_continuous (coords_continuous d) _)
    (test_continuous (coords_continuous d) _) fun z hz => ?_
  change (testTransfer μ dt (realLambda a) t (realReflection f)).val z =
    -(testTransfer μ dt (realLambda a) t f).val z
  rw [testTransfer_regular μ dt _ _ _ hz, testTransfer_regular μ dt _ _ _ hz]
  have he := regularTransfer_dilate μ dt (realLambda a) t (localStatement.2.1 d).1
    (neg_one_not_norm d) AbsoluteValue.abs (-1) f.val z
  rw [Units.val_neg, Units.val_one, weight_neg_one, neg_one_mul] at he
  exact he

variable [dt.IsHaarMeasure] (f₀ : groupTests) (g : torusTests d)

/-- Prescribe the transfer while leaving all regular stable integrals unchanged. -/
theorem exists_realTransfer_fixed_regular_iff :
    (∃ f, SameRealRegularIntegrals μ f f₀ ∧ realTransfer a μ dt t f = g) ↔
    ∀ z, g.val z⁻¹ = g.val z := by
  constructor
  · rintro ⟨f, -, rfl⟩
    exact realTransfer_inv a μ dt t f
  · intro hg
    obtain ⟨w, hw⟩ := (mem_range_realTransfer a μ dt t g).mpr hg
    let k : groupTests := (2 : ℂ)⁻¹ • (w - f₀)
    refine ⟨f₀ + k - realReflection k, sameRealRegularIntegrals_of_reflection μ k
      (sub_add_cancel _ _), ?_⟩
    rw [map_sub, map_add, realTransfer_reflection, sub_neg_eq_add, add_assoc, ← two_smul ℂ]
    unfold k
    rw [map_smul, map_sub, hw, smul_inv_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
    abel

end Langlands.Endoscopy.EllipticSL2
