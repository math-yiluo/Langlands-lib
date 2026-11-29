import Langlands.Global.AdelicNormOneEnvelopingPairing
import Langlands.Global.AdelicSplitCentreTangentDecomposition
import Langlands.Global.AdelicSplitCentreUnitaryCharacter

/-! # Full enveloping adjunction for positive-centre-invariant functions -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped Classical CategoryTheory.MonObj Manifold ContDiff TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme Langlands.Geometry.Manifold InfiniteAdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Algebra Langlands.Algebra.SignedCartanCasimir
  RestrictionSplitCentre

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G
local notation "nu" => normOneRationalQuotientHaarMeasure F G
local notation "S" => FinitePlotSmoothRationalFunctions F G

private local instance : AddCommGroup (FinitePlotSmoothRationalFunctions F G) :=
  Module.addCommMonoidToAddCommGroup ℂ

set_option maxHeartbeats 800000 in
/-- For two functions invariant under the positive split centre, full ambient enveloping
operators transpose by their formal adjoint on a fixed norm-one slice, provided all
products of paired operator translates are integrable. -/
def SplitCentreEnvelopingPairingStatement : Prop :=
  IsConnectedReductive G → ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth), IsClosedSubgroup rho →
    let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    let := smoothChartedSpace F G hsmooth
    let := smoothLieGroup F G hsmooth
    let M := InfiniteAdelicGroupPoints F G
    let I := 𝓘(ℝ, smoothModel F d)
    let : LieGroup I (minSmoothness ℝ 3) M := LieGroup.of_le (n := ∞) (by simp)
    let L := GroupLieAlgebra I M
    ∀ (a : Subgroup.center A) (f g : S),
    (∀ z ∈ canonicalSubgroup F G, ∀ x, evaluate F G f.val (x * z) = evaluate F G f.val x) →
    (∀ z ∈ canonicalSubgroup F G, ∀ x, evaluate F G g.val (x * z) = evaluate F G g.val x) →
    let p := normOnePairingSlice a.val
    let act := adelicEnvelopingAction F G hsmooth hcalc
    (∀ u v, Integrable (fun q => p (act u f) q * star (p (act v g) q)) nu) →
    ∀ u, (∫ q, p (act u f) q * star (p g q) ∂nu) =
      ∫ q, p f q * star (p (act (envelopingFormalAdjoint (L := L) u) g) q) ∂nu

set_option maxHeartbeats 1800000 in
theorem splitCentreEnvelopingPairing : SplitCentreEnvelopingPairingStatement (F := F) (G := G) := by
  intro hG N d rho hsmooth hcalc hρ _ _ _ M I _ L a f g hf hg p act hint
  let U := UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L)
  let B (u v : U) := ∫ q, p (act u f) q * star (p (act v g) q) ∂nu
  have hAct (X : L) (u : U) (k : S) :
      finitePlotSmoothDifferentialAction F G hsmooth X (act u k) = act (realGenerator X * u) k := by
    have h : act (realGenerator X) = finitePlotSmoothDifferentialAction F G hsmooth X :=
      finitePlotSmoothEnvelopingAction_real_generator F G hsmooth hcalc X
    rw [map_mul, Module.End.mul_apply, h]
  have hAdj (X : L) (u v : U) : B (realGenerator X * u) v = -B u (realGenerator X * v) := by
    obtain ⟨Y, c, hY, hc, hc0, hcAdd, hcA, hsplit⟩ :=
      splitCentreTangentDecomposition hG rho hsmooth hρ X
    let Z : smoothModel F d := mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ)
    let YL : L := Y
    let ZL : L := Z
    have hXZ : X = YL + ZL := hsplit
    have hcCent (t : ℝ) (x : M) : Commute (c t) x := by
      have hz : ofInfinite F G (c t) ∈ Subgroup.center A := canonicalSubgroup_le_center F G (hcA t)
      have h : Commute (ofInfinite F G (c t)) (ofInfinite F G x) :=
        (Subgroup.mem_center_iff.mp hz _).symm
      have hm := h.map (infinite F G).toMonoidHom
      change Commute (infinite F G (ofInfinite F G (c t))) (infinite F G (ofInfinite F G x)) at hm
      simpa only [infinite_ofInfinite] using hm
    have hZcentral : (realGenerator ZL : U) ∈ Subalgebra.center ℂ U :=
      centralCurveEnveloping F G hsmooth hG c hc hc0 hcCent
    have hkill (k : S) (hk : ∀ z ∈ canonicalSubgroup F G, ∀ x,
        evaluate F G k.val (x * z) = evaluate F G k.val x) : act (realGenerator ZL) k = 0 := by
      apply finitePlotSmoothSlice_injective F G
      funext b
      apply Subtype.ext
      funext x
      change (finitePlotSmoothSlice F G b (act (realGenerator ZL) k)).val x = 0
      have hA : act (realGenerator ZL) = finitePlotSmoothDifferentialAction F G hsmooth Z :=
        finitePlotSmoothEnvelopingAction_real_generator F G hsmooth hcalc ZL
      rw [hA, finitePlotSmoothSlice_differentialAction]
      let kSlice := finitePlotSmoothSlice F G b k
      have hs : ContMDiff I 𝓘(ℝ, ℂ) ∞ kSlice.val :=
        (isPlotSmooth_iff_contMDiff F G hsmooth _).mp kSlice.property
      have hD := hasDerivAt_mul_smoothOneParameter c hc hc0 hcAdd kSlice.val hs x 0
      have hConst : (fun t => kSlice.val (x * c t)) = fun _ => kSlice.val x := by
        funext t
        simp only [kSlice, finitePlotSmoothSlice_apply]
        have hpt : pair F G (x * c t) b = pair F G x b * ofInfinite F G (c t) := by
          rw [ofInfinite_eq_pair, pair_mul, mul_one]
        rw [hpt, hk _ (hcA t)]
      rw [hc0, mul_one, hConst] at hD
      exact hD.unique (hasDerivAt_const 0 (kSlice.val x))
    have hRemove (w : U) (k : S) (hk : ∀ z ∈ canonicalSubgroup F G, ∀ x,
        evaluate F G k.val (x * z) = evaluate F G k.val x) :
        act (realGenerator X * w) k = act (realGenerator YL * w) k := by
      have hcomm : Commute (realGenerator ZL) w := (Subalgebra.mem_center_iff.mp hZcentral w).symm
      have hz : act (realGenerator ZL * w) k = 0 := by
        rw [hcomm.eq, map_mul, Module.End.mul_apply, hkill k hk, map_zero]
      calc
        _ = act (realGenerator YL * w) k + act (realGenerator ZL * w) k := by
          rw [hXZ, map_add, add_mul, map_add, LinearMap.add_apply]
        _ = _ := by rw [hz, add_zero]
    have hu : finitePlotSmoothDifferentialAction F G hsmooth Y (act u f) =
        act (realGenerator X * u) f := (hAct YL u f).trans (hRemove u f hf).symm
    have hv : finitePlotSmoothDifferentialAction F G hsmooth Y (act v g) =
        act (realGenerator X * v) g := (hAct YL v g).trans (hRemove v g hg).symm
    have h := normOneDirectionalPairing hG rho hsmooth hρ Y hY a (act u f) (act v g) (hint u v)
      (by simpa only [← hu] using hint (realGenerator X * u) v)
      (by simpa only [← hv] using hint u (realGenerator X * v))
    change (∫ q, p (finitePlotSmoothDifferentialAction F G hsmooth Y (act u f)) q *
      star (p (act v g) q) ∂nu) = -(∫ q, p (act u f) q *
        star (p (finitePlotSmoothDifferentialAction F G hsmooth Y (act v g)) q) ∂nu) at h
    simpa only [hu, hv] using h
  intro u
  have h := normOneEnvelopingPairing_of_generators act a.val f g hint hAdj u
  simpa only [map_one, Module.End.one_apply] using h

end Langlands.Global.AdelicGroupPoints
