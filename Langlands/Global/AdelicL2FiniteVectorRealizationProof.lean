import Langlands.Global.AdelicL2FiniteVectorRealizationStatement
import Langlands.Global.AdelicIrreducibleSubrepresentationFiniteVectorAutomorphyProof
import Langlands.Global.AdelicCanonicalL2Smoothing
import Langlands.Global.AdelicL2FiniteVectorEnvelopingProof
import Langlands.Global.AdelicL2FiniteVectorSmoothnessProof
import Langlands.Global.CanonicalL2EnvelopingActionProof
import Langlands.Automorphic.GroupSchemeInvariantFormsComparison

/-! # Linearity and operator covariance of the automorphic realization -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace Langlands.Global

open Langlands.Archimedean Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
  Langlands.FiniteVectors AdelicGroupPoints InfiniteAdelicGroupPoints RestrictionSplitCentre

/-- The unique continuous representatives give an injective linear realization with
the compact, finite and enveloping actions on the original function carrier. -/
theorem adelicL2FiniteVectorRealization : AdelicL2FiniteVectorRealizationStatement := by
  classical
  intro F _ _ G _ _ _ hG K hK N d rho hrho hsmooth
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let M := InfiniteAdelicGroupPoints F G
  let I := 𝓘(ℝ, smoothModel F d)
  let : LieGroup I (minSmoothness ℝ 3) M := LieGroup.of_le (n := ∞) (by simp)
  dsimp only
  intro V hV
  let A := AdelicGroupPoints F G
  let B := FiniteAdelicGroupPoints F G
  let Q := CanonicalQuotient F G
  let dq := canonicalMeasure F G
  let E := Lp ℂ 2 dq
  let Γ := canonicalRationalSubgroup F G
  let R := canonicalL2BoundedRightAction hG
  let σ := R.comp (ofInfinite F G).toMonoidHom
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  let W := V ⊓ canonicalL2FiniteSubmodule hG K
  let S := FinitePlotSmoothRationalFunctions F G
  let value (f : S) : A → ℂ := evaluate F G f.val
  let hcalc := adelicDifferentialCommutator_of_smooth F G hsmooth
  let Auto (f : S) :=
    IsAutomorphicFunctionOn F G hsmooth hcalc (rationalSubgroup F G) Kinf rho (value f)
  let Rep (w : W) (f : S) :=
    IsLeftInvariantUnder F G Γ (value f) ∧ (w.val : Q → ℂ) =ᵐ[dq] fun q => value f q.out
  have hFinite (w : W) : IsCanonicalL2FiniteVector hG K w.val :=
    (mem_canonicalL2FiniteSubmodule hG K w.val).mp w.property.2
  have hExists (w : W) : ∃ f : S, Auto f ∧ Rep w f := by
    obtain ⟨φ, hφ, hcentre, hae⟩ := irreducibleSubrepresentationFiniteVectorAutomorphy
      F G hG K rho hsmooth hcalc hK hrho V hV w.val w.property.1 (hFinite w)
    let f := ofRationalSmoothFunction F G φ hφ.1 hφ.2.1
    exact ⟨f, hφ, LeftCosetSpace.invariant_sup (canonicalSubgroup F G) φ hcentre hφ.1, hae⟩
  let representative (w : W) : S := Classical.choose (hExists w)
  have hRep (w : W) : Auto (representative w) ∧ Rep w (representative w) :=
    Classical.choose_spec (hExists w)
  have hUnique (w : W) (f : S) (hf : Rep w f) : f = representative w :=
    finitePlotSmoothEvaluation_injective F G
      (eq_of_ae_eq_out hG f.val.property (representative w).val.property
        hf.1 (hRep w).2.1 (hf.2.symm.trans (hRep w).2.2))
  let j : W →ₗ[ℂ] S :=
    { toFun := representative
      map_add' := fun v w => (hUnique (v + w) (representative v + representative w) (by
        constructor
        · intro a ha g
          change value (representative v) (a * g) + value (representative w) (a * g) =
            value (representative v) g + value (representative w) g
          rw [(hRep v).2.1 a ha g, (hRep w).2.1 a ha g]
        · exact (Lp.coeFn_add v.val w.val).trans ((hRep v).2.2.add (hRep w).2.2))).symm
      map_smul' := fun c w => (hUnique (c • w) (c • representative w) (by
        constructor
        · intro a ha g
          change c • value (representative w) (a * g) = c • value (representative w) g
          rw [(hRep w).2.1 a ha g]
        · exact (Lp.coeFn_smul c w.val).trans ((hRep w).2.2.const_smul c))).symm }
  have hInjective : Function.Injective j := by
    intro v w he
    apply Subtype.ext
    apply Lp.ext
    have he' : representative v = representative w := he
    have hv := (hRep v).2.2
    rw [he'] at hv
    exact hv.trans (hRep w).2.2.symm
  have translate (g : A) (v w : W) (hw : w.val = R g v.val) :
      j w = finitePlotSmoothRightAction F G g (j v) := by
    apply Eq.symm
    apply hUnique w
    constructor
    · intro a ha x
      change value (j v) ((a * x) * g) = value (j v) (x * g)
      rw [mul_assoc]
      exact (hRep v).2.1 a ha _
    · have he := canonicalL2RightAction_ae_eq hG (hRep v).2.1 g (hRep v).2.2
      change ((R g v.val : E) : Q → ℂ) =ᵐ[dq] fun q => value (j v) (q.out * g) at he
      rw [← hw] at he
      exact he
  let ρ := canonicalL2RightAction F G centralSplitTorusCharacter hG
  let ρK : Representation ℂ Kinf E := (ρ.comp (ofInfinite F G).toMonoidHom).comp Kinf.subtype
  let ρB : Representation ℂ B E := ρ.comp (ofFinite F G).toMonoidHom
  have commutes (b : B) (a : M) (v : E) :
      R (ofFinite F G b) (σ a v) = σ a (R (ofFinite F G b) v) :=
    ProductSmoothVectors.finite_comm (ofInfinite F G).toMonoidHom
      (ofFinite F G).toMonoidHom R (factors_commute F G) b a v
  refine ⟨j, hInjective, hRep, ?_, ?_, ?_⟩
  · intro k w
    have hKfinite : IsFiniteVector ρK w.val := (hFinite w).1
    obtain ⟨L, hLo, hL⟩ := (hFinite w).2
    have hLevel (l : B) (hl : l ∈ L) : R (ofFinite F G l) (σ k.val w.val) = σ k.val w.val :=
      (commutes l k.val w.val).trans (congrArg (σ k.val) (hL l hl))
    let y : W := ⟨σ k.val w.val, hV.2.2.1 _ _ w.property.1,
      (mem_canonicalL2FiniteSubmodule hG K _).mpr ⟨hKfinite.action k, L, hLo, hLevel⟩⟩
    exact ⟨y, rfl, translate _ _ _ rfl⟩
  · intro b w
    let T : ρK.IntertwiningMap ρK :=
      { toLinearMap := ρB b
        isIntertwining' := fun k => by
          ext1 v
          exact commutes b k.val v }
    have hKfinite : IsFiniteVector ρK w.val := (hFinite w).1
    have hLevel : ρB b w.val ∈ Langlands.smoothVectors ρB :=
      (Langlands.smoothSubrepresentation ρB).apply_mem_toSubmodule b w.property.2.2
    let y : W := ⟨ρB b w.val, hV.2.2.1 _ _ w.property.1, hKfinite.map T, hLevel⟩
    exact ⟨y, rfl, translate _ _ _ rfl⟩
  · intro D w
    let w' : Langlands.Archimedean.smoothVectors I σ := ⟨w.val,
      adelicL2FiniteVectorSmoothness F G hG d hsmooth K hK V hV w.val w.property.1 (hFinite w)⟩
    let x : E := (SmoothVectorEnveloping.envelopingAction σ hcalc D w').val
    have hx : x ∈ V ∧ IsCanonicalL2FiniteVector hG K x :=
      adelicL2FiniteVectorEnveloping F G hG d hsmooth K V hV.1 hV.2.2.1
        w' w.property.1 (hFinite w) D
    let y : W := ⟨x, hx.1, (mem_canonicalL2FiniteSubmodule hG K x).mpr hx.2⟩
    refine ⟨w', rfl, y, rfl, (hUnique y _ ?_).symm⟩
    exact canonicalL2EnvelopingAction F G hG d hsmooth w' (j w) (hRep w).2.1 (hRep w).2.2 D

end Langlands.Global
