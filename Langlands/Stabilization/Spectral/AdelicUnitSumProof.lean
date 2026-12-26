import Langlands.Stabilization.Spectral.AdelicUnitSum
import Langlands.Stabilization.Spectral.AdelicUnitTestProof
import Langlands.Stabilization.Spectral.AdelicTestTypesProof
import Langlands.Stabilization.Spectral.AdelicMultiplierSeparationProof

/-! # Outside fixed vectors and summation on tests with unit factors -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Filter MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open Global Global.AdelicGroupPoints TraceFormula.TwistedDiscrete

universe v w

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram V : Finset (FinitePlace F)} {I : Type w}

local notation "A" => AdelicGroupPoints F G

private theorem outside_invariant {f : D.Test} (hf : IsUnitOff K.L V f.val)
    (x : A) (hx : x ∈ CanonicalSelectedTrace.outside (G := G) K.L V) (y : A) :
    f.val (x * y) = f.val y := by
  classical
  obtain ⟨g, he⟩ := hf
  have hm : (∀ p ∉ V, atPlace F G (.inr p) (x * y) ∈ K.L p) ↔
      (∀ p ∉ V, atPlace F G (.inr p) y ∈ K.L p) := by
    simp only [map_mul]
    exact forall_congr' fun p => forall_congr' fun hp => (K.L p).mul_mem_cancel_left (hx.2.2 p hp)
  have heq : (fun p : V => atPlace F G (.inr p.val) (x * y)) =
      (fun p : V => atPlace F G (.inr p.val) y) := by
    funext p
    rw [map_mul, hx.2.1 p.val p.property, one_mul]
  rw [he]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, hm, heq, map_mul (infinite F G), hx.1, one_mul]

/-- A nonzero image vector is fixed by the whole outside level. -/
theorem AdelicOmegaRep.unramified_of_integrated_ne_zero (π : AdelicOmegaRep.{0,v} D)
    {f : D.Test} (hf : IsUnitOff K.L V f.val) (hn : π.integrated f ≠ 0) :
    π.UnramifiedOff K V := by
  have hex : ∃ t : π.V, π.integrated f t ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext h)
  obtain ⟨t, ht⟩ := hex
  refine ⟨π.integrated f t, ht, ?_⟩
  intro x hx
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro l
  change (l.comp (π.rho x)) (π.integrated f t) = l (π.integrated f t)
  rw [integrated, (π.integrals f).choose_spec.2, (π.integrals f).choose_spec.2]
  refine Eq.trans ?_ (integral_mul_left_eq_self
    (fun y : A => f.val y * l (π.rho y t)) x)
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  exact congrArg₂ (· * ·) (outside_invariant hf x hx y).symm
    (congrArg (fun T : π.V →L[ℂ] π.V => l (T t)) (map_mul π.rho x y).symm)

variable [IsAffineHom G.X.hom] {S : AdelicSpectrum.{v,w} D K ram I}
  {N : AdelicSpectralNorms D} {a : I → ℂ}

/-- The spherical sum needs only the unramifiedness of constituents seen on `f`. -/
theorem AdelicSpectrum.sum_at_test (ha : S.IsSemiFinite N a) (hV : ram ⊆ V)
    (f : D.Test) (hu : ∀ i, (S.rep i).integrated f ≠ 0 → (S.rep i).UnramifiedOff K V)
    (ν : CanonicalInfinitesimalCharacter F G D.smooth) :
    (Function.support (fun c => S.trace (S.part a V ν c) f)).Finite ∧
      HasSum (fun c => S.trace (S.part a V ν c) f) (S.traceAt a ν f) := by
  classical
  let b := {i | (S.rep i).UnramifiedOff K V}.indicator (S.infinitesimalPart a ν)
  have hbi : ∀ i, b i ≠ 0 → (S.rep i).UnramifiedOff K V ∧ S.infinitesimalPart a ν i ≠ 0 :=
    fun _ h => Set.indicator_apply_ne_zero.mp h
  have hb := S.isSemiFinite_of_single_label ha (ν := ν) (b := b)
    fun i hi => S.infinitesimalPart_ne_zero.mp (hbi i hi).2
  have hbu : S.UnramifiedOff b V := fun i hi => (hbi i hi).1
  obtain ⟨T, ht⟩ := (adelicTestTypes D K).2.1 f
  have h := (S.hasSum_trace_parts hb hV hbu T f ht ν).2
  have hp : S.part b V ν = S.part a V ν := by
    funext c i
    by_cases h : (S.rep i).HasSphericalLabel K V c
    · by_cases he : S.infinitesimal i = ν <;> simp [part, b, infinitesimalPart, h, h.1, he]
    · simp [part, h]
  have he : S.traceAt b ν f = S.traceAt a ν f := by
    unfold traceAt
    apply tsum_congr
    intro i
    by_cases hi : (S.rep i).UnramifiedOff K V
    · by_cases he : S.infinitesimal i = ν <;> simp [b, infinitesimalPart, hi, he]
    have h0 : (S.rep i).integrated f = (0 : ℂ) • (S.rep i).integrated f := by
      rw [zero_smul]
      exact not_not.mp (mt (hu i) hi)
    have hz := ((S.rep i).character_of_integrated_smul h0).trans (zero_mul _)
    rw [hz, mul_zero, mul_zero]
  rwa [hp, he] at h

/-- Ordered summation at each level admitting the given test. -/
theorem adelicUnitSum : AdelicUnitSumStatement.{v,w} := by
  intro F _ _ G _ _ _ D K ram I S N a ha f
  refine ⟨(eventually_ge_atTop ram).and
    ((adelicUnitTest F G D K.L K.compact K.eventual (K.compact_outside ∅)).1 f), ?_⟩
  intro V hV hf
  have hu := fun i => (S.rep i).unramified_of_integrated_ne_zero hf
  have hs := AdelicSpectrum.sum_at_test ha hV f hu
  refine ⟨hu, hs, ?_⟩
  have e : (fun ν => ∑' c, S.trace (S.part a V ν c) f) = (fun ν => S.traceAt a ν f) :=
    funext fun ν => (hs ν).2.tsum_eq
  obtain ⟨T, ht⟩ := (adelicTestTypes D K).2.1 f
  simp_rw [show ∀ ν, ∑' c, S.trace (S.part a V ν c) f = S.traceAt a ν f from congrFun e]
  exact ⟨ha.absolute T f ht, (ha.absolute T f ht).of_norm.hasSum⟩

end Langlands.Stabilization.Spectral
