import Langlands.Stabilization.Local.WeightedPadic.TemperedTraceInputs
import Langlands.Endoscopy.SimultaneousTransfer.CentralizerIndex
import Langlands.Endoscopy.SimultaneousTransfer.MatchingSum
import Langlands.Endoscopy.SimultaneousTransfer.LeviDiscriminant
import Langlands.Endoscopy.SimultaneousTransfer.LeviJacobian
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicOrbit
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicTest
import Langlands.Endoscopy.SimultaneousTransferQuotient
import Langlands.Stabilization.Local.HeightCutoffProof

/-! # Reduction of the twisted tempered trace criterion to local harmonic analysis -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}

/-- Passage between Waldspurger's full quotient and the neutral quotient. -/
theorem normalized_zero_iff (p : Regular M.α) (f : SchwartzBruhat (rationalPoints M.G)) :
    M.D.normalized M.d p f = 0 ↔ M.D.fullIntegral p f = 0 := by
  have hk : (M.D.index p : ℂ) ≠ 0 := by
    let Q := LeftQuotient ((neutralPoints (M.D.model p).i).subgroupOf
      ((rationalTwist M.α).centralizer p.val))
    have : Finite Q := (M.D.components p).finite
    have : Nonempty Q := ⟨leftQuotientMap _ 1⟩
    exact Nat.cast_ne_zero.mpr (Nat.card_pos (α := Q)).ne'
  rw [← M.D.inv_index_mul_normalized centralizerIndex M.d, mul_eq_zero]
  exact ⟨Or.inr, fun h => h.resolve_left (inv_ne_zero hk)⟩

/-- On a full orbit the ordinary restriction of a character times a test is the
weighted restriction times the character at the base point. -/
private theorem character_orbit (p : Regular M.α) (f : SchwartzBruhat (rationalPoints M.G))
    (Θ : rationalPoints M.G → ℂ)
    (hΘ : ∀ x, Θ ((rationalTwist M.α).conj x p.val) = (M.D.ω x : ℂ) * Θ p.val) :
    sqrtDiscriminant M.α p.val * orbital (rationalTwist M.α) p.val le_rfl (M.D.full p) 1
      (fun y => Θ y * f y) = Θ p.val * M.D.fullIntegral p f := by
  let B := rationalTwist M.α
  have h1 : B.centralizer p.val ≤ (1 : rationalPoints M.G →* ℂˣ).ker := fun _ _ => rfl
  have he : weightedOrbit B p.val le_rfl 1 (fun y => Θ y * f y) =
      fun q => Θ p.val * weightedOrbit B p.val le_rfl M.D.ω f q := by
    rw [weightedOrbit, dite_eq_left h1]
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      change (1 : ℂ) * (Θ (B.conj x p.val) * f (B.conj x p.val)) = _
      rw [one_mul, hΘ x]
      by_cases hz : Θ p.val = 0
      · rw [hz, mul_zero, zero_mul, zero_mul]
      have hk : B.centralizer p.val ≤ M.D.ω.ker := by
        intro z hZ
        have h := hΘ z
        rw [show (rationalTwist M.α).conj z p.val = p.val from hZ] at h
        apply Units.ext
        exact mul_right_cancel₀ hz (h.symm.trans (one_mul _).symm)
      rw [weightedOrbit, dite_eq_left hk]
      change _ = Θ p.val * ((M.D.ω x : ℂ) * f (B.conj x p.val))
      rw [mul_comm (M.D.ω x : ℂ) (Θ p.val), mul_assoc]
  unfold Source.fullIntegral orbital
  rw [he, integral_const_mul, mul_left_comm]

variable [CharZero F]

/-- Twisted character integrability and unweighted Weyl integration give descent. -/
theorem trace_zero (chars : Characters.{u}) (weyl : Weyl) (hM : AdmissibleCharacter M)
    (f : SchwartzBruhat (rationalPoints M.G))
    (hf : ∀ p : Regular M.α, M.D.normalized M.d p f = 0) (τ : TemperedOmega.{u} M) :
    τ.trace f = 0 := by
  obtain ⟨Θ, hΘ, htr⟩ := chars M hM τ
  rw [(htr f).2]
  apply weyl M _ (htr f).1
  intro p
  rw [character_orbit (M := M) p f Θ (hΘ p), (normalized_zero_iff (M := M) p f).mp (hf p),
    mul_zero]

/-- A compact open test inside the constancy neighbourhood suffices at each
elliptic regular point. -/
theorem elliptic_zero (pair : EllipticPairing.{u}) (hM : AdmissibleCharacter M)
    (f : SchwartzBruhat (rationalPoints M.G)) (hf : ∀ τ : TemperedOmega.{u} M, τ.trace f = 0)
    (p : Regular M.α) (hp : EllipticAt M.α p.val) : M.D.normalized M.d p f = 0 := by
  apply (normalized_zero_iff (M := M) p f).mpr
  obtain ⟨c, J, loc, spectral⟩ := pair M hM
  obtain ⟨hc, hj⟩ := loc p hp
  obtain ⟨U, hU, ho, hU₀⟩ := mem_nhds_iff.mp (hj f)
  obtain ⟨K, hK, hk⟩ := exists_compact_mem_nhds p.val
  obtain ⟨V, hv, hV₀, hs⟩ := exists_isClopen_mem_of_isOpen (ho.inter isOpen_interior)
    (Set.mem_inter hU₀ (mem_interior_iff_mem_nhds.mpr hk))
  have hV : IsCompact V := hK.of_isClosed_subset hv.isClosed
    (fun _ hy => interior_subset (hs hy).2)
  obtain ⟨I, m, dm, a, π, ht⟩ := spectral V hV hv.isOpen (fun _ hy => (hU (hs hy).1).1)
  have hvol : 0 < M.D.dg.real V := ENNReal.toReal_pos
    (hv.isOpen.measure_pos M.D.dg ⟨p.val, hV₀⟩).ne' hV.measure_lt_top.ne
  have hzero : M.D.dg.real V • ((c p : ℂ) * M.D.fullIntegral p f) = 0 := by
    calc
      _ = ∫ _ in V, (c p : ℂ) * M.D.fullIntegral p f ∂M.D.dg := (setIntegral_const _).symm
      _ = ∫ y in V, J f y ∂M.D.dg := setIntegral_congr_fun hv.isOpen.measurableSet
        (fun y hy => (hU (hs hy).1).2.symm)
      _ = ∫ i, a i * (π i).trace f ∂dm := (ht f).2
      _ = 0 := by simp only [hf, mul_zero, integral_zero]
  exact (mul_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left hvol.ne')).resolve_left
    (Complex.ofReal_ne_zero.mpr hc.ne')

/-- Apply elliptic detection in a Levi containing the point. The measures of
`SourceLevi` let the constant-term formula use the neutral quotients on both sides. -/
theorem orbital_zero (levi : EllipticLevi) (ind : Induction.{u}) (pair : EllipticPairing.{u})
    (hM : AdmissibleCharacter M) (f : SchwartzBruhat (rationalPoints M.G))
    (hf : ∀ τ : TemperedOmega.{u} M, τ.trace f = 0) (p : Regular M.α) :
    M.D.normalized M.d p f = 0 := by
  by_cases hp : EllipticAt M.α p.val
  · exact elliptic_zero pair hM f hf p hp
  by_cases hk : (rationalTwist M.α).centralizer p.val ≤ M.D.ω.ker
  · obtain ⟨N, L, q, he, hq, hN⟩ := levi M hM p hp hk
    obtain ⟨T, hT, _⟩ := parabolicTest _ _ L.L.chart M.D.ω M.D.continuous
    have hz (τ : TemperedOmega.{u} N) : τ.trace (T f) = 0 := by
      obtain ⟨σ, hσ⟩ := ind L hM hN τ
      exact (hσ f (T f) (hT f)).symm.trans (hf σ)
    rw [← he, ← L.measures.evaluation M.d N.d leviJacobian leviDiscriminant parabolicOrbit
      q f (T f) (hT f)]
    exact elliptic_zero pair hN (T f) hz q.val hq
  · apply (normalized_zero_iff (M := M) p f).mpr
    rw [Source.fullIntegral, orbital, weightedOrbit, dite_eq_right hk]
    simp

variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (e : Weighted.HeightImage M.α ≃+ Λ)

omit [CharZero F] in
/-- In the changed coordinates the imaginary twist is multiplication by a phase. -/
theorem traceAt_cut (τ : TemperedOmega.{u} M) (s : RealTorus Λ)
    (f : SchwartzBruhat (rationalPoints M.G)) :
    τ.traceAt e s f = τ.trace ((heightCoordinates (Weighted.twistedHeight M.α) e 0).compactCut
      (fun x => phase x s) f) := by
  let D := heightCoordinates (Weighted.twistedHeight M.α) e 0
  exact imaginaryTrace_eq_heightMultiply D.linear D.loc D.origin M.D.dg τ.π.representation
    τ.admissible τ.A.toLinearMap s f

omit [CharZero F] in
/-- At zero every height multiplier is one, including the one at the chart origin. -/
theorem traceAt_zero (τ : TemperedOmega.{u} M) (f : SchwartzBruhat (rationalPoints M.G)) :
    τ.traceAt e 0 f = τ.trace f := by
  rw [traceAt_cut]
  apply congrArg τ.trace
  apply Subtype.ext
  funext g
  let D := heightCoordinates (Weighted.twistedHeight M.α) e 0
  change phase (D.height g) (QuotientAddGroup.mk (0 : E →ₗ[ℝ] ℝ)) * f g = f g
  rw [phase_mk]
  simp

omit [CharZero F] in
/-- A compact test gives a finite sum of continuous characters of the height torus. -/
theorem traceAt_continuous (τ : TemperedOmega.{u} M) (f : SchwartzBruhat (rationalPoints M.G)) :
    Continuous fun s => τ.traceAt e s f := by
  let D := heightCoordinates (Weighted.twistedHeight M.α) e 0
  obtain ⟨S, _, hS⟩ := heightMultiply_expansion D.linear D.loc D.origin f 0
  have he (s : RealTorus Λ) : τ.traceAt e s f = ∑ x ∈ S, phase x s * τ.trace
      (heightMultiply D.linear D.loc D.origin (fun z => if z = x then 1 else 0) f) := by
    rw [traceAt_cut]
    change τ.trace (heightMultiply D.linear D.loc D.origin (fun x => phase x s) f) = _
    rw [hS, map_sum]
    simp only [map_smul, smul_eq_mul]
  simp_rw [he]
  exact continuous_finsetSum _ fun x _ => (phase_continuous x).mul continuous_const

/-- The kernel equality suffices for all the assertions on the compact quotient. -/
theorem of_kernel
    (kernel : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
      AdmissibleCharacter M → ∀ f : SchwartzBruhat (rationalPoints M.G),
      (∀ p : Regular M.α, M.D.normalized M.d p f = 0) ↔ ∀ τ : TemperedOmega.{u} M, τ.trace f = 0) :
    TemperedTraceStatement.{u,v} := by
  intro F _ _ _ _ _ M hM
  refine ⟨kernel M hM, ?_⟩
  intro E _ _ Λ e _
  let O := latticeOrbits M e
  let D := heightCoordinates (Weighted.twistedHeight M.α) e 0
  have hker (τ : TemperedOmega.{u} M) (s : RealTorus Λ) :
      O.compact.kernel ≤ LinearMap.ker (τ.traceAt e s) := by
    intro f hf
    rw [Tests.kernel, Submodule.mem_iInf] at hf
    change τ.traceAt e s f = 0
    rw [traceAt_cut]
    apply (kernel M hM _).mp _ τ
    intro p
    have hz : O.value p f = 0 := hf p
    change O.value p (D.compactCut (fun x => phase x s) f) = 0
    rw [O.atHeight, hz, mul_zero]
  let T := fun (τ : TemperedOmega.{u} M) (s : RealTorus Λ) =>
    O.compact.kernel.liftQ (τ.traceAt e s) (hker τ s)
  refine ⟨T, ⟨fun _ _ _ => rfl, ?_, ?_⟩, ?_⟩
  · intro τ q
    obtain ⟨f, rfl⟩ := O.compact.kernel.mkQ_surjective q
    exact traceAt_continuous e τ f
  · intro q hq
    obtain ⟨f, rfl⟩ := O.compact.kernel.mkQ_surjective q
    have hf : ∀ τ : TemperedOmega.{u} M, τ.trace f = 0 := fun τ =>
      (traceAt_zero e τ f).symm.trans (hq τ)
    change O.compact.classOf f = 0
    rw [← LinearMap.mem_ker, Tests.ker_classOf, Tests.kernel, Submodule.mem_iInf]
    exact (kernel M hM f).mpr hf
  · intro T' hT'
    funext τ s
    apply LinearMap.ext
    intro q
    obtain ⟨f, rfl⟩ := O.compact.kernel.mkQ_surjective q
    exact hT'.1 τ s f

/-- Assemble both kernel directions and the imaginary family. -/
theorem reduction : Reduction.{u,v} := by
  intro chars weyl levi ind pair
  apply of_kernel
  intro F _ _ _ _ _ M hM f
  exact ⟨fun h => trace_zero chars weyl hM f h, fun h => orbital_zero levi ind pair hM f h⟩

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
