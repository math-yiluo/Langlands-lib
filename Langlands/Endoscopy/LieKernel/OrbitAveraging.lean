import Langlands.Endoscopy.LieKernel.OrbitPhase
import Langlands.Endoscopy.LieKernel.OrbitalConvergence
import Langlands.Endoscopy.LieKernel.FourierProof
import Langlands.Representation.Hecke.TestFunction

/-! # A density on compact subsets of the regular locus by averaging -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.OrbitAveraging

open HarmonicAnalysis MeasureTheory Filter Set _root_.Topology

section Averaging

/-- Integrating in a compact parameter preserves local constancy. -/
theorem lc_integral {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y)
    {C : Set Y} (hC : IsCompact C) {f : X → Y → ℂ}
    (hf : IsLocallyConstant (Function.uncurry f)) :
    IsLocallyConstant (fun x => ∫ y in C, f x y ∂ν) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  have h : ∀ᶠ x' in 𝓝 x, ∀ y ∈ C, f x' y = f x y := by
    apply hC.eventually_forall_of_forall_eventually
    intro y _
    have h' := hf.comp_continuous (show Continuous (fun p : X × Y => (x, p.2)) from
      continuous_const.prodMk continuous_snd)
    filter_upwards [hf.eventually_eq (x, y), h'.eventually_eq (x, y)] with p hp hp'
    exact hp.trans hp'.symm
  exact h.mono fun x' hx' => setIntegral_congr_fun hC.measurableSet fun y hy => hx' y hy

variable {E Q K : Type*} [TopologicalSpace E] [T2Space E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace Q] [T2Space Q]
  [SecondCountableTopology Q] [MeasurableSpace Q] [BorelSpace Q]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

omit [T2Space E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- Averaging a compactly supported test over translations of the orbit preserves
its integral. The inverse action bounds all the translated supports at once. -/
theorem average_test (m : Measure K) [IsProbabilityMeasure m]
    (ν : Measure Q) [IsFiniteMeasureOnCompacts ν] [SFinite ν]
    (o : Q → E) (ho : IsClosedEmbedding o) (a : K → E → E)
    (ha : Continuous (Function.uncurry a)) (hai : ∀ k y, a k⁻¹ (a k y) = y)
    (b : SchwartzBruhat E) (hi : ∀ k, (∫ q, b.val (a k (o q)) ∂ν) = ∫ q, b.val (o q) ∂ν) :
    (∫ q, b.val (o q) ∂ν) = ∫ q, ∫ k, b.val (a k (o q)) ∂m ∂ν := by
  have hc : Continuous (fun p : K × Q => b.val (a p.1 (o p.2))) :=
    b.prop.1.continuous.comp (ha.comp (continuous_fst.prodMk (ho.continuous.comp continuous_snd)))
  have ht : Integrable (fun p : K × Q => b.val (a p.1 (o p.2))) (m.prod ν) := by
    apply hc.integrable_of_hasCompactSupport
    have hs := (isCompact_univ (X := K)).prod (Hecke.TestFunction.isCompact_support b)
    apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_univ (X := K)).prod (ho.isCompact_preimage (hs.image ha)))
    intro p hp
    exact ⟨mem_univ _, (p.1⁻¹, a p.1 (o p.2)), ⟨mem_univ _, hp⟩, hai _ _⟩
  rw [← integral_integral_swap (f := fun k q => b.val (a k (o q))) ht]
  simp only [hi, integral_const, probReal_univ, one_smul]

omit [T2Space K] [CompactSpace K] [SecondCountableTopology K] in
/-- A left translate multiplying the integrand by a fixed scalar different from one
annihilates the Haar integral. -/
theorem integral_zero_of_shift (m : Measure K) [m.IsMulLeftInvariant] (f : K → ℂ)
    (h : ∃ g : K, ∃ c : ℂ, c ≠ 1 ∧ ∀ k, f (g * k) = c * f k) :
    ∫ k, f k ∂m = 0 := by
  obtain ⟨g, c, hc, hg⟩ := h
  have he := integral_mul_left_eq_self (μ := m) f g
  simp only [hg, integral_const_mul] at he
  exact (mul_eq_zero.mp (show (c - 1) * (∫ k, f k ∂m) = 0 by
    rw [sub_mul, one_mul, he, sub_self])).resolve_left (sub_ne_zero.mpr hc)

/-- For a given compact set of test arguments, a uniform cancellation criterion
on the orbit produces a locally constant density for Fourier transforms of tests. -/
theorem density (m : Measure K) [IsProbabilityMeasure m] [m.IsMulLeftInvariant]
    (ν : Measure Q) [IsFiniteMeasureOnCompacts ν] [SFinite ν]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [SFinite μ]
    (o : Q → E) (ho : IsClosedEmbedding o) (a : K → E → E)
    (ha : Continuous (Function.uncurry a)) (hai : ∀ k y, a k⁻¹ (a k y) = y)
    (hi : ∀ (b : E → ℂ) k, (∫ q, b (a k (o q)) ∂ν) = ∫ q, b (o q) ∂ν)
    (χ : E → E → ℂ) (hχ : IsLocallyConstant (Function.uncurry χ))
    {L C : Set E} (hL : IsCompact L) (hC : IsCompact C)
    (hshift : ∀ z ∈ L, ∀ q, o q ∉ C → ∃ g : K, ∃ c : ℂ, c ≠ 1 ∧
      ∀ k : K, χ z (a (g * k) (o q)) = c * χ z (a k (o q))) :
    ∃ d : E → ℂ, IsLocallyConstant d ∧ ∀ f b : SchwartzBruhat E, Function.support f.val ⊆ L →
      (∀ y, b.val y = ∫ z, χ z y * f.val z ∂μ) →
      (∫ q, b.val (o q) ∂ν) = ∫ z, f.val z * d z ∂μ := by
  let A : E → Q → ℂ := fun z q => ∫ k, χ z (a k (o q)) ∂m
  have hA : IsLocallyConstant (Function.uncurry A) := by
    let H : (E × Q) → K → ℂ := fun p k => χ p.1 (a k (o p.2))
    have hH : IsLocallyConstant (Function.uncurry H) := by
      have hc : Continuous (fun p : (E × Q) × K => (p.1.1, a p.2 (o p.1.2))) :=
        (continuous_fst.comp continuous_fst).prodMk (ha.comp (continuous_snd.prodMk
          (ho.continuous.comp (continuous_snd.comp continuous_fst))))
      exact hχ.comp_continuous hc
    have h := lc_integral m isCompact_univ (f := H) hH
    simp only [setIntegral_univ] at h
    exact h
  have hzero : ∀ z ∈ L, ∀ q, o q ∉ C → A z q = 0 := fun z hz q hq =>
    integral_zero_of_shift m _ (hshift z hz q hq)
  have hQ := ho.isCompact_preimage hC
  refine ⟨fun z => ∫ q in o ⁻¹' C, A z q ∂ν, lc_integral ν hQ hA, fun f b hf hb => ?_⟩
  have hav : ∀ q, (∫ k, b.val (a k (o q)) ∂m) = ∫ z, f.val z * A z q ∂μ := by
    intro q
    have hc : Continuous (fun p : K × E => χ p.2 (a p.1 (o q)) * f.val p.2) :=
      (hχ.continuous.comp (continuous_snd.prodMk (ha.comp
        (continuous_fst.prodMk continuous_const)))).mul (f.prop.1.continuous.comp continuous_snd)
    have ht : Integrable (fun p : K × E => χ p.2 (a p.1 (o q)) * f.val p.2) (m.prod μ) := by
      apply hc.integrable_of_hasCompactSupport
      apply HasCompactSupport.of_support_subset_isCompact ((isCompact_univ (X := K)).prod hL)
      intro p hp
      exact ⟨mem_univ _, hf (right_ne_zero_of_mul hp)⟩
    simp_rw [hb]
    rw [integral_integral_swap (f := fun k z => χ z (a k (o q)) * f.val z) ht]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change (∫ k, χ z (a k (o q)) * f.val z ∂m) = f.val z * A z q
    rw [integral_mul_const, mul_comm]
  have hcont : Continuous (fun p : E × Q => f.val p.1 * A p.1 p.2) :=
    (f.prop.1.continuous.comp continuous_fst).mul hA.continuous
  have hint : Integrable (fun p : E × Q => f.val p.1 * A p.1 p.2) (μ.prod ν) := by
    apply hcont.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (hL.prod hQ)
    intro p hp
    have hz := hf (left_ne_zero_of_mul hp)
    exact ⟨hz, Classical.byContradiction fun hq => right_ne_zero_of_mul hp (hzero p.1 hz p.2 hq)⟩
  rw [average_test m ν o ho a ha hai b (hi b.val)]
  simp_rw [hav]
  rw [← integral_integral_swap (f := fun z q => f.val z * A z q) hint]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change (∫ q, f.val z * A z q ∂ν) = f.val z * ∫ q in o ⁻¹' C, A z q ∂ν
  rw [integral_const_mul]
  by_cases hz : f.val z = 0
  · rw [hz, zero_mul, zero_mul]
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := o ⁻¹' C) (f := A z)
      (fun q hq => hzero z (hf hz) q hq)]

end Averaging

section Rational

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {ψ : UnitaryAdditiveCharacter F}

omit [CharZero F] in
/-- The orbital measure is invariant under the adjoint action. On the left quotient
this action is right translation by the inverse. -/
theorem orbit_invariant (P : Kernel G ψ) {x : Space G} (hx : Regular G x)
    (b : Space G → ℂ) (g : rationalPoints G) :
    (∫ q, b (g • ActionOrbital.orbitFunction (rationalPoints G) x id q) ∂(P.measures x hx).ν) =
      ∫ q, b (ActionOrbital.orbitFunction (rationalPoints G) x id q) ∂(P.measures x hx).ν := by
  let o := ActionOrbital.orbitFunction (rationalPoints G) x id
  have he : ∀ q, g • o q = o (rightTranslate (torus G x) g⁻¹ q) := by
    intro q
    induction q using Quotient.inductionOn with
    | h k =>
      change g • k⁻¹ • x = (k * g⁻¹)⁻¹ • x
      rw [mul_inv_rev, inv_inv, mul_smul]
  exact (integral_congr_ae (Eventually.of_forall fun q => congrArg b (he q))).trans
    (((P.measures x hx).compat.right_invariant g⁻¹).integral_comp
      (rightTranslate (torus G x) g⁻¹).toMeasurableEquiv.measurableEmbedding (fun q => b (o q)))

omit [CharZero F] in
theorem J_eq (P : Kernel G ψ) {x : Space G} (hx : Regular G x) (b : SchwartzBruhat (Space G)) :
    P.J x b = (lieDiscriminantFactor F x : ℂ) *
      ∫ q, b.val (ActionOrbital.orbitFunction (rationalPoints G) x id q) ∂(P.measures x hx).ν := by
  have he : ActionOrbital.orbitFunction (rationalPoints G) x b.val =
      b.val ∘ ActionOrbital.orbitFunction (rationalPoints G) x id := by
    funext q
    induction q using Quotient.inductionOn with | h k => rfl
  simp only [Kernel.J, dite_eq_left hx, ActionOrbital.orbitalIntegral, he, Function.comp_apply]

set_option maxHeartbeats 1000000 in
/-- For tests supported in a fixed compact subset of the regular locus, the transformed
orbital integral has a locally constant density. -/
theorem compact_density (hG : IsConnectedReductive G) (P : Kernel G ψ) {x : Space G}
    (hx : Regular G x) {L : Set (Space G)} (hL : IsCompact L) (hreg : ∀ z ∈ L, Regular G z) :
    ∃ d : Space G → ℂ, IsLocallyConstant d ∧ ∀ f : SchwartzBruhat (Space G),
      Function.support f.val ⊆ L → P.J x (P.hat f) = ∫ z, f.val z * d z ∂P.dx := by
  obtain ⟨K, hK, C, hC, hshift⟩ := OrbitPhase.uniform_shift hG P x hL hreg
  have := rationalPoint_t2Space F G
  have := rationalPoint_locallyCompactSpace F G
  have : ContinuousSMul (rationalPoints G) (Space G) := adjoint_continuous G
  have := IsModuleTopology.isTopologicalAddGroup F (Space G)
  have := t2Space_of_finiteDimensional F (Space G)
  have := locallyCompactSpace_of_finiteDimensional F (Space G)
  have := secondCountableTopology_of_finiteDimensional F (Space G)
  have : P.dx.IsAddHaarMeasure := (FourierProof.testFourier G ψ P).1
  let o := ActionOrbital.orbitFunction (rationalPoints G) x id
  have ho : IsClosedEmbedding o := RationalLie.closedOrbitEmbedding (rationalPoints G) x
    (isClosed_orbit_of_regular hG hx)
  have := ho.isEmbedding.t2Space
  have := ho.isEmbedding.secondCountableTopology
  have := (P.measures x hx).compat.regular
  have := sFinite_measures_ν P.dg P.measures x hx
  have : SecondCountableTopology (rationalPoints G) := rationalPoint_secondCountableTopology F G
  have : SecondCountableTopology K := inferInstanceAs
    (SecondCountableTopology (K : Set (rationalPoints G)))
  have : IsTopologicalGroup K := inferInstanceAs (IsTopologicalGroup K.toSubgroup)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let m : Measure K := Measure.haarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩
  have : IsProbabilityMeasure m := ⟨Measure.haarMeasure_self
    (K₀ := ⟨⟨(univ : Set K), isCompact_univ⟩, by simp⟩)⟩
  let a : K → Space G → Space G := fun k y => k.val • y
  have ha : Continuous (Function.uncurry a) :=
    (continuous_subtype_val.comp continuous_fst).smul continuous_snd
  have hai : ∀ k y, a k⁻¹ (a k y) = y := fun k y => inv_smul_smul k.val y
  let χ : Space G → Space G → ℂ := fun z y => ψ.complex (P.pairing.form z y)
  have hs : ∀ z ∈ L, ∀ q, o q ∉ C → ∃ g : K, ∃ c : ℂ, c ≠ 1 ∧
      ∀ k : K, χ z (a (g * k) (o q)) = c * χ z (a k (o q)) := by
    intro z hz q hq
    have hm : o q ∈ MulAction.orbit (rationalPoints G) x := by
      induction q using Quotient.inductionOn with | h g => exact ⟨g⁻¹, rfl⟩
    obtain ⟨g, hg, c, hc, he⟩ := hshift z hz _ hm hq
    exact ⟨⟨g, hg⟩, c, hc, fun k => he k.val k.property⟩
  obtain ⟨d, hd, hrep⟩ := density m (P.measures x hx).ν P.dx o ho a ha hai
    (fun b k => orbit_invariant P hx b k.val) χ (OrbitPhase.phase_lc P) hL hC hs
  let δ := (lieDiscriminantFactor F x : ℂ)
  refine ⟨fun z => δ * d z, hd.comp (fun c => δ * c), fun f hf => ?_⟩
  rw [J_eq P hx, hrep f (P.hat f) hf ((FourierProof.testFourier G ψ P).2.1 f),
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => mul_left_comm δ (f.val z) (d z))

end Rational
end Langlands.Endoscopy.LieKernel.OrbitAveraging
