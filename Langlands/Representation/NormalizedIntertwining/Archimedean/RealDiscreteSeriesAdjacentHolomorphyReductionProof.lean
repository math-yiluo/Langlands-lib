import Langlands.Representation.Archimedean.WeakAnalyticDivisionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentCompactPresentationShiftProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactNumeratorTransportProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.IdentityPresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.LanglandsQuotientImageReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedComposition
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealCompactPresentationTransferProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteSeriesAdjacentHolomorphyReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteSeriesStripIrreducibilityProof

/-!
# Real adjacent exchange in the open unit strip

Division on a complex line is transferred to the full parameter space by the
dependence of the compact chart on the adjacent difference.
-/

noncomputable section

open Filter
open scoped Topology

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
open RealBlockMultiplierAnalytic

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem realNormalizedHolomorphicAt_of_dividedSlice
    {N : ℕ} {B : BlockShape N} {π : Blocks ℝ B} {a : ℝˣ}
    {σ : Equiv.Perm (Fin B.length)}
    {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hP : IsNormalizedPresentation realParameterSystem a σ π P)
    (s : Fin B.length → ℂ) (Δ : (Fin B.length → ℂ) →L[ℂ] ℂ)
    (hshift : ∀ t v, Δ t = Δ v → ∀ f : inducedKFinite π 0,
      P.den v • P.chartNumerator t (compactRestriction f) =
        P.den t • P.chartNumerator v (compactRestriction f))
    (u : ℂ → Fin B.length → ℂ) (hu : ∀ z, Δ (u z) = Δ s + z) (q : ℕ)
    (d : ℂ → ℂ) (T : ℂ → inducedKFinite π (u 0) →ₗ[ℂ]
      inducedKFinite (permutedBlocks σ π) (permutedParameter σ (u 0)))
    (hd : ∀ z, AnalyticAt ℂ d z) (hd0 : d 0 ≠ 0)
    (hT : ∀ z f, IsWeaklyAnalyticAt (fun v => T v f) z)
    (hden : ∀ z, P.den (u z) = z ^ q * d z)
    (hnum : ∀ z, P.transportedNumerator (u 0) (permutedParameter σ (u 0)) (u z) = z ^ q • T z) :
    IsNormalizedHolomorphicAt realParameterSystem a σ π s := by
  let w (t : Fin B.length → ℂ) := Δ t - Δ s
  have hw : Differentiable ℂ w := Δ.differentiable.sub_const _
  have hd' : Differentiable ℂ (fun t => d (w t)) :=
    Differentiable.comp (fun z => (hd z).differentiableAt) hw
  have hT' (f : inducedKFinite π (u 0))
      (ℓ : Module.Dual ℂ (inducedKFinite (permutedBlocks σ π) (permutedParameter σ (u 0)))) :
      Differentiable ℂ (fun t => ℓ (T (w t) f)) :=
    Differentiable.comp (g := fun z : ℂ => ℓ (T z f))
      (fun z => (hT z f ℓ).differentiableAt) hw
  have haway (t) (ht : w t ≠ 0) (f : inducedKFinite π (u 0)) :
      P.den t • compactRestriction (T (w t) f) =
        d (w t) • P.chartNumerator t (compactRestriction f) := by
    have hdiff : Δ t = Δ (u (w t)) := by
      rw [hu]
      change Δ t = Δ s + (Δ t - Δ s)
      ring
    have h := hshift t (u (w t)) hdiff (changeExponents B π (u 0) 0 f)
    simp only [compactRestriction_changeExponents] at h
    have hc : P.chartNumerator (u (w t)) (compactRestriction f) =
        w t ^ q • compactRestriction (T (w t) f) := by
      rw [← P.compactRestriction_transportedNumerator (u 0) (permutedParameter σ (u 0))
        (u (w t)) f, hnum, LinearMap.smul_apply, map_smul]
    rw [hden (w t), hc, mul_smul, smul_comm (P.den t) (w t ^ q)] at h
    exact ((smul_right_injective _ (pow_ne_zero q ht)) h).symm
  have hcmp (t) (f : inducedKFinite π (u 0)) :
      P.den t • compactRestriction (T (w t) f) =
        d (w t) • P.chartNumerator t (compactRestriction f) := by
    funext k m
    let v : ℂ → Fin B.length → ℂ := fun z => t + z • (u 1 - u 0)
    have hv : Differentiable ℂ v := by fun_prop
    have hv0 : v 0 = t := by simp [v, zero_smul ℂ]
    have hwv (z) : w (v z) = w t + z := by
      change Δ (t + z • (u 1 - u 0)) - Δ s = Δ t - Δ s + z
      rw [map_add, map_smul, map_sub, hu 1, hu 0, smul_eq_mul]
      ring
    have hne : ∀ᶠ z in 𝓝 (1 - w t), w (v z) ≠ 0 :=
      (hw.comp hv).continuous.continuousAt.eventually_ne (by simp [hwv])
    let ℓ : Module.Dual ℂ (inducedKFinite (permutedBlocks σ π) (permutedParameter σ (u 0))) :=
      LinearMap.proj m ∘ₗ LinearMap.proj k ∘ₗ compactRestriction
    let lhs (z : ℂ) := P.den (v z) * ℓ (T (w (v z)) f)
    let rhs (z : ℂ) := d (w (v z)) * P.chartNumerator (v z) (compactRestriction f) k m
    have hL : Differentiable ℂ lhs := (P.den_differentiable.comp hv).mul ((hT' f ℓ).comp hv)
    have hR : Differentiable ℂ rhs :=
      (hd'.comp hv).mul ((P.chartNumerator_differentiable (compactRestriction f) k m).comp hv)
    have heq : lhs =ᶠ[𝓝 (1 - w t)] rhs := hne.mono fun z hz =>
      congrFun (congrFun (haway (v z) hz f) k) m
    have h := AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ)
      (fun z _ => hL.analyticAt z) (fun z _ => hR.analyticAt z) heq
    change P.den t * ℓ (T (w t) f) = d (w t) * P.chartNumerator t (compactRestriction f) k m
    simpa only [lhs, rhs, hv0] using congrFun h 0
  obtain ⟨R, hRreg, hR⟩ :=
    realCompactPresentationTransfer N B π σ P (u 0) s (fun t => d (w t)) (fun t => T (w t))
      hd' (by simpa [w] using hd0) hT' hcmp
  exact ⟨R, isNormalizedPresentation_of_cleared_eq (realPairEpsilon_differentiable a) hP hR, hRreg⟩

private def returnEquiv {N : ℕ} {B : BlockShape N} (π : Blocks ℝ B)
    (x : Fin B.length → ℂ) {ρ : Equiv.Perm (Fin B.length)} (hρ : ρ = 1) :
    inducedKFinite (permutedBlocks ρ π) (permutedParameter ρ x) ≃ₗ[ℂ] inducedKFinite π x := by
  subst ρ
  exact LinearEquiv.refl ℂ _

private theorem exists_identityPresentation_transported {N : ℕ} {B : BlockShape N}
    {π : Blocks ℝ B} {a : ℝˣ} {ds : Fin B.length → List realParameterSystem.Param}
    (hds : IsBlockParameters realParameterSystem π ds) (x : Fin B.length → ℂ)
    {ρ : Equiv.Perm (Fin B.length)} (hρ : ρ = 1) :
    ∃ R : MeromorphicFamily π (permutedBlocks ρ π) id (permutedParameter ρ),
      IsNormalizedPresentation realParameterSystem a ρ π R ∧
      (∀ t, R.den t = 1) ∧
      ∀ t f, returnEquiv π x hρ (R.transportedNumerator x (permutedParameter ρ x) t f) = f := by
  subst ρ
  refine ⟨identityPresentation π, identityPresentation_isNormalized realParameterSystem a π hds,
    fun _ => rfl, fun t f => ?_⟩
  change changeExponents B π t x (changeExponents B π x t f) = f
  rw [changeExponents_changeExponents, changeExponents_self]

private theorem realInducedMap_injective_of_irreducible {N : ℕ} {B B' : BlockShape N}
    {π : Blocks ℝ B} {π' : Blocks ℝ B'} {s : Fin B.length → ℂ} {s' : Fin B'.length → ℂ}
    {A : InducedMap π s π' s'} (hirr : IsIrreducibleGKModule (inducedRep π s) (inducedLie π s))
    (hA : A ≠ 0) : Function.Injective A.1 := by
  have h := HarishChandraPair.mem_coefficientIntertwiners.mp A.2
  rcases hirr.2 A.1.ker (fun k f hf => by
      rw [LinearMap.mem_ker, h.1, LinearMap.mem_ker.mp hf, map_zero])
      (fun X f hf => by rw [LinearMap.mem_ker, h.2, LinearMap.mem_ker.mp hf, map_zero]) with h | h
  · exact LinearMap.ker_eq_bot.1 h
  · exact (hA (Subtype.ext (LinearMap.ker_eq_top.1 h))).elim

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
private theorem realSliceDivision_of_injective_reverse
    (hcoc : NormalizedCocycleFor ℝ realParameterSystem)
    {N : ℕ} {B : BlockShape N} {π : Blocks ℝ B} {a : ℝˣ}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    {σ τ : Equiv.Perm (Fin B.length)} (hτσ : τ * σ = 1)
    {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {Q : MeromorphicFamily (permutedBlocks σ π)
        (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
        (permutedParameter (B := permutedShape B σ) τ)}
    (hP : IsNormalizedPresentation realParameterSystem a σ π P)
    (hQ : IsNormalizedPresentation realParameterSystem a (B := permutedShape B σ)
      τ (permutedBlocks σ π) Q)
    (u : ℂ → Fin B.length → ℂ) (hu : Differentiable ℂ u)
    (hd : ∃ z, P.den (u z) ≠ 0)
    (hinj : Function.Injective (Q.num (permutedParameter σ (u 0))).1) :
    ∃ (q : ℕ) (d : ℂ → ℂ) (T : ℂ → inducedKFinite π (u 0) →ₗ[ℂ]
        inducedKFinite (permutedBlocks σ π) (permutedParameter σ (u 0))),
      (∀ z, AnalyticAt ℂ d z) ∧ d 0 ≠ 0 ∧
      (∀ z f, IsWeaklyAnalyticAt (fun v => T v f) z) ∧
      (∀ z, P.den (u z) = z ^ q * d z) ∧
      ∀ z, P.transportedNumerator (u 0) (permutedParameter σ (u 0)) (u z) = z ^ q • T z := by
  obtain ⟨ds, hds⟩ : ∃ ds, IsBlockParameters realParameterSystem π ds := by
    obtain ⟨ds, _, hds, _, _⟩ := hP
    exact ⟨ds, hds⟩
  let x := u 0
  let x' := permutedParameter σ x
  let ρ := τ * σ
  let B' := permutedShape B σ
  let B'' := permutedShape B ρ
  let π' := permutedBlocks σ π
  let π'' := permutedBlocks ρ π
  let x'' := permutedParameter ρ x
  let v (z : ℂ) := permutedParameter σ (u z)
  have hv : Differentiable ℂ v := by
    apply differentiable_pi.2
    intro i
    change Differentiable ℂ (fun z => u z (σ⁻¹ i))
    exact (differentiable_apply (σ⁻¹ i)).comp hu
  let E := returnEquiv π x hτσ
  let T (z : ℂ) := P.transportedNumerator x x' (u z)
  let U₀ (z : ℂ) := Q.transportedNumerator x' x'' (v z)
  let U (z : ℂ) := E.toLinearMap.comp (U₀ z)
  have hT f := compactNumeratorTransport P x x' f (fun i => (hπ (σ⁻¹ i)).2)
  have hU₀ f := compactNumeratorTransport Q x' x'' f (fun i => (hπ (ρ⁻¹ i)).2)
  have hUfinite (f : inducedKFinite π' x') :
      ∃ L : Submodule ℂ (inducedKFinite π x), FiniteDimensional ℂ L ∧
        ∀ᶠ z in 𝓝 (0 : ℂ), U z f ∈ L := by
    obtain ⟨L, hL, hmem⟩ := (hU₀ f).1
    let := hL
    exact ⟨L.map E.toLinearMap, Module.Finite.map L E.toLinearMap,
      Eventually.of_forall fun z => Submodule.mem_map_of_mem (hmem (v z))⟩
  have hU0 (f : inducedKFinite π' x') : U 0 f = E ((Q.num x').1 f) := by
    change E (changeExponents B'' π'' x'' x'' ((Q.num x').1
      (changeExponents B' π' x' x' f))) = E ((Q.num x').1 f)
    rw [changeExponents_self π', changeExponents_self π'']
  have hinjU : Function.Injective (U 0) := by
    intro f g h
    rw [hU0, hU0] at h
    exact hinj (E.injective h)
  obtain ⟨R, hR, hRden, hRid⟩ := exists_identityPresentation_transported (a := a) hds x hτσ
  have hcomp (z : ℂ) :
      (U z).comp (T z) = (P.den (u z) * Q.den (v z)) • LinearMap.id := by
    have hc := hcoc a N B π hπ σ τ P Q R hP hQ hR (u z)
    rw [hRden (u z), one_smul] at hc
    ext f : 1
    change E (changeExponents B'' π'' (permutedParameter ρ (u z)) x''
      ((Q.num (v z)).1 (changeExponents B' π' x' (v z)
        (changeExponents B' π' (v z) x' ((P.num (u z)).1 (changeExponents B π x (u z) f)))))) =
      (P.den (u z) * Q.den (v z)) • f
    have h := LinearMap.congr_fun hc (changeExponents B π x (u z) f)
    change (Q.num (v z)).1 ((P.num (u z)).1 (changeExponents B π x (u z) f)) =
      (P.den (u z) * Q.den (v z)) • (R.num (u z)).1 (changeExponents B π x (u z) f) at h
    rw [changeExponents_changeExponents π', changeExponents_self π', h, map_smul, map_smul]
    exact congrArg ((P.den (u z) * Q.den (v z)) • ·) (hRid (u z) f)
  exact WeakTaylorAffineIntertwiner.weakAnalyticDivision T U
    (fun z => P.den (u z)) (fun z => Q.den (v z))
    (fun z f => (hT f).2 u hu z)
    (fun f ℓ => (hU₀ f).2 v hv 0 (ℓ.comp E.toLinearMap))
    (fun f => by
      obtain ⟨L, hL, hmem⟩ := (hT f).1
      exact ⟨L, hL, Eventually.of_forall fun z => hmem (u z)⟩)
    hUfinite (fun z => (P.den_differentiable.comp hu).analyticAt z) hd
    ((Q.den_differentiable.comp hv).analyticAt 0) hinjU (Eventually.of_forall hcomp)

private def orderedCenter {n : ℕ} (i : Fin n) (c : ℂ) : Fin n → ℂ :=
  fun k => if k ≤ i then c else 0

private theorem orderedCenter_antitone {n : ℕ} (i : Fin n) {c : ℂ} (hc : 0 ≤ c.re) :
    Antitone (fun k => (orderedCenter i c k).re) := by
  intro p q hpq
  by_cases hq : q ≤ i
  · simp [orderedCenter, hq, hpq.trans hq]
  · by_cases hp : p ≤ i
    · simpa [orderedCenter, hq, hp] using hc
    · simp [orderedCenter, hq, hp]

private theorem orderedCenter_strip {n : ℕ} (i : Fin n) {c : ℂ} (hc : |c.re| < 1) :
    ∀ p q, |(orderedCenter i c p - orderedCenter i c q).re| < 1 := by
  intro p q
  by_cases hp : p ≤ i <;> by_cases hq : q ≤ i <;>
    simp [orderedCenter, hp, hq, hc]

private theorem inversionCone_of_antitone {n : ℕ} {σ : Equiv.Perm (Fin n)} {s : Fin n → ℂ}
    (hs : Antitone (fun k => (s k).re)) :
    ∀ ij ∈ permutationInversions n σ, 0 ≤ (s ij.1 - s ij.2).re := by
  intro ij hij
  rw [Complex.sub_re, sub_nonneg]
  exact hs ((mem_permutationInversions_iff n σ ij).mp hij).1.le

private theorem exists_den_nonzero_on_slice
    {N : ℕ} {B : BlockShape N} {π : Blocks ℝ B} {σ : Equiv.Perm (Fin B.length)}
    (P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (Δ : (Fin B.length → ℂ) →L[ℂ] ℂ) (b x : Fin B.length → ℂ) (hb : Δ b = 1) :
    ∃ u : ℂ → Fin B.length → ℂ, Differentiable ℂ u ∧ u 0 = x ∧
      (∀ z, Δ (u z) = Δ x + z) ∧ ∃ z, P.den (u z) ≠ 0 := by
  let V : Set (Fin B.length → ℂ) := {r | Δ r ≠ Δ x}
  have hV : IsOpen V := isOpen_ne.preimage Δ.continuous
  have hnonempty : V.Nonempty := by
    refine ⟨x + b, ?_⟩
    change Δ (x + b) ≠ Δ x
    rw [map_add, hb]
    simp
  obtain ⟨r, hrdiff, hr⟩ :=
    (dense_iff_inter_open.mp (dense_ne_zero_of_differentiable P.den_differentiable P.den_ne_zero))
      V hV hnonempty
  have hz : Δ r - Δ x ≠ 0 := sub_ne_zero.mpr hrdiff
  let e := (Δ r - Δ x)⁻¹ • (r - x)
  let u (z : ℂ) := x + z • e
  have he : Δ e = 1 := by
    simp [e, smul_eq_mul, hz]
  have hu : Differentiable ℂ u := by fun_prop
  refine ⟨u, hu, by simp [u, zero_smul ℂ], fun z => ?_, Δ r - Δ x, ?_⟩
  · simp [u, he, smul_eq_mul]
  · simpa [u, e, smul_smul, mul_inv_cancel₀ hz, one_smul ℂ] using hr

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem realDiscreteSeriesAdjacentHolomorphyReduction :
    RealDiscreteSeriesAdjacentHolomorphyReductionStatement := by
  intro hcoc htemp a N B π hπ i j hij s hneg hpos
  obtain ⟨l, hl⟩ := i
  obtain ⟨m, hm⟩ := j
  change m = l + 1 at hij
  subst m
  let i : Fin B.length := ⟨l, hl⟩
  let j : Fin B.length := ⟨l + 1, hm⟩
  have hij : i < j := by show l < l + 1; omega
  let σ := Equiv.swap i j
  let Δ : (Fin B.length → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin B.length => ℂ) i -
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin B.length => ℂ) j
  let c := Δ s
  change -1 < c.re at hneg
  change c.re < 1 at hpos
  let b (k : Fin B.length) : ℂ := if k = i then 1 else 0
  have hb : Δ b = 1 := by
    change b i - b j = 1
    simp [b, hij.ne']
  have hπtemp (k) : (π k).IsIrreducibleAdmissible ∧ IsTemperedBlock realParameterSystem (π k) := by
    obtain ⟨hk, t, ht⟩ := hπ k
    exact ⟨hk, isTemperedBlock_of_isDiscreteSeriesBlock
      (S := realParameterSystem) (fun _ hx => hx.1) ht⟩
  have hshift (P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ))
      (hP : IsNormalizedPresentation realParameterSystem a σ π P) :
      ∀ t v, Δ t = Δ v → ∀ f : inducedKFinite π 0,
        P.den v • P.chartNumerator t (compactRestriction f) =
          P.den t • P.chartNumerator v (compactRestriction f) :=
    adjacentCompactPresentationShift B l hm realParameterSystem a π P hP
  change IsNormalizedHolomorphicAt realParameterSystem a σ π s
  by_cases hc : 0 ≤ c.re
  · let x := orderedCenter i c
    have hx : Δ x = c := by
      change x i - x j = c
      simp [x, orderedCenter, not_le.mpr hij]
    obtain ⟨P, hP, hreg⟩ :=
      (htemp a N B π hπtemp σ x (inversionCone_of_antitone (orderedCenter_antitone i hc))).1
    let u (z : ℂ) := x + z • b
    have hu : Differentiable ℂ u := by fun_prop
    have hu0 : u 0 = x := by simp [u, zero_smul ℂ]
    have hdiff (z) : Δ (u z) = Δ s + z := by simp [u, hx, hb, c, smul_eq_mul]
    apply realNormalizedHolomorphicAt_of_dividedSlice hP s Δ (hshift P hP) u hdiff 0
      (fun z => P.den (u z))
      (fun z => P.transportedNumerator (u 0) (permutedParameter σ (u 0)) (u z))
    · exact fun z => (P.den_differentiable.comp hu).analyticAt z
    · simpa only [hu0, MeromorphicFamily.IsRegularAt] using hreg
    · intro z f
      exact (compactNumeratorTransport P (u 0) (permutedParameter σ (u 0)) f
        (fun k => (hπ (σ⁻¹ k)).1.2)).2 u hu z
    · simp
    · simp
  · let y := orderedCenter i (-c)
    let x := permutedParameter σ y
    have hσinv : σ⁻¹ = σ := Equiv.swap_inv _ _
    have hxapply (k) : x k = y (σ k) := congrArg (fun ρ : Equiv.Perm (Fin B.length) => y (ρ k)) hσinv
    have hσx : permutedParameter σ x = y := by
      funext k
      change x (σ⁻¹ k) = y k
      rw [hxapply]
      exact congrArg y (σ.apply_symm_apply k)
    have hx : Δ x = c := by
      change x i - x j = c
      simp [hxapply, σ, y, orderedCenter, not_le.mpr hij]
    have hy : 0 ≤ (-c).re := by rw [Complex.neg_re]; linarith
    have hy' : |(-c).re| < 1 := by rw [abs_of_nonneg hy, Complex.neg_re]; linarith
    obtain ⟨P, hP, _⟩ := (htemp a N B π hπtemp σ 0 (by simp)).1
    obtain ⟨u, hu, hu0, hdiff, hden⟩ := exists_den_nonzero_on_slice P Δ b x hb
    have huσ : permutedParameter σ (u 0) = y := (congrArg (permutedParameter σ) hu0).trans hσx
    have huord : Antitone (fun k => (permutedParameter σ (u 0) k).re) := by
      rw [huσ]
      exact orderedCenter_antitone i hy
    have hustrip : ∀ p q, |(permutedParameter σ (u 0) p - permutedParameter σ (u 0) q).re| < 1 := by
      rw [huσ]
      exact orderedCenter_strip i hy'
    obtain ⟨⟨Q, hQ, hQreg⟩, hQnonzero⟩ :=
      htemp a N (permutedShape B σ) (permutedBlocks σ π) (fun k => hπtemp (σ⁻¹ k)) σ⁻¹
        (permutedParameter σ (u 0)) (inversionCone_of_antitone huord)
    have hQnum : Q.num (permutedParameter σ (u 0)) ≠ 0 := by
      intro hz
      exact hQnonzero _ ⟨Q, hQ, hQreg, rfl⟩ (by simp [MeromorphicFamily.value, hz])
    have hQirr := realDiscreteSeriesStripIrreducibility N (permutedShape B σ) (permutedBlocks σ π)
      (fun k => hπ (σ⁻¹ k)) (permutedParameter σ (u 0)) huord hustrip
    obtain ⟨q, d, T, hd, hd0, hT, hdE, hTE⟩ :=
      realSliceDivision_of_injective_reverse hcoc (fun k => (hπ k).1) (inv_mul_cancel σ)
        hP hQ u hu hden (realInducedMap_injective_of_irreducible hQirr hQnum)
    exact realNormalizedHolomorphicAt_of_dividedSlice hP s Δ (hshift P hP) u
      (fun z => (hdiff z).trans (congrArg (· + z) hx)) q d T hd hd0 hT hdE hTE

end Langlands.NormalizedIntertwining.Archimedean
