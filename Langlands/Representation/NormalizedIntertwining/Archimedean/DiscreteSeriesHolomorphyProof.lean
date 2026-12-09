import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexAdjacentInverse
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesHolomorphyReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInversionHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointQuotientImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteAdjacentInverse
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteSeriesAdjacentHolomorphyReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedHolomorphyProof

/-!
# Mœglin–Waldspurger Proposition I.10 for archimedean discrete series

For irreducible admissible discrete series blocks over `ℝ` or `ℂ`, the normalized operator
`N(σ, δ, ·)` is holomorphic and has nonzero values at `s` when `Re(s_i - s_j) > -1` for all
`i < j`. The proof uses only the normalized cocycle on tuples of discrete series blocks.

* Real adjacent exchanges in the open unit strip: the slice argument of the module
  `RealDiscreteSeriesAdjacentHolomorphyReductionProof`, with the discrete series cocycle in
  place of the general one.
* Holomorphy: adjacent exchanges with real difference `> -1` combine along length-additive
  decompositions (`discreteSeriesInversionHalfPlane`).
* Nonvanishing: with `ρ` sorting the real parts of `s` decreasingly, `σ = (σρ⁻¹)ρ`, the value
  of `N(ρ, δ, ·)` at `s` is bijective by the cocycle with `ρ⁻¹`, and the value of
  `N(σρ⁻¹, ρδ, ·)` at `ρs` is nonzero by tempered nonvanishing.
-/

noncomputable section

open Filter
open scoped Topology

open private realNormalizedHolomorphicAt_of_dividedSlice returnEquiv
  exists_identityPresentation_transported realInducedMap_injective_of_irreducible orderedCenter
  orderedCenter_antitone orderedCenter_strip inversionCone_of_antitone exists_den_nonzero_on_slice
  from Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteSeriesAdjacentHolomorphyReductionProof

open private comp_eq_of_scaled bijective_of_comp_bijective
  from Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryIsomorphismReductionProof

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
open RealBlockMultiplierAnalytic

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Real adjacent exchanges in the open unit strip -/


set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
private theorem realSliceDivision_of_cocycleAt
    {N : ℕ} {B : BlockShape N} {π : Blocks ℝ B} {a : ℝˣ}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    {σ τ : Equiv.Perm (Fin B.length)} (hτσ : τ * σ = 1)
    (hcoc : NormalizedCocycleAt realParameterSystem a σ τ π)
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
    have hc := hcoc P Q R hP hQ hR (u z)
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

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Real discrete series exchanges in the open unit strip follow from the normalized cocycle
on real discrete series and real tempered holomorphy with nonvanishing. -/
theorem realDiscreteSeriesAdjacentHolomorphy_of_cocycle
    (hcoc : DiscreteSeriesNormalizedCocycleFor ℝ realParameterSystem)
    (htemp : TemperedHolomorphyFor ℝ realParameterSystem) :
    DiscreteSeriesAdjacentHolomorphyFor ℝ realParameterSystem := by
  intro a N B π hπ i j hij s hneg hpos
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
      realSliceDivision_of_cocycleAt (fun k => (hπ k).1) (inv_mul_cancel σ)
        (hcoc a N B π hπ σ σ⁻¹) hP hQ u hu hden (realInducedMap_injective_of_irreducible hQirr hQnum)
    exact realNormalizedHolomorphicAt_of_dividedSlice hP s Δ (hshift P hP) u
      (fun z => (hdiff z).trans (congrArg (· + z) hx)) q d T hd hd0 hT hdE hTE

/-! ### Bijective values from the cocycle at fixed blocks -/

section General

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

/-- If `σ' σ = 1` and the cocycle holds for `σ, σ'` and the blocks `π`, the composite of
values of `N(σ, π, ·)` at `s` and of `N(σ', σπ, ·)` at `σs` is bijective: it is the value of
the identity presentation. -/
private theorem bijective_comp_of_cocycleAt {a : Fˣ} {N : ℕ} {B : BlockShape N}
    {π : Blocks F B} {σ σ' : Equiv.Perm (Fin B.length)}
    (hcoc : NormalizedCocycleAt S a σ σ' π) (hone : σ' * σ = 1)
    {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {Q : MeromorphicFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) σ' (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) σ')}
    (hP : IsNormalizedPresentation S a σ π P)
    (hQ : IsNormalizedPresentation S a (B := permutedShape B σ) σ' (permutedBlocks σ π) Q)
    {s : Fin B.length → ℂ} (hPs : P.IsRegularAt s)
    (hQs : Q.IsRegularAt (permutedParameter σ s)) :
    Function.Bijective
      (⇑(Q.value (permutedParameter σ s)).1 ∘ ⇑(P.value s).1) := by
  have ⟨ds, _, hds, _⟩ := hP
  obtain ⟨R, hR, hRs⟩ := exists_identity_presentation S a hds (σ' * σ) hone
  have hc := hcoc P Q R hP hQ hR s
  have hRd : R.den s ≠ 0 := (hRs s).1
  have hPd : P.den s ≠ 0 := hPs
  have hQd : Q.den (permutedParameter σ s) ≠ 0 := hQs
  have heq : (Q.value (permutedParameter σ s)).1.comp (P.value s).1 = (R.value s).1 :=
    comp_eq_of_scaled hPd hQd hRd hc
  rw [← LinearMap.coe_comp, heq]
  exact (hRs s).2

/-- If the cocycle holds for `ρ, ρ⁻¹` at `π` and for `ρ⁻¹, ρ` at `ρπ`, `N(ρ⁻¹, ρπ, ·)` is
holomorphic at `ρs` and `N(ρ, ρ⁻¹ρπ, ·)` at `ρ⁻¹ρs`, every value of `N(ρ, π, ·)` at `s` is
bijective: both composites with the value of `N(ρ⁻¹, ρπ, ·)` are values of the identity. -/
private theorem normalizedValue_bijective_of_inverseAt {a : Fˣ} {N : ℕ} {B : BlockShape N}
    {π : Blocks F B} {ρ : Equiv.Perm (Fin B.length)} {s : Fin B.length → ℂ}
    (hcoc : NormalizedCocycleAt S a ρ ρ⁻¹ π)
    (hcoc' : NormalizedCocycleAt S a (B := permutedShape B ρ) ρ⁻¹ ρ⁻¹⁻¹ (permutedBlocks ρ π))
    {A : InducedMap π s (permutedBlocks ρ π) (permutedParameter ρ s)}
    (hA : IsNormalizedValue S a ρ π s A)
    (hQ : IsNormalizedHolomorphicAt S a (B := permutedShape B ρ) ρ⁻¹ (permutedBlocks ρ π)
      (permutedParameter ρ s))
    (hR : IsNormalizedHolomorphicAt S a (B := permutedShape (permutedShape B ρ) ρ⁻¹) ρ⁻¹⁻¹
      (permutedBlocks (B := permutedShape B ρ) ρ⁻¹ (permutedBlocks ρ π))
      (permutedParameter (B := permutedShape B ρ) ρ⁻¹ (permutedParameter ρ s))) :
    Function.Bijective A.1 := by
  obtain ⟨P, hP, hPs, rfl⟩ := hA
  obtain ⟨Q, hQ, hQs⟩ := hQ
  obtain ⟨R, hR, hRs⟩ := hR
  have hcomp := bijective_comp_of_cocycleAt hcoc (inv_mul_cancel ρ) hP hQ hPs hQs
  have hcomp' := bijective_comp_of_cocycleAt hcoc' (inv_mul_cancel ρ⁻¹) hQ hR hQs hRs
  exact bijective_of_comp_bijective hcomp hcomp'

/-! ### Holomorphy and nonvanishing -/

set_option maxHeartbeats 400000 in
/-- MW Proposition I.10 for discrete series from the cocycle on discrete series blocks,
tempered holomorphy and nonvanishing, and holomorphy at every real inversion difference
`> -1`. -/
theorem discreteSeriesHolomorphyFor_of_discreteSeriesCocycle
    (hcoc : DiscreteSeriesNormalizedCocycleFor F S) (htemp : TemperedHolomorphyFor F S)
    (hhol : DiscreteSeriesInversionHolomorphyFor F S {r | -1 < r})
    (hS : ∀ x, S.IsDiscrete x → S.exponentRe x = 0) : DiscreteSeriesHolomorphyFor F S := by
  intro a N B δ hδ σ s hs
  refine ⟨hhol a N B δ hδ σ s
    fun ij hij => hs _ _ ((mem_permutationInversions_iff _ _ _).mp hij).1, ?_⟩
  -- `ρ` sorts the real parts of `s` decreasingly: `t = ρs` has antitone real parts.
  let τ := Tuple.sort (fun i => -(s i).re)
  let ρ : Equiv.Perm (Fin B.length) := τ⁻¹
  let t := permutedParameter ρ s
  have ht : Antitone (fun i => (t i).re) := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -(s i).re) hij)
  have hδρ (l : Fin (permutedShape B ρ).length) :
      (permutedBlocks ρ δ l).IsIrreducibleAdmissible ∧
        ∃ t : ℝ, IsDiscreteSeriesBlock S (permutedBlocks ρ δ l) t :=
    hδ (ρ⁻¹ l)
  have hTρ := isTempered_of_isDiscreteSeries hS hδρ
  -- The value `C` of `N(ρ, δ, ·)` at `s` is bijective.
  obtain ⟨P, hP, hPs⟩ := hhol a N B δ hδ ρ s
    fun ij hij => hs _ _ ((mem_permutationInversions_iff _ _ _).mp hij).1
  have hC : IsNormalizedValue S a ρ δ s (P.value s) := ⟨P, hP, hPs, rfl⟩
  have hQ : IsNormalizedHolomorphicAt S a (B := permutedShape B ρ) ρ⁻¹
      (permutedBlocks ρ δ) t :=
    (htemp a N (permutedShape B ρ) (permutedBlocks ρ δ) hTρ ρ⁻¹ t fun ij hij => by
      rw [Complex.sub_re, sub_nonneg]
      exact ht ((mem_permutationInversions_iff _ _ _).mp hij).1.le).1
  have hR : IsNormalizedHolomorphicAt S a (B := permutedShape (permutedShape B ρ) ρ⁻¹) ρ⁻¹⁻¹
      (permutedBlocks (B := permutedShape B ρ) ρ⁻¹ (permutedBlocks ρ δ))
      (permutedParameter (B := permutedShape B ρ) ρ⁻¹ t) := by
    have hδρρ (l : Fin (permutedShape (permutedShape B ρ) ρ⁻¹).length) :
        (permutedBlocks (B := permutedShape B ρ) ρ⁻¹ (permutedBlocks ρ δ) l).IsIrreducibleAdmissible ∧
          ∃ u : ℝ, IsDiscreteSeriesBlock S
            (permutedBlocks (B := permutedShape B ρ) ρ⁻¹ (permutedBlocks ρ δ) l) u :=
      hδρ (ρ⁻¹⁻¹ l)
    refine hhol a N _ (permutedBlocks (B := permutedShape B ρ) ρ⁻¹ (permutedBlocks ρ δ))
      hδρρ ρ⁻¹⁻¹ _ fun ij hij => ?_
    have hlt := ((mem_permutationInversions_iff _ _ _).mp hij).1
    change -1 < (s (ρ⁻¹ (ρ⁻¹⁻¹ ij.1)) - s (ρ⁻¹ (ρ⁻¹⁻¹ ij.2))).re
    have hinv (i : Fin B.length) : ρ⁻¹ (ρ⁻¹⁻¹ i) = i :=
      (ρ⁻¹ : Equiv.Perm (Fin B.length)).apply_symm_apply i
    rw [hinv ij.1, hinv ij.2]
    exact hs _ _ hlt
  have hbij : Function.Bijective (P.value s).1 :=
    normalizedValue_bijective_of_inverseAt (hcoc a N B δ hδ ρ ρ⁻¹)
      (hcoc a N (permutedShape B ρ) (permutedBlocks ρ δ) hδρ ρ⁻¹ ρ⁻¹⁻¹) hC hQ hR
  -- The value `D` of `N(σρ⁻¹, ρδ, ·)` at `t` is nonzero, and `E = D ∘ C`.
  have htσ := htemp a N (permutedShape B ρ) (permutedBlocks ρ δ) hTρ (σ * ρ⁻¹) t
    fun ij hij => by
      rw [Complex.sub_re, sub_nonneg]
      exact ht ((mem_permutationInversions_iff _ _ _).mp hij).1.le
  obtain ⟨Q', hQ', hQ's⟩ := htσ.1
  have hD : IsNormalizedValue S a (B := permutedShape B ρ) (σ * ρ⁻¹) (permutedBlocks ρ δ) t
      (Q'.value t) := ⟨Q', hQ', hQ's, rfl⟩
  have hDne := htσ.2 _ hD
  have key : ∀ E, IsNormalizedValue S a ((σ * ρ⁻¹) * ρ) δ s E → E ≠ 0 := by
    intro E hE hE0
    have hcomp := normalizedValue_compAt (hcoc a N B δ hδ ρ (σ * ρ⁻¹)) s hC hD hE
    subst hE0
    apply hDne
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := hbij.2 y
    exact (LinearMap.congr_fun hcomp x).symm
  rw [inv_mul_cancel_right] at key
  exact key

end General

/-! ### The archimedean fields -/

/-- Real discrete series exchanges with real difference `> -1` are holomorphic. -/
theorem realDiscreteSeriesAdjacentInversionHolomorphy :
    DiscreteSeriesAdjacentInversionHolomorphyFor ℝ realParameterSystem {r | -1 < r} :=
  fun a _ _ _ hπ _ _ hij _ hs =>
    discreteSeries_adjacent_holomorphicAt temperedHolomorphy.1
      (realDiscreteSeriesAdjacentHolomorphy_of_cocycle realDiscreteSeriesNormalizedCocycle
        temperedHolomorphy.1)
      (fun _ hx => hx.1) a hπ hij.symm hs

/-- MW Proposition I.10 for irreducible admissible discrete series blocks, for `GL_N(ℝ)` and
for `GL_N(ℂ)`: the normalized operator is holomorphic and nonzero at `s` when
`Re(s_i - s_j) > -1` for all `i < j`. -/
theorem discreteSeriesHolomorphy : DiscreteSeriesHolomorphyStatement :=
  ⟨discreteSeriesHolomorphyFor_of_discreteSeriesCocycle realDiscreteSeriesNormalizedCocycle
      temperedHolomorphy.1 (discreteSeriesInversionHalfPlane.2
        realDiscreteSeriesAdjacentInversionHolomorphy) fun _ hx => hx.1,
    discreteSeriesHolomorphyFor_of_discreteSeriesCocycle
      ComplexAdjacent.discreteSeriesNormalizedCocycle_complex temperedHolomorphy.2
      discreteSeriesInversionHalfPlane.1 fun _ hx => hx⟩

end Langlands.NormalizedIntertwining.Archimedean
