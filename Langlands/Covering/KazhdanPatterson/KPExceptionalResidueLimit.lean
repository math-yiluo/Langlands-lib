import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueStatement
import Langlands.Covering.GenuineBorelFlatFamilies
import Langlands.Analysis.Meromorphic.IdentityTheorem

/-!
# Uniqueness of the continued Eisenstein series and the residue limit

Two facts used to compute the residues of `IsKPExceptionalResidue`.

* The defining properties of the continued Eisenstein series in `KPExceptionalResidueProperties`
  determine it on the common domain of holomorphy: two families that are Eisenstein series of flat
  families where `λ + Re ν - ρ` lies in the open dominant chamber (adjacent gaps of `λ + Re ν`
  greater than `1`, `IsKPEisensteinDominant`), and meromorphic in `ν`, agree wherever both are
  holomorphic (identity theorem). This convergence region is open and nonempty.
* If `C` agrees near `0` with the reciprocal of the normalizing product of L-functions, and
  `C ν · Eis ν f g` agrees on the domain `U` near `0` with a function `H` continuous at `0`, then
  `H 0` is the limit of `IsKPExceptionalResidue`. When `U` is open and dense and every `Λ i j` is
  meromorphic on `ℂ`, the filter of that limit is nontrivial, so the limit is unique.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Covering.GenuineAutomorphic NumberField Filter Topology
open Langlands.Analysis.Meromorphic
open scoped NNReal Manifold

attribute [local instance] trivialCoefficientAction

universe u w

section Dominant

variable {r : ℕ}

/-- The parameters `ν` for which `λ + Re ν - ρ` lies in the open dominant chamber (adjacent gaps of
`λ + Re ν` greater than `1`) form an open set. -/
theorem isOpen_setOf_isKPEisensteinDominant (l : Fin r → ℝ) :
    IsOpen {ν : Fin r → ℂ | IsKPEisensteinDominant (fun i => l i + (ν i).re)} := by
  have hset : {ν : Fin r → ℂ | IsKPEisensteinDominant (fun i => l i + (ν i).re)} =
      ⋂ i : Fin r, ⋂ j : Fin r,
        {ν : Fin r → ℂ | j.val = i.val + 1 → 1 < l i + (ν i).re - (l j + (ν j).re)} := by
    ext ν
    simp [IsKPEisensteinDominant]
  rw [hset]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases h : j.val = i.val + 1
  · have hset' : {ν : Fin r → ℂ | j.val = i.val + 1 → 1 < l i + (ν i).re - (l j + (ν j).re)} =
        {ν : Fin r → ℂ | 1 < l i + (ν i).re - (l j + (ν j).re)} := by
      ext ν
      simp [h]
    rw [hset']
    exact isOpen_lt continuous_const (by fun_prop)
  · have hset' : {ν : Fin r → ℂ | j.val = i.val + 1 → 1 < l i + (ν i).re - (l j + (ν j).re)} =
        Set.univ := by
      ext ν
      simp [h]
    rw [hset']
    exact isOpen_univ

/-- Some parameter `ν` puts `λ + Re ν - ρ` in the open dominant chamber: for `ν i = -λ i - 2 i` the
adjacent gaps of `λ + Re ν` equal `2 > 1`. -/
theorem nonempty_setOf_isKPEisensteinDominant (l : Fin r → ℝ) :
    {ν : Fin r → ℂ | IsKPEisensteinDominant (fun i => l i + (ν i).re)}.Nonempty := by
  refine ⟨fun i => ((-(l i) - 2 * (i.val : ℝ) : ℝ) : ℂ), ?_⟩
  intro i j hij
  simp only [Complex.ofReal_re]
  have hij' : (j.val : ℝ) = i.val + 1 := by exact_mod_cast hij
  linarith

end Dominant

section Uniqueness

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}

/-- The defining properties of the continued Eisenstein series determine it on the common domain of
holomorphy: if `Eis₁ ν f` and `Eis₂ ν f` are the Eisenstein series of the flat family through `f`
wherever `λ + Re ν - ρ` is in the open dominant chamber, and `ν ↦ Eis₁ ν f g`, `ν ↦ Eis₂ ν f g`
are meromorphic with domains of holomorphy `U₁`, `U₂`, then they agree on `U₁ ∩ U₂`. -/
theorem kpContinuedEisenstein_eq (σ : RationalGL K r →* D.cocycle.Extension) {l : Fin r → ℝ}
    {f : D.cocycle.Extension → ℂ}
    {Eis₁ Eis₂ : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
    (h₁ : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
        Eis₁ ν f = kpEisensteinSeries D σ (F ν))
    (h₂ : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
        Eis₂ ν f = kpEisensteinSeries D σ (F ν))
    {g : D.cocycle.Extension} {U₁ U₂ : Set (Fin r → ℂ)}
    (hm₁ : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis₁ ν f g) U₁)
    (hm₂ : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis₂ ν f g) U₂) :
    ∀ ν ∈ U₁, ν ∈ U₂ → Eis₁ ν f g = Eis₂ ν f g :=
  hm₁.eq_of_eqOn_isOpen hm₂ (isOpen_setOf_isKPEisensteinDominant l)
    (nonempty_setOf_isKPEisensteinDominant l) fun ν hν _ _ => by
      have hF := isFlatBorelFamily_flatBorelFamily (kpNumberFieldAdelicProjection D) f
      show Eis₁ ν f g = Eis₂ ν f g
      rw [h₁ ν hν _ hF, h₂ ν hν _ hF]

end Uniqueness

section Limit

/-- The filter of the residue limit is nontrivial: if `U` is open and dense and every `Λ i j`
(`i < j`) is meromorphic on `ℂ`, then `0` is in the closure of the set of `ν ∈ U` at which every
`Λ i j` is analytic at `n(ν i - ν j)`. Near `0` the only bad points are those with `ν i = ν j`
for some `i < j`. -/
theorem neBot_nhdsWithin_kpExceptionalResidueDomain (n : ℕ) [NeZero n] {r : ℕ}
    {Λ : Fin r → Fin r → ℂ → ℂ} (hΛ : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ)
    {U : Set (Fin r → ℂ)} (hUd : Dense U) :
    (𝓝[{ν | ν ∈ U ∧ ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}]
      (0 : Fin r → ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_nhds]
  intro t ht
  -- Near `0`, every `Λ i j` is analytic at `n(ν i - ν j)` unless `ν i = ν j`.
  have hpair : ∀ i j : Fin r, ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ),
      i < j → ν i ≠ ν j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j)) := by
    intro i j
    by_cases hij : i < j
    · have h0 : ∀ᶠ s in 𝓝 (0 : ℂ), s ≠ 0 → AnalyticAt ℂ (Λ i j) s := by
        have h := (hΛ i j hij).eventually_analyticAt (Set.mem_univ (0 : ℂ))
        rw [eventually_nhdsWithin_iff] at h
        filter_upwards [h] with s hs hs0
        exact hs ⟨Set.mem_univ s, hs0⟩
      have hL : Tendsto (fun ν : Fin r → ℂ => (n : ℂ) * (ν i - ν j)) (𝓝 0) (𝓝 0) := by
        have hc : Continuous (fun ν : Fin r → ℂ => (n : ℂ) * (ν i - ν j)) := by fun_prop
        simpa using hc.tendsto (0 : Fin r → ℂ)
      filter_upwards [hL.eventually h0] with ν hν _ hne
      exact hν (mul_ne_zero (NeZero.ne (n : ℂ)) (sub_ne_zero.mpr hne))
    · exact Eventually.of_forall fun ν h => absurd h hij
  have hall : ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ),
      ∀ i j : Fin r, i < j → ν i ≠ ν j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j)) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hpair i j
  obtain ⟨O, hOsub, hOo, hO0⟩ := mem_nhds_iff.mp (inter_mem ht hall)
  -- The parameters with pairwise distinct coordinates form an open set.
  set Dist : Set (Fin r → ℂ) := ⋂ i : Fin r, ⋂ j : Fin r, {ν | i < j → ν i ≠ ν j} with hDist
  have hDo : IsOpen Dist := by
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases hij : i < j
    · have hset : {ν : Fin r → ℂ | i < j → ν i ≠ ν j} = {ν : Fin r → ℂ | ν i ≠ ν j} := by
        ext ν
        simp [hij]
      rw [hset]
      exact isOpen_ne_fun (continuous_apply i) (continuous_apply j)
    · have hset : {ν : Fin r → ℂ | i < j → ν i ≠ ν j} = Set.univ := by
        ext ν
        simp [hij]
      rw [hset]
      exact isOpen_univ
  -- `O ∩ Dist` contains `z • (0, 1, …, r - 1)` for small nonzero `z`.
  have hODne : (O ∩ Dist).Nonempty := by
    let v : Fin r → ℂ := fun i => (i.val : ℂ)
    have hcont : Tendsto (fun z : ℂ => z • v) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun z : ℂ => z • v) := by fun_prop
      simpa using (hc.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    obtain ⟨z, hzO, hz0⟩ :=
      ((hcont.eventually (hOo.mem_nhds hO0)).and self_mem_nhdsWithin).exists
    refine ⟨z • v, hzO, ?_⟩
    simp only [hDist, Set.mem_iInter]
    intro i j hij
    have hz : z ≠ 0 := hz0
    have hv : v i ≠ v j := by
      simp only [v, ne_eq, Nat.cast_inj]
      exact Fin.val_ne_of_ne (ne_of_lt hij)
    simpa [Pi.smul_apply, smul_eq_mul, hz] using hv
  obtain ⟨ν, ⟨hνO, hνD⟩, hνU⟩ := hUd.inter_open_nonempty _ (hOo.inter hDo) hODne
  have hν := hOsub hνO
  refine ⟨ν, hν.1, hνU, fun i j hij => hν.2 i j hij ?_⟩
  simp only [hDist, Set.mem_iInter] at hνD
  exact hνD i j hij

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {r : ℕ} {A : Type w}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {Λ : Fin r → Fin r → ℂ → ℂ}
  {Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
  {U : Set (Fin r → ℂ)} {C : (Fin r → ℂ) → ℂ}

/-- The residue limit from a continuous extension: if `C` agrees near `0` with the reciprocal of
the normalizing product wherever every factor is analytic, and `C ν · Eis ν f g` agrees on `U` near
`0` with a function `H` continuous at `0`, then the normalized series tends to `H 0` along the
filter of `IsKPExceptionalResidue`. -/
theorem tendsto_kpExceptionalResidue_of_eventually_eq
    (hC : ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ),
      (∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))) →
      C ν = (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
        Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹)
    {f : D.cocycle.Extension → ℂ} {g : D.cocycle.Extension} {H : (Fin r → ℂ) → ℂ}
    (hHc : ContinuousAt H 0) (hH : ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ), ν ∈ U → C ν * Eis ν f g = H ν) :
    Tendsto
      (fun ν : Fin r → ℂ =>
        (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
            Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹ * Eis ν f g)
      (𝓝[{ν | ν ∈ U ∧ ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}] 0)
      (𝓝 (H 0)) := by
  refine (tendsto_nhdsWithin_of_tendsto_nhds hHc.tendsto).congr' ?_
  filter_upwards [nhdsWithin_le_nhds hC, nhdsWithin_le_nhds hH, self_mem_nhdsWithin]
    with ν hCν hHν hν
  rw [← hCν hν.2, hHν hν.1]

variable {S : Set (D.cocycle.Extension → ℂ)}
  {θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}

/-- A residue from continuous extensions: if for every `f ∈ S` and every `g`, `C ν · Eis ν f g`
agrees on `U` near `0` with a function continuous at `0` whose value at `0` is `θ f g`, then `θ` is
a residue of `Eis` at `0` on `S`. -/
theorem isKPExceptionalResidue_of_eventually_eq
    (hC : ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ),
      (∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))) →
      C ν = (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
        Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹)
    (hH : ∀ f ∈ S, ∀ g : D.cocycle.Extension, ∃ H : (Fin r → ℂ) → ℂ, ContinuousAt H 0 ∧
      H 0 = θ f g ∧ ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ), ν ∈ U → C ν * Eis ν f g = H ν) :
    IsKPExceptionalResidue D S Λ Eis U θ := by
  intro f hf g
  obtain ⟨H, hHc, hH0, hHeq⟩ := hH f hf g
  rw [← hH0]
  exact tendsto_kpExceptionalResidue_of_eventually_eq hC hHc hHeq

/-- Existence of the residue from continuous extensions: if for every `f ∈ S` and every `g`,
`C ν · Eis ν f g` agrees on `U` near `0` with a function continuous at `0`, then `Eis` has a residue
at `0` on `S`. -/
theorem exists_isKPExceptionalResidue_of_eventually_eq
    (hC : ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ),
      (∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))) →
      C ν = (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
        Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹)
    (hH : ∀ f ∈ S, ∀ g : D.cocycle.Extension, ∃ H : (Fin r → ℂ) → ℂ, ContinuousAt H 0 ∧
      ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ), ν ∈ U → C ν * Eis ν f g = H ν) :
    ∃ θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
      IsKPExceptionalResidue D S Λ Eis U θ := by
  classical
  refine ⟨fun f g => if hf : f ∈ S then (hH f hf g).choose 0 else 0, ?_⟩
  refine isKPExceptionalResidue_of_eventually_eq hC fun f hf g => ?_
  obtain ⟨hc, he⟩ := (hH f hf g).choose_spec
  exact ⟨_, hc, by simp [hf], he⟩

/-- Every residue is the value at `0` of a continuous extension: if `θ` is a residue of `Eis` at `0`
on `S`, `U` is dense, every `Λ i j` is meromorphic on `ℂ`, and `C ν · Eis ν f g` agrees on `U` near
`0` with a function `H` continuous at `0`, then `θ f g = H 0`. -/
theorem IsKPExceptionalResidue.eq_of_eventually_eq [NeZero n]
    (hθ : IsKPExceptionalResidue D S Λ Eis U θ)
    (hΛ : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ) (hUd : Dense U)
    (hC : ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ),
      (∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))) →
      C ν = (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
        Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ S) {g : D.cocycle.Extension}
    {H : (Fin r → ℂ) → ℂ} (hHc : ContinuousAt H 0)
    (hH : ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ), ν ∈ U → C ν * Eis ν f g = H ν) :
    θ f g = H 0 :=
  haveI := neBot_nhdsWithin_kpExceptionalResidueDomain n hΛ hUd
  tendsto_nhds_unique (hθ f hf g) (tendsto_kpExceptionalResidue_of_eventually_eq hC hHc hH)

end Limit

end Langlands.KazhdanPatterson
