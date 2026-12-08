import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueCompactEquivariance
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatBorelExpansion
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLimit

/-!
# Linearity of the continued long intertwining integral and of its normalized limit

Kazhdan and Patterson (§II.1, pp. 113–114) normalize the long intertwining operator at an
exceptional quasicharacter `ω` as
`Ĩ_{w₀}(f, ω) = lim_{ω' → ω} (∏_{α>0} L((ω')_α^n))^{-1} I_{w₀}(f, ω')`. The operator is linear in
`f`. This module proves that linearity for the data of
`KPExceptionalLongResidueLocalFactorizationProperties`: a family `Iw ν f g` which, where
`l + Re ν - ρ` lies in the open dominant chamber, is the long intertwining integral of the flat
family through `f ∈ 𝓕₀(ω)` divided by the height character, and which is meromorphic in `ν` with
domain of holomorphy `V`; and a limit `Ĩ` of `Iw` at `0` normalized as the residues
(`IsKPExceptionalResidue`).

It proves

* `flatBorelFamily_add_smul`: the flat family through `a • f + b • f'` is
  `a • F_f + b • F_{f'}`;
* `borelIntertwiningIntegral_add_smul`: the intertwining integral is linear on functions whose
  integrands are integrable;
* `kpLongIntertwining_add_smul_of_dominant`: `Iw ν` is linear on `𝓕₀(ω)` when `l + Re ν - ρ` is
  in the open dominant chamber,
  where the intertwining integrals of flat families converge absolutely
  (`kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily`);
* `kpLongIntertwining_add_smul`: `Iw ν` is linear on `𝓕₀(ω)` for every `ν ∈ V`, by the identity
  theorem for meromorphic functions;
* `IsKPExceptionalResidue.add_smul_of_linear`: a limit normalized as the residues of a family
  linear on `S` is linear on `S`, when every `Λ i j` is meromorphic on `ℂ` and `V` is dense;
* `kpLongResidue_add_smul`: `Ĩ` is linear on `𝓕₀(ω)`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.GeneralLinear _root_.MeasureTheory NumberField
open Langlands.Covering.GenuineAutomorphic Langlands.Analysis.Meromorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

section General

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type w} [Group E]

/-- The flat family through a linear combination is the linear combination of the flat
families. -/
theorem flatBorelFamily_add_smul (p : E →* AdelicGL K r) (f f' : E → ℂ) (a b : ℂ)
    (ν : Fin r → ℂ) :
    flatBorelFamily p (a • f + b • f') ν =
      a • flatBorelFamily p f ν + b • flatBorelFamily p f' ν := by
  funext g
  simp only [flatBorelFamily, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The intertwining integral is linear on functions whose intertwining integrands are
integrable. -/
theorem borelIntertwiningIntegral_add_smul [TopologicalSpace E] {p : E →* AdelicGL K r}
    {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s)
    (μ : @Measure (Adeles K) (borel (Adeles K))) (w : Equiv.Perm (Fin r)) {F F' : E → ℂ}
    {g : E}
    (hF : letI : MeasurableSpace (Adeles K) := borel (Adeles K)
      Integrable (borelIntertwiningIntegrand U w F g) (Measure.pi fun _ => μ))
    (hF' : letI : MeasurableSpace (Adeles K) := borel (Adeles K)
      Integrable (borelIntertwiningIntegrand U w F' g) (Measure.pi fun _ => μ))
    (a b : ℂ) :
    borelIntertwiningIntegral U μ w (a • F + b • F') g =
      a * borelIntertwiningIntegral U μ w F g + b * borelIntertwiningIntegral U μ w F' g := by
  let _ : MeasurableSpace (Adeles K) := borel (Adeles K)
  have h : borelIntertwiningIntegrand U w (a • F + b • F') g = fun Y =>
      a * borelIntertwiningIntegrand U w F g Y + b * borelIntertwiningIntegrand U w F' g Y :=
    rfl
  unfold borelIntertwiningIntegral
  rw [h, integral_add (hF.const_mul a) (hF'.const_mul b), integral_const_mul,
    integral_const_mul]

end General

section KP

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ω : kpPowerCenterPreimage D c →* ℂˣ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "L" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ ω

/-- **Linearity in the dominant chamber.** Let `Iw ν f g` be the long intertwining integral of the
flat family through `f ∈ 𝓕₀(ω)` divided by the height character, where `l + Re ν - ρ` lies in the
open dominant chamber. At such a `ν` the integrals converge absolutely, so `Iw ν` is linear on
`𝓕₀(ω)`. -/
theorem kpLongIntertwining_add_smul_of_dominant [Finite A]
    {μ : @Measure (Adeles K) (borel (Adeles K))} (hμ : IsCovolumeOneAdeleHaar μ)
    {ε : A →* ℂˣ} (hω : IsKPEisensteinCharacter D c σ ε ω) {l : Fin r → ℝ}
    (hl : IsKPEisensteinExponent D c ω l) {Iw : (Fin r → ℂ) → (E → ℂ) → E → ℂ}
    (hchamber : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ S, ∀ (g : E) (t : Fin r → Ideles K), IsBorelIwasawaDiagonal (p g) t →
        letI := D.adelicTopology
        borelIntertwiningIntegral L μ Fin.revPerm (flatBorelFamily p f ν) g =
          borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν f g)
    {ν : Fin r → ℂ} (hν : IsKPEisensteinDominant (fun i => l i + (ν i).re))
    {f f' : E → ℂ} (hf : f ∈ S) (hf' : f' ∈ S) (a b : ℂ) (g : E) :
    Iw ν (a • f + b • f') g = a * Iw ν f g + b * Iw ν f' g := by
  let _ := D.adelicTopology
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
  have hH : borelHeightCharacter (fun i => ν (Fin.rev i)) t ≠ 0 := by
    rw [borelHeightCharacter_eq_exp_sum]
    exact Complex.exp_ne_zero _
  have hsum : a • f + b • f' ∈ S := Submodule.add_mem _ (Submodule.smul_mem _ a hf)
    (Submodule.smul_mem _ b hf')
  have hint : ∀ {f₀ : E → ℂ}, f₀ ∈ S →
      letI : MeasurableSpace (Adeles K) := borel (Adeles K)
      Integrable (borelIntertwiningIntegrand L Fin.revPerm (flatBorelFamily p f₀ ν) g)
        (Measure.pi fun _ => μ) := fun {f₀} hf₀ =>
    (kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily D c hOpen hπ hA σ hσ μ hμ hω hl hf₀
      (isFlatBorelFamily_flatBorelFamily _ f₀) hν g).1 Fin.revPerm
  have h1 := hchamber ν hν _ hsum g t ht
  rw [flatBorelFamily_add_smul, borelIntertwiningIntegral_add_smul L μ _ (hint hf) (hint hf'),
    hchamber ν hν f hf g t ht, hchamber ν hν f' hf' g t ht] at h1
  apply mul_left_cancel₀ hH
  rw [← h1]
  ring

/-- **Linearity on the domain of holomorphy.** If moreover `ν ↦ Iw ν f g` is meromorphic with
domain of holomorphy `V` for every `f ∈ 𝓕₀(ω)` and every `g`, then `Iw ν` is linear on `𝓕₀(ω)` for
every `ν ∈ V`: both sides of the identity are meromorphic with domain `V` and agree on the open
nonempty chamber where `l + Re ν - ρ` is dominant. -/
theorem kpLongIntertwining_add_smul [Finite A]
    {μ : @Measure (Adeles K) (borel (Adeles K))} (hμ : IsCovolumeOneAdeleHaar μ)
    {ε : A →* ℂˣ} (hω : IsKPEisensteinCharacter D c σ ε ω) {l : Fin r → ℝ}
    (hl : IsKPEisensteinExponent D c ω l) {Iw : (Fin r → ℂ) → (E → ℂ) → E → ℂ}
    {V : Set (Fin r → ℂ)}
    (hchamber : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ S, ∀ (g : E) (t : Fin r → Ideles K), IsBorelIwasawaDiagonal (p g) t →
        letI := D.adelicTopology
        borelIntertwiningIntegral L μ Fin.revPerm (flatBorelFamily p f ν) g =
          borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν f g)
    (hmero : ∀ f ∈ S, ∀ g : E, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Iw ν f g) V)
    {f f' : E → ℂ} (hf : f ∈ S) (hf' : f' ∈ S) (a b : ℂ) (g : E) {ν : Fin r → ℂ}
    (hν : ν ∈ V) :
    Iw ν (a • f + b • f') g = a * Iw ν f g + b * Iw ν f' g := by
  have hsum : a • f + b • f' ∈ S := Submodule.add_mem _ (Submodule.smul_mem _ a hf)
    (Submodule.smul_mem _ b hf')
  have h₂ : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => a * Iw ν f g + b * Iw ν f' g) V := by
    have h := ((hmero f hf g).mul_const a).add_sameDomain ((hmero f' hf' g).mul_const b)
    convert h using 1
    funext ν'
    simp only [Pi.add_apply]
    ring
  exact (hmero _ hsum g).eq_of_eqOn_isOpen h₂ (isOpen_setOf_isKPEisensteinDominant l)
    (nonempty_setOf_isKPEisensteinDominant l)
    (fun ν' hν' _ _ => kpLongIntertwining_add_smul_of_dominant D c hOpen hπ hA σ hσ ω hμ hω hl
      hchamber hν' hf hf' a b g) ν hν hν

omit [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
/-- **A normalized limit of a linear family is linear.** Let `Iw ν` be linear on `S` for every
`ν ∈ V`, let `V` be dense and let every `Λ i j` (`i < j`) be meromorphic on `ℂ`. Then a limit `Ĩ`
of `Iw` at `0` normalized as the residues is linear on `S`: the filter of the limit is nontrivial
(`neBot_nhdsWithin_kpExceptionalResidueDomain`), and limits along it are unique. -/
theorem IsKPExceptionalResidue.add_smul_of_linear {S' : Set (E → ℂ)}
    {Λ : Fin r → Fin r → ℂ → ℂ} (hΛ : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ)
    {Iw : (Fin r → ℂ) → (E → ℂ) → E → ℂ} {V : Set (Fin r → ℂ)} (hVd : Dense V)
    {Ĩ : (E → ℂ) → E → ℂ} (hres : IsKPExceptionalResidue D S' Λ Iw V Ĩ)
    {f f' : E → ℂ} (hf : f ∈ S') (hf' : f' ∈ S') (hsum : ∀ a b : ℂ, a • f + b • f' ∈ S')
    (hlin : ∀ (a b : ℂ) (g : E) (ν : Fin r → ℂ), ν ∈ V →
      Iw ν (a • f + b • f') g = a * Iw ν f g + b * Iw ν f' g)
    (a b : ℂ) :
    Ĩ (a • f + b • f') = a • Ĩ f + b • Ĩ f' := by
  have := neBot_nhdsWithin_kpExceptionalResidueDomain n hΛ hVd
  funext g
  let N : (Fin r → ℂ) → ℂ := fun ν =>
    (∏ q ∈ Finset.univ.filter (fun q : Fin r × Fin r => q.1 < q.2),
      Λ q.1 q.2 (n * (ν q.1 - ν q.2)))⁻¹
  have hlim := ((hres f hf g).const_mul a).add ((hres f' hf' g).const_mul b)
  have heq : (fun ν => a * (N ν * Iw ν f g) + b * (N ν * Iw ν f' g)) =ᶠ[𝓝[{ν | ν ∈ V ∧
      ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}] 0]
      (fun ν => N ν * Iw ν (a • f + b • f') g) := by
    filter_upwards [self_mem_nhdsWithin] with ν hν
    rw [hlin a b g ν hν.1]
    ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact tendsto_nhds_unique (hres _ (hsum a b) g) (hlim.congr' heq)

/-- **Linearity of the normalized long intertwining operator.** For the data of
`KPExceptionalLongResidueLocalFactorizationProperties` (a family `Iw` given, where `l + Re ν - ρ`
is in the open dominant chamber, by the long intertwining integrals of flat families and meromorphic with domain of holomorphy `V`,
completed L-functions `Λ i j`, and a limit `Ĩ` normalized as the residues), `Ĩ` is linear on
`𝓕₀(ω)`. -/
theorem kpLongResidue_add_smul [Finite A]
    {μ : @Measure (Adeles K) (borel (Adeles K))} (hμ : IsCovolumeOneAdeleHaar μ)
    {ε : A →* ℂˣ} (hω : IsKPEisensteinCharacter D c σ ε ω) {l : Fin r → ℝ}
    (hl : IsKPEisensteinExponent D c ω l) {Λ : Fin r → Fin r → ℂ → ℂ}
    (hΛ : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ)
    {Iw : (Fin r → ℂ) → (E → ℂ) → E → ℂ} {V : Set (Fin r → ℂ)}
    (hchamber : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ S, ∀ (g : E) (t : Fin r → Ideles K), IsBorelIwasawaDiagonal (p g) t →
        letI := D.adelicTopology
        borelIntertwiningIntegral L μ Fin.revPerm (flatBorelFamily p f ν) g =
          borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν f g)
    (hmero : ∀ f ∈ S, ∀ g : E, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Iw ν f g) V)
    {Ĩ : (E → ℂ) → E → ℂ} (hres : IsKPExceptionalResidue D S Λ Iw V Ĩ)
    {f f' : E → ℂ} (hf : f ∈ S) (hf' : f' ∈ S) (a b : ℂ) :
    Ĩ (a • f + b • f') = a • Ĩ f + b • Ĩ f' :=
  hres.add_smul_of_linear D hΛ (hmero 0 (Submodule.zero_mem _) 1).2.1 hf hf'
    (fun a b => Submodule.add_mem _ (Submodule.smul_mem _ a hf) (Submodule.smul_mem _ b hf'))
    (fun a b g _ hν => kpLongIntertwining_add_smul D c hOpen hπ hA σ hσ ω hμ hω hl hchamber
      hmero hf hf' a b g hν) a b

end KP

end Langlands.KazhdanPatterson
