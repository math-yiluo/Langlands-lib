import Langlands.Global.AdelicLeviPairingSquareIntegrableKernel
import Langlands.Global.AdelicStandardLeviSplitCentreAction
import Langlands.Global.AdelicNormalizedWeakLeviSliceTop

/-! # The Levi pairing kernel of two functions and its integrability from chart bounds

Let `R ⊆ Q` be standard parabolic subgroups. For two functions `f₁`, `f₂` on `G(𝔸)` the kernel
`f₁(z g) · conj(f₂(z g)) · e^{⟨ω, H_R(z) − H_Q(z)⟩} · τ_R^Q(H_0(z) − T)`
(`ArthurTruncation.leviPairingKernelOf`) generalizes the kernel `leviPairingKernel` of the
`R`-term of the twisted Levi integral, in which `f₁ = Λ^{T,R}φ` and `f₂ = Λ^{T,R}ψ`. This module
proves that the kernel is integrable over `K × (R ∩ M_Q)(F) \ M_Q(𝔸)`, against a weight with
compact support in the direction of `A_Q`, for `ω` near `0`
(`ArthurTruncation.exists_integrable_leviPairingOf_of_eq`). The hypothesis is that `f₁` and `f₂`
are bounded on the Siegel charts `m = u b x y κ` of `(R ∩ M_Q)(F) \ M_Q(𝔸)¹` by majorants
`Θ₁(x_b)`, `Θ₂(x_b)` on the positive split component `A_R`, with
`Θ_i(x_b) ≤ |x_b^{ρ_R}| (1 + ∑_α |y_α(b)|)^{n_i} e^{∑_β D_{i,β} t_β(b)} G_i(M)` on each chamber
`t_β(b) ≥ −M` of the relative root coordinates of `b`, and `D_{1,β} + D_{2,β} < 0`. Each
majorant carries a half-modulus factor `|x_b^{ρ_R}|` and need not decay by itself. The two
factors cancel the inverse Iwasawa modulus of `b`, so the product of the majorants times that
inverse modulus decays exponentially in the relative split coordinates, up to the polynomial
factor and the small twist. The chamber `t_β(b) ≥ −M` for a suitable `M` contains the chart
points where `τ_R^Q` is nonzero (`ArthurTruncation.exists_chart_cutoff_exponent_le`).

The case of a relatively truncated square-integrable form `f₁ = Λ^{T,R}φ` and an arbitrary second
function is `ArthurTruncation.exists_integrable_relativeTruncation_mul_of_squareIntegrable`.
Its specialization `ArthurTruncation.integrable_relativeTruncation_mul_of_squareIntegrable_at_zero`
uses the weight for `x = x' = ρ_Q` in `leviTwistedPairingIntegrand`. With `f₂ = ψ` it gives the
absolute convergence used to unfold `∑_{R ⊆ Q} ∫ Λ^{T,R}φ · conj ψ · τ_R^Q` in the computation of
the Levi integral of square-integrable forms at `ω = 0` (Lapid 2011, §5.2, p.320), together with
`ArthurTruncation.integrable_relativeTruncation_mul_of_squareIntegrable_self_at_zero` for `R = Q`.
See the paired Markdown file. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal Pointwise

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  PositiveRealTorus ArthurParabolicSpaces AdelicSiegelFactors
  Langlands.LinearAlgebra.RationalSpan Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
set_option quotPrecheck false in
local notation "Q[" S "]" => (𝓕).finsetIndex S
set_option quotPrecheck false in
local notation "M[" S "]" => (𝓕).M ((𝓕).finsetIndex S)
set_option quotPrecheck false in
local notation "ι[" S "]" => ((𝓕).l ((𝓕).finsetIndex S) ≫ (𝓕).p ((𝓕).finsetIndex S))
set_option quotPrecheck false in
local notation "low[" SQ "]" => (𝓕).intrinsicStandardFamily ((𝓕).finsetIndex SQ)
set_option quotPrecheck false in
local notation "L[" SQ "," SR "," h "]" =>
  (𝓕).intrinsicStandardIndex ((𝓕).finsetIndex SQ) ((𝓕).finsetIndex SR) h
set_option quotPrecheck false in
local notation "ML[" SQ "," SR "," h "]" =>
  (low[SQ]).M ((𝓕).intrinsicStandardIndex ((𝓕).finsetIndex SQ) ((𝓕).finsetIndex SR) h)
set_option quotPrecheck false in
local notation "mL[" SQ "," SR "," h "]" =>
  map F ((low[SQ]).M (L[SQ, SR, h])) M[SQ]
    ((low[SQ]).l (L[SQ, SR, h]) ≫ (low[SQ]).p (L[SQ, SR, h]))
set_option quotPrecheck false in
local notation "pp[" SQ "," SR "," h "]" =>
  positivePointMap F ((low[SQ]).M (L[SQ, SR, h])) ((low[SQ]).A (L[SQ, SR, h]))
    ((low[SQ]).a (L[SQ, SR, h]))
set_option quotPrecheck false in
local notation "B[" SQ "," SR "," h "]" =>
  relativePositiveSubgroup ((low[SQ]).l (L[SQ, SR, h]) ≫ (low[SQ]).p (L[SQ, SR, h]))
    ((low[SQ]).a (L[SQ, SR, h]))
set_option quotPrecheck false in
local notation "N[" SQ "," SR "," h "]" =>
  AdelicSubgroupPoints.adelicPoints F M[SQ]
    (SubgroupFunctor.range ((low[SQ]).iU (L[SQ, SR, h]) ≫ (low[SQ]).p (L[SQ, SR, h])))
set_option quotPrecheck false in
local notation "bM[" SQ "," SR "," h "," k "]" =>
  positiveMap F ((low[SQ]).M (L[SQ, SR, h])) (low[SQ]).T ((low[SQ]).torus (L[SQ, SR, h])) _ k

set_option quotPrecheck false in
local notation "pc[" SQ "," SR "," h "," α "]" =>
  ((low[SQ]).projectedSimpleCoroot (L[SQ, SR, h]) α).val
set_option quotPrecheck false in
local notation "sQ[" ω "," SQ "," SR "," h "," α "]" =>
  ((LinearMap.comp ω (LinearMap.id - ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)))
    ((low[SQ]).projectedSimpleCoroot (L[SQ, SR, h]) α).val).re



/-! ### The kernel of two functions -/

section Kernel

/-- The kernel of the Levi pairing of two functions `f₁`, `f₂` on `G(𝔸)`, as a function of two
points `z`, `g` of `G(𝔸)`:
`f₁(z g) · conj(f₂(z g)) · e^{ω(H_R(z) − H_Q(z))} · τ_R^Q(H_0(z) − T)`,
with `Δ_0^R = SR`, `Δ_0^Q = SQ`. For `f₁ = Λ^{T,R}φ` and `f₂ = Λ^{T,R}ψ` it is
`leviPairingKernel`. -/
def leviPairingKernelOf (SR SQ : Finset Roots) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ)
    (f₁ f₂ : Points → ℂ) (z g : Points) : ℂ :=
  f₁ (z * g) * (starRingEnd ℂ) (f₂ (z * g)) *
    Complex.exp (ω
      (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) (height hi hK hρ z) -
        ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) (height hi hK hρ z))) *
    (ArthurRelative.tau hG hi ν D (SR : Set Roots) (SQ : Set Roots) (height hi hK hρ z - Tp) : ℂ)

/-- The kernel of the `R`-term of the Levi integral is the kernel of the two relatively truncated
functions. -/
theorem leviPairingKernel_eq_leviPairingKernelOf (SR SQ : Finset Roots) (Tp : V T)
    (ω : V T →ₗ[ℝ] ℂ) (φ ψ : Points → ℂ) :
    leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ =
      leviPairingKernelOf hG hi D hK hρ SR SQ Tp ω (relativeTruncation hG hi D hK hρ SR Tp φ)
        (relativeTruncation hG hi D hK hρ SR Tp ψ) :=
  rfl

omit [LocallyOfFiniteType G.X.hom] in
/-- `|f₁(z g) conj(f₂(z g)) e^{ω(H_R(z) − H_Q(z))} τ_R^Q(H_0(z) − T)| =
|f₁(z g)| |f₂(z g)| e^{Re ω(H_R(z) − H_Q(z))} |τ_R^Q(H_0(z) − T)|`. -/
theorem norm_leviPairingKernelOf (SR SQ : Finset Roots) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ)
    (f₁ f₂ : Points → ℂ) (z g : Points) :
    ‖leviPairingKernelOf hG hi D hK hρ SR SQ Tp ω f₁ f₂ z g‖ =
      ‖f₁ (z * g)‖ * ‖f₂ (z * g)‖ *
        Real.exp (ω (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
            (height hi hK hρ z) -
          ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
            (height hi hK hρ z))).re *
        ‖((ArthurRelative.tau hG hi ν D (SR : Set Roots) (SQ : Set Roots)
          (height hi hK hρ z - Tp) : ℤ) : ℂ)‖ := by
  unfold leviPairingKernelOf
  rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_exp]

/-- The kernel of two measurable functions is jointly measurable. -/
theorem measurable_leviPairingKernelOf {SR SQ : Finset Roots}
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ) {f₁ f₂ : Points → ℂ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable fun q : Points × Points =>
      leviPairingKernelOf hG hi D hK hρ SR SQ Tp ω f₁ f₂ q.1 q.2 := by
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  have hmul : Measurable fun q : Points × Points => q.1 * q.2 := measurable_fst.mul measurable_snd
  have hc : Continuous fun z : Points => ω
      (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) (height hi hK hρ z) -
        ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) (height hi hK hρ z)) :=
    continuous_complexLinear_height hi hK hρ
      (ω.comp (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) -
        ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)))
  unfold leviPairingKernelOf
  exact (((hf₁.comp hmul).mul (Complex.continuous_conj.measurable.comp (hf₂.comp hmul))).mul
    ((Complex.measurable_exp.comp hc.measurable).comp measurable_fst)).mul
    ((measurable_tau_relative hG hi D hK hρ _ hSQΔ Tp).comp measurable_fst)

omit [LocallyOfFiniteType G.X.hom] in
include hν in
/-- The kernel of two functions that are left invariant under `R(F)` is left invariant under
`R(F)` in its first variable: `H_R` and `H_Q` are invariant under `R(F) ⊆ Q(F)`, and `τ_R^Q` only
depends on `H_R`. -/
theorem leviPairingKernelOf_rational_mul {SR SQ : Finset Roots} (hRQ : SR ⊆ SQ)
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ) {f₁ f₂ : Points → ℂ}
    (hf₁ : ∀ r ∈ rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)), ∀ x,
      f₁ (r * x) = f₁ x)
    (hf₂ : ∀ r ∈ rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)), ∀ x,
      f₂ (r * x) = f₂ x)
    {z₀ : Points} (hz₀ : z₀ ∈ rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)))
    (z g : Points) :
    leviPairingKernelOf hG hi D hK hρ SR SQ Tp ω f₁ f₂ (z₀ * z) g =
      leviPairingKernelOf hG hi D hK hρ SR SQ Tp ω f₁ f₂ z g := by
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  have hSRΔ : (SR : Set Roots) ⊆ Δ := fun β hβ => hSQΔ (hRQ hβ)
  let a : rationalSubgroup F G := ⟨z₀, rationalImage_le_rationalSubgroup _ hz₀⟩
  have ha : a ∈ parabolicRationalSubgroup F (Standard.parabolicHom i ν (SR : Set Roots)) :=
    (mem_parabolicRationalSubgroup_iff a).mpr hz₀
  have haQ : a ∈ parabolicRationalSubgroup F (Standard.parabolicHom i ν (SQ : Set Roots)) :=
    parabolicRationalSubgroup_mono hG hi hν (Finset.coe_subset.mpr hRQ) hSQΔ ha
  have h3 : ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
      (height hi hK hρ (z₀ * z)) =
      ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) (height hi hK hρ z) :=
    levelProjection_height_rationalParabolic_mul hG hi hν D hK hρ hSRΔ a ha z
  have h4 : ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
      (height hi hK hρ (z₀ * z)) =
      ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) (height hi hK hρ z) :=
    levelProjection_height_rationalParabolic_mul hG hi hν D hK hρ hSQΔ a haQ z
  have h5 : ArthurRelative.tau hG hi ν D (SR : Set Roots) (SQ : Set Roots)
      (height hi hK hρ (z₀ * z) - Tp) =
      ArthurRelative.tau hG hi ν D (SR : Set Roots) (SQ : Set Roots) (height hi hK hρ z - Tp) :=
    tau_rationalParabolic_mul hG hi hν D hK hρ hSRΔ hSQΔ Tp a ha z
  unfold leviPairingKernelOf
  rw [mul_assoc z₀ z g, hf₁ z₀ hz₀, hf₂ z₀ hz₀, h3, h4, h5]

omit [LocallyOfFiniteType G.X.hom] in
include hν in
/-- **Central torus points pass from the first to the second variable of the kernel.** Let `t` be
a point of the maximal split torus whose logarithm is the functional of a real cocharacter
`v ∈ 𝔞_Q`, and `z ∈ G(𝔸)` a point commuting with the image of `t`. Then the kernel at `(t z, g)`
is the kernel at `(z, t g)`. -/
theorem leviPairingKernelOf_torus_mul {SR SQ : Finset Roots} (hRQ : SR ⊆ SQ)
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ) (f₁ f₂ : Points → ℂ)
    (t : AdelicGroupPoints F T.toGrp) {v : V T} (hv : v ∈ rootAnnihilator T (SQ : Set Roots))
    (ht : characterLog F T.toGrp t = cocharacterFunctional v) {z : Points}
    (hcomm : Commute (map F T.toGrp G i t) z) (g : Points) :
    leviPairingKernelOf hG hi D hK hρ SR SQ Tp ω f₁ f₂ (map F T.toGrp G i t * z) g =
      leviPairingKernelOf hG hi D hK hρ SR SQ Tp ω f₁ f₂ z (map F T.toGrp G i t * g) := by
  classical
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  have hSRΔ : (SR : Set Roots) ⊆ Δ := fun β hβ => hSQΔ (hRQ hβ)
  have hH := height_torus_mul hi hK hρ t z
  have hmem := height_torus_mem_rootAnnihilator hi hK hρ t hv ht
  generalize height hi hK hρ (map F T.toGrp G i t) = w at hH hmem
  have hmemR : w ∈ rootAnnihilator T (SR : Set Roots) :=
    (mem_rootAnnihilator _ _).mpr fun α hα => (mem_rootAnnihilator _ _).mp hmem α (hRQ hα)
  have hπR : ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) (w + height hi hK hρ z) =
      w + ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) (height hi hK hρ z) := by
    rw [map_add, ArthurRelative.levelProjection_eq_self hG hi D hν hSRΔ hmemR]
  have hπQ : ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) (w + height hi hK hρ z) =
      w + ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) (height hi hK hρ z) := by
    rw [map_add, ArthurRelative.levelProjection_eq_self hG hi D hν hSQΔ hmem]
  have hτ : ArthurRelative.tau hG hi ν D (SR : Set Roots) (SQ : Set Roots)
      (w + height hi hK hρ z - Tp) =
      ArthurRelative.tau hG hi ν D (SR : Set Roots) (SQ : Set Roots) (height hi hK hρ z - Tp) := by
    rw [ArthurRelative.tau_eq hG hi D _ hSQΔ, ArthurRelative.tau_eq hG hi D _ hSQΔ]
    refine if_congr (forall₂_congr fun β hβ => ?_) rfl rfl
    rw [show w + height hi hK hρ z - Tp = w + (height hi hK hρ z - Tp) by abel, map_add,
      ArthurRelative.levelProjection_eq_self hG hi D hν hSRΔ hmemR, map_add,
      (mem_rootAnnihilator _ _).mp hmem β hβ.1, zero_add]
  unfold leviPairingKernelOf
  rw [hH, hπR, hπQ, hτ, add_sub_add_left_eq_sub, hcomm.eq, mul_assoc z (map F T.toGrp G i t) g]

end Kernel

/-- **The central split component passes from the first to the second variable of the kernel.**
For a positive point `b` of the split component `A_Q` of `M_Q`, `m ∈ M_Q(𝔸)` and `g ∈ G(𝔸)`, the
kernel of two functions at `(b m, g)` is its value at `(m, b g)`. -/
theorem leviPairingKernelOf_positivePointMap_mul [IsAffine G.X.left] {SQ SR : Finset Roots}
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ)
    (f₁ f₂ : Points → ℂ) (b : intrinsicSubgroup F ((𝓕).A Q[SQ])) (m : AdelicGroupPoints F M[SQ])
    (g : Points) :
    leviPairingKernelOf hG hi D hK hρ SR SQ Tp ω f₁ f₂
        (map F M[SQ] G ι[SQ] (positivePointMap F M[SQ] ((𝓕).A Q[SQ]) ((𝓕).a Q[SQ]) b * m)) g =
      leviPairingKernelOf hG hi D hK hρ SR SQ Tp ω f₁ f₂ (map F M[SQ] G ι[SQ] m)
        (map F M[SQ] G ι[SQ] (positivePointMap F M[SQ] ((𝓕).A Q[SQ]) ((𝓕).a Q[SQ]) b) * g) := by
  obtain ⟨t, v, hv, hat, htv⟩ := (𝓕).exists_torus_of_positivePointMap Q[SQ] b
  have hv' : v ∈ rootAnnihilator T (SQ : Set Roots) := by
    have h : v ∈ rootAnnihilator T ((SQ : Set Roots) ∩ Δ) := hv
    rwa [Set.inter_eq_left.mpr fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)] at h
  have hc : IsCentral ((𝓕).a Q[SQ]) := ((𝓕).isCompatible Q[SQ]).splitComponent.1.2
  have hat' : map F M[SQ] G ι[SQ] (positivePointMap F M[SQ] ((𝓕).A Q[SQ]) ((𝓕).a Q[SQ]) b) =
      map F T.toGrp G i t := hat
  have hcomm : Commute (map F T.toGrp G i t) (map F M[SQ] G ι[SQ] m) := by
    have h := (positivePointMap_commute F M[SQ] ((𝓕).A Q[SQ]) ((𝓕).a Q[SQ]) hc b m).map
      (map F M[SQ] G ι[SQ])
    rw [hat'] at h
    exact h
  rw [map_mul, hat']
  exact leviPairingKernelOf_torus_mul hG hi hν D hK hρ hRQ hSQ Tp ω f₁ f₂ t hv' htv hcomm g

/-! ### Bounds on the Siegel charts -/

/-- **Rapid bound on the Siegel charts.** The function `f` on `G(𝔸)` is bounded on the charts of
`(R ∩ M_Q)(F) \ M_Q(𝔸)¹`, translated by `Ω_g`, by the majorant `Θ` on the positive split
component `A_R`, with rapid decay in the direction of `M_R`: for every compact subgroup `K'` of
`M_Q(𝔸)` with the Iwasawa property, every Siegel setup `(T_m, k)` of `M_R`, all compact sets
`Ω_N ⊆ U_{R,Q}(𝔸)` and `Ω_M ⊆ M_R(𝔸)`, every chamber threshold `t` and every `M` there is
`r ≥ 0` such that for every `n` there is `B ≥ 0` with
`|f(ι(m) g)| ≤ B Θ(x_b) e^{r σ(x)} e^{−n ∑_{β ∈ Δ_0^R} log |β(x)|}`
at the chart points `m = u b x y κ` with `u ∈ Ω_N`, `b` in the relative positive split component
with root coordinates at least `−M`, `x` in the chamber of the Siegel torus of `M_R`,
`y ∈ Ω_M`, `κ ∈ K'`, for `g ∈ Ω_g` and every `x_b ∈ A_R` with the image of `b` in `G(𝔸)`. -/
def HasRapidChartBound [IsAffine G.X.left] {SQ SR : Finset Roots} (hle : Q[SR] ≤ Q[SQ])
    (f : Points → ℂ) (Θ : (𝓕).positiveSplitComponent Q[SR] → ℝ) (Ωg : Set Points) : Prop :=
  ∀ (K' : Subgroup (AdelicGroupPoints F M[SQ])),
    IsIwasawaCompact ((low[SQ]).p (low[SQ]).bot) K' →
  ∀ (Tm : CommGroupScheme (Spec (CommRingCat.of F))) (k : Tm ⟶ (low[SQ]).T),
    IsSiegelAlgebraicSetup F (ML[SQ, SR, hle]) (low[SQ]).T
      ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν Tm k →
  ∀ (ΩN : Set (N[SQ, SR, hle])), IsCompact ΩN → ∀ (t : ℝ≥0ˣ)
    (ΩM : Set (AdelicGroupPoints F (ML[SQ, SR, hle]))), IsCompact ΩM → ∀ M₀ : ℝ,
    ∃ r : ℝ, 0 ≤ r ∧ ∀ nn : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ g ∈ Ωg, ∀ n ∈ ΩN, ∀ b : B[SQ, SR, hle],
        (∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
          ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β) →
      ∀ x ∈ weakSimpleRootChamber F Tm (low[SQ]).T k (ML[SQ, SR, hle])
        ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν t,
      ∀ y ∈ ΩM, ∀ κ ∈ K', ∀ xb : (𝓕).positiveSplitComponent Q[SR],
        map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) xb.val =
          map F M[SQ] G ι[SQ] (mL[SQ, SR, hle] (pp[SQ, SR, hle] b.val)) →
        ‖f (map F M[SQ] G ι[SQ] ((n : AdelicGroupPoints F M[SQ]) *
          (mL[SQ, SR, hle] (pp[SQ, SR, hle] b.val) *
            mL[SQ, SR, hle] (bM[SQ, SR, hle, k] x * y)) * κ) * g)‖ ≤
          B * Θ xb *
            Real.exp (r * siegelRootLogSize ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν k x) *
            Real.exp (-(nn : ℝ) * ∑ β ∈ SR, characterLog F Tm.toGrp x.val (k ≫ β))

/-- **Moderate bound on the Siegel charts.** As `HasRapidChartBound`, without decay in the
direction of `M_R`: there are `r ≥ 0` and `B ≥ 0` with
`|f(ι(m) g)| ≤ B Θ(x_b) e^{r σ(x)}` at the chart points. -/
def HasModerateChartBound [IsAffine G.X.left] {SQ SR : Finset Roots} (hle : Q[SR] ≤ Q[SQ])
    (f : Points → ℂ) (Θ : (𝓕).positiveSplitComponent Q[SR] → ℝ) (Ωg : Set Points) : Prop :=
  ∀ (K' : Subgroup (AdelicGroupPoints F M[SQ])),
    IsIwasawaCompact ((low[SQ]).p (low[SQ]).bot) K' →
  ∀ (Tm : CommGroupScheme (Spec (CommRingCat.of F))) (k : Tm ⟶ (low[SQ]).T),
    IsSiegelAlgebraicSetup F (ML[SQ, SR, hle]) (low[SQ]).T
      ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν Tm k →
  ∀ (ΩN : Set (N[SQ, SR, hle])), IsCompact ΩN → ∀ (t : ℝ≥0ˣ)
    (ΩM : Set (AdelicGroupPoints F (ML[SQ, SR, hle]))), IsCompact ΩM → ∀ M₀ : ℝ,
    ∃ r : ℝ, 0 ≤ r ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ g ∈ Ωg, ∀ n ∈ ΩN, ∀ b : B[SQ, SR, hle],
        (∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
          ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β) →
      ∀ x ∈ weakSimpleRootChamber F Tm (low[SQ]).T k (ML[SQ, SR, hle])
        ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν t,
      ∀ y ∈ ΩM, ∀ κ ∈ K', ∀ xb : (𝓕).positiveSplitComponent Q[SR],
        map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) xb.val =
          map F M[SQ] G ι[SQ] (mL[SQ, SR, hle] (pp[SQ, SR, hle] b.val)) →
        ‖f (map F M[SQ] G ι[SQ] ((n : AdelicGroupPoints F M[SQ]) *
          (mL[SQ, SR, hle] (pp[SQ, SR, hle] b.val) *
            mL[SQ, SR, hle] (bM[SQ, SR, hle, k] x * y)) * κ) * g)‖ ≤
          B * Θ xb *
            Real.exp (r * siegelRootLogSize ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν k x)

omit [Mono i.hom.hom.left] in
/-- A rapid bound on the Siegel charts is a moderate bound. -/
theorem HasRapidChartBound.moderate [IsAffine G.X.left] {SQ SR : Finset Roots}
    {hle : Q[SR] ≤ Q[SQ]} {f : Points → ℂ} {Θ : (𝓕).positiveSplitComponent Q[SR] → ℝ}
    {Ωg : Set Points} (h : HasRapidChartBound hG hi hν hle f Θ Ωg) :
    HasModerateChartBound hG hi hν hle f Θ Ωg := by
  intro K' hK' Tm k hsetup ΩN hΩN t ΩM hΩM M₀
  obtain ⟨r, hr, h1⟩ := h K' hK' Tm k hsetup ΩN hΩN t ΩM hΩM M₀
  obtain ⟨B, hB0, hB⟩ := h1 0
  refine ⟨r, hr, B, hB0, fun g hg n hn b hb x hx y hy κ hκ xb hxb => ?_⟩
  have h2 := hB g hg n hn b hb x hx y hy κ hκ xb hxb
  rwa [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_one] at h2

/-- **Functions with interpolated split orbits have a rapid bound on the Siegel charts.** This is
`exists_norm_chart_le_of_interpolation` with the majorant `Θ(a) = ∑_j |ℓ_j(a)|`. -/
theorem hasRapidChartBound_of_interpolation [IsAffine G.X.left] {SQ SR : Finset Roots}
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ) (hle : Q[SR] ≤ Q[SQ]) {f : Points → ℂ}
    (hfu : ∀ (u : AdelicSubgroupPoints.adelicPoints F G
        (SubgroupFunctor.range ((𝓕).iU Q[SR] ≫ (𝓕).p Q[SR]))) (z : Points),
      f ((u : Points) * z) = f z)
    (hdec : ∀ Ω : Set Points, IsCompact Ω → ∀ (τ : ℝ) (S : Finset Roots),
      ratSpan (S : Set Roots) = ⊤ →
      ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ (a : intrinsicSubgroup F T) (R : ℝ), 0 ≤ R →
        (∀ χ ∈ S, |eval T χ (height hi hK hρ (positiveTorusMap F i a))| ≤ R) →
        (∀ β ∈ SR, τ ≤ eval T β (height hi hK hρ (positiveTorusMap F i a))) →
        ∀ c ∈ Ω, ‖f (positiveTorusMap F i a * c)‖ ≤
          B * Real.exp (r * R) *
            Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (height hi hK hρ (positiveTorusMap F i a))))
    {m : ℕ} (pts : Fin m → (𝓕).positiveSplitComponent Q[SR])
    (ℓ : Fin m → (𝓕).positiveSplitComponent Q[SR] → ℂ)
    (hint : ∀ (a : (𝓕).positiveSplitComponent Q[SR]) (z : Points),
      f (map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) a.val * z) =
        ∑ j, f (map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) (pts j).val * z) * ℓ j a)
    (Ωg : Set Points) (hΩg : IsCompact Ωg) :
    HasRapidChartBound hG hi hν hle f (fun a => ∑ j, ‖ℓ j a‖) Ωg := by
  intro K' hK' Tm k hsetup ΩN _ t ΩM hΩM M₀
  obtain ⟨r, hr, h1⟩ := exists_norm_chart_le_of_interpolation hG hi hν hK hρ hSQ hRQ hle hK' k
    hsetup hfu hdec pts ℓ hint Ωg hΩg t ΩM hΩM
  refine ⟨r, hr, fun nn => ?_⟩
  obtain ⟨B, hB0, hB⟩ := h1 nn
  exact ⟨B, hB0, fun g hg n _ b _ x hx y hy κ hκ xb hxb => hB g hg n b x hx y hy κ hκ xb hxb⟩

/-! ### The integral of the kernel over `(R ∩ M_Q)(F) \ M_Q(𝔸)¹` -/

set_option maxHeartbeats 3200000 in
/-- **The kernel of two functions with chart bounds on `(R ∩ M_Q)(F) \ M_Q(𝔸)¹`.** Let `f₁`,
`f₂` be measurable functions on `G(𝔸)`, left invariant under `R(F)`, with a rapid and a moderate
bound on the Siegel charts translated by `Ω_g` (`HasRapidChartBound`, `HasModerateChartBound`)
for majorants `Θ₁`, `Θ₂ ≥ 0` on the positive split component `A_R` such that
`Θ_i(x_b) ≤ |x_b^{ρ_R}| (1 + ∑_α |y_α(b)|)^{n_i} e^{∑_β D_{i,β} t_β(b)} G_i(M)`
for every point `b` of the relative positive split component of `R ∩ M_Q` with root coordinates
`t_β(b) ≥ −M` and every `x_b ∈ A_R` with the image of `b` in `G(𝔸)`, where
`D_{1,β} + D_{2,β} < 0` for all `β`. Then there is `ε > 0` such that for every `ω` with
`|Re ⟨ω, α̌_R − (α̌_R)_Q⟩| ≤ ε` for the projected coroots of the simple roots `α` of `M_Q` outside
`M_R`, the integrals over the chosen fundamental domain of `(R ∩ M_Q)(F)` in `M_Q(𝔸)¹` of
`|f₁(m g)| |f₂(m g)| e^{Re ω(H_R(m) − H_Q(m))} |τ_R^Q(H_0(m) − T)|` are bounded uniformly for
`g ∈ Ω_g`.

The proof is that of `exists_lintegral_leviPairingKernel_le_of_interpolation`, with the two
chart bounds as hypotheses; outside the chamber `t_β(b) ≥ −M` the kernel vanishes
(`exists_chart_cutoff_exponent_le`). -/
theorem exists_lintegral_leviPairingKernelOf_le [IsAffine G.X.left]
    {SQ SR : Finset Roots} (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ)
    (hle : Q[SR] ≤ Q[SQ]) (Tp : V T)
    {f₁ f₂ : Points → ℂ} (hf₁m : Measurable f₁) (hf₂m : Measurable f₂)
    (hf₁P : ∀ r ∈ rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)), ∀ x,
      f₁ (r * x) = f₁ x)
    (hf₂P : ∀ r ∈ rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)), ∀ x,
      f₂ (r * x) = f₂ x)
    (Θ₁ Θ₂ : (𝓕).positiveSplitComponent Q[SR] → ℝ) (hΘ₁0 : ∀ a, 0 ≤ Θ₁ a) (hΘ₂0 : ∀ a, 0 ≤ Θ₂ a)
    {n₁ n₂ : ℕ} (Dv₁ Dv₂ : (low[SQ]).relativeSimpleRoots (L[SQ, SR, hle]) → ℝ) (Gc₁ Gc₂ : ℝ → ℝ)
    (hDv : ∀ β, Dv₁ β + Dv₂ β < 0)
    (hΘ₁ : ∀ (M₀ : ℝ) (b : B[SQ, SR, hle]) (xb : (𝓕).positiveSplitComponent Q[SR])
        (t : intrinsicSubgroup F T),
        map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) xb.val = map F T.toGrp G i t.val →
        characterLog F T.toGrp t.val = cocharacterFunctional
          ((low[SQ]).relativeSplitVector (L[SQ, SR, hle])
            ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b)) →
        (∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
          ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β) →
        Θ₁ xb ≤ ‖(𝓕).halfModulus Q[SR] xb.val‖ *
          (1 + ∑ α, |(low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α|) ^ n₁ *
          Real.exp (∑ β, Dv₁ β * (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
            ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β) * Gc₁ M₀)
    (hΘ₂ : ∀ (M₀ : ℝ) (b : B[SQ, SR, hle]) (xb : (𝓕).positiveSplitComponent Q[SR])
        (t : intrinsicSubgroup F T),
        map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) xb.val = map F T.toGrp G i t.val →
        characterLog F T.toGrp t.val = cocharacterFunctional
          ((low[SQ]).relativeSplitVector (L[SQ, SR, hle])
            ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b)) →
        (∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
          ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β) →
        Θ₂ xb ≤ ‖(𝓕).halfModulus Q[SR] xb.val‖ *
          (1 + ∑ α, |(low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α|) ^ n₂ *
          Real.exp (∑ β, Dv₂ β * (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
            ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β) * Gc₂ M₀)
    (Ωg : Set Points) (h₁ : HasRapidChartBound hG hi hν hle f₁ Θ₁ Ωg)
    (h₂ : HasModerateChartBound hG hi hν hle f₂ Θ₂ Ωg) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ω : V T →ₗ[ℝ] ℂ, (∀ α, |sQ[ω, SQ, SR, hle, α]| ≤ ε) →
      ∃ Cfin : ℝ≥0∞, Cfin < ∞ ∧
      ∀ g ∈ Ωg, ∫⁻ n in LeftCosetSpace.fundamentalDomain
          (parabolicRationalNormOneSubgroup ((low[SQ]).p (L[SQ, SR, hle])))
          (isDiscrete_parabolicRationalNormOneSubgroup _),
        ‖leviPairingKernelOf hG hi D hK hρ SR SQ Tp ω f₁ f₂
          (map F M[SQ] G ι[SQ] (n : AdelicGroupPoints F M[SQ])) g‖ₑ ∂Measure.haar ≤ Cfin := by
  classical
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  have hSRΔ : (SR : Set Roots) ⊆ Δ := fun β hβ => hSQΔ (hRQ hβ)
  have : IsAffineHom M[SQ].X.hom :=
    ((𝓕).isCompatible Q[SQ]).levi.isConnectedReductive.isAffineHom
  have : IsAffineHom (ML[SQ, SR, hle]).X.hom :=
    ((low[SQ]).isCompatible (L[SQ, SR, hle])).levi.isConnectedReductive.isAffineHom
  have : Mono (low[SQ]).i.hom.hom.left := (low[SQ]).maximalSplit.isSplitSubtorus.mono
  obtain ⟨K', hK'⟩ := AdelicGroupPoints.parabolicIwasawaStatement F M[SQ]
    (low[SQ]).connectedReductive _ ((low[SQ]).p (low[SQ]).bot)
    ((low[SQ]).isCompatible (low[SQ]).bot).parabolic
  have hK'I : IsIwasawaCompact ((low[SQ]).p (low[SQ]).bot) K' := hK'.isIwasawaCompact
  -- Siegel coordinates of `(R ∩ M_Q)(F) \ M_Q(𝔸)¹`
  obtain ⟨Tm, k, hsetupM⟩ := (low[SQ]).exists_leviSiegelAlgebraicSetup (L[SQ, SR, hle])
  obtain ⟨ΩN, t, ΩM, dM, Lc, da, hΩN, hΩM, hLc, hda, -, hGEN⟩ :=
    (low[SQ]).exists_parabolicQuotient_lintegral_le (L[SQ, SR, hle]) hK'I k hsetupM
  obtain ⟨M₀, hM₀, hCB⟩ := exists_chart_cutoff_exponent_le hG hi hν D hK hρ hSQ hRQ hle hK'I k
    hsetupM Tp ΩM hΩM
  obtain ⟨r₁, hr₁, hR₁⟩ := h₁ K' hK'I Tm k hsetupM ΩN hΩN t ΩM hΩM M₀
  obtain ⟨r₂, hr₂, B₂, hB₂0, hB₂⟩ := h₂ K' hK'I Tm k hsetupM ΩN hΩN t ΩM hΩM M₀
  have hI : ((L[SQ, SR, hle]).val : Set Roots) = (SR : Set Roots) := by
    change (SR : Set Roots) ∩ Δ = (SR : Set Roots)
    exact Set.inter_eq_left.mpr hSRΔ
  have hSRL : ∀ β, β ∈ SR ↔ β ∈ (L[SQ, SR, hle]).val := fun β => by
    rw [← Finset.mem_coe, ← hI]
    exact Iff.rfl
  obtain ⟨nn, Cn, hCn, hchamber⟩ :=
    (low[SQ]).exists_leviChamber_exp_le (L[SQ, SR, hle]) k hSRL t (r₁ + r₂) dM
  obtain ⟨B₁, hB₁0, hB₁⟩ := hR₁ nn
  -- the integral over the relative split component
  obtain ⟨ε, hε, hfin⟩ := (low[SQ]).lintegral_relativePositive_chamber_lt_top (L[SQ, SR, hle])
    (fun β => Dv₁ β + Dv₂ β) hDv
  refine ⟨ε, hε, fun ω hω => ?_⟩
  obtain ⟨E, hE⟩ := hCB ω
  -- the points of the positive split component of `R`
  choose xb tb hxb hxt htlog hmem hmod using fun b : B[SQ, SR, hle] =>
    (𝓕).exists_positiveSplitComponent_relativeSplitPoint hle b
  have hC0 : 0 ≤ B₁ * B₂ * Cn := mul_nonneg (mul_nonneg hB₁0 hB₂0) hCn
  let Φ : B[SQ, SR, hle] → ℝ≥0∞ := fun b =>
    ENNReal.ofReal (B₁ * B₂ * Cn *
      ((if ∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
              ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β then
            Real.exp E * Real.exp (∑ α, sQ[ω, SQ, SR, hle, α] *
              (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α)
          else 0) * (Θ₁ (xb b) * Θ₂ (xb b))))
  have hΦfin : ∫⁻ b, AdelicGroupPoints.ParabolicIwasawaMeasure.relativePositiveDensity
      ((low[SQ]).p (L[SQ, SR, hle])) ((low[SQ]).l (L[SQ, SR, hle]))
      ((low[SQ]).a (L[SQ, SR, hle])) b * Φ b ∂da < ∞ := by
    refine hfin (fun α => sQ[ω, SQ, SR, hle, α]) hω M₀
      (B₁ * B₂ * Cn * Real.exp E * (Gc₁ M₀ * Gc₂ M₀)) (n₁ + n₂) da hda _ (fun b => ?_)
    have hρ0 : 0 ≤ AdelicGroupPoints.ParabolicIwasawaMeasure.inverseModulus
        ((low[SQ]).l (L[SQ, SR, hle])) (pp[SQ, SR, hle] b.val) := norm_nonneg _
    by_cases hb : ∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
        ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β
    · rw [Set.indicator_of_mem (show (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b ∈
        {y : (low[SQ]).relativeSimpleRoots (L[SQ, SR, hle]) → ℝ |
          ∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle]) y β} from hb)]
      have hreal := density_mul_chart_le (E := E)
        (S := ∑ α, sQ[ω, SQ, SR, hle, α] *
          (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α)
        Dv₁ Dv₂ ((low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
          ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b))
        (hmod b) hρ0 hC0 (hΘ₁ M₀ b (xb b) (tb b) (hxt b) (htlog b) hb)
        (hΘ₂ M₀ b (xb b) (tb b) (hxt b) (htlog b) hb) (hΘ₁0 _) (hΘ₂0 _)
      change ENNReal.ofReal (AdelicGroupPoints.ParabolicIwasawaMeasure.inverseModulus
          ((low[SQ]).l (L[SQ, SR, hle])) (pp[SQ, SR, hle] b.val)) *
        ENNReal.ofReal (B₁ * B₂ * Cn *
          ((if ∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
              ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β then
            Real.exp E * Real.exp (∑ α, sQ[ω, SQ, SR, hle, α] *
              (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α)
          else 0) * (Θ₁ (xb b) * Θ₂ (xb b)))) ≤ _
      rw [ite_eq_left hb, ← ENNReal.ofReal_mul hρ0]
      exact ENNReal.ofReal_le_ofReal hreal
    · rw [Set.indicator_of_notMem (show (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b ∉
        {y : (low[SQ]).relativeSimpleRoots (L[SQ, SR, hle]) → ℝ |
          ∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle]) y β} from hb)]
      change _ * ENNReal.ofReal (B₁ * B₂ * Cn *
          ((if ∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
              ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β then
            Real.exp E * Real.exp (∑ α, sQ[ω, SQ, SR, hle, α] *
              (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α)
          else 0) * (Θ₁ (xb b) * Θ₂ (xb b)))) ≤ _
      rw [ite_eq_right hb, zero_mul, mul_zero, ENNReal.ofReal_zero, mul_zero]
  refine ⟨Lc * ∫⁻ b, AdelicGroupPoints.ParabolicIwasawaMeasure.relativePositiveDensity
    ((low[SQ]).p (L[SQ, SR, hle]))
    ((low[SQ]).l (L[SQ, SR, hle])) ((low[SQ]).a (L[SQ, SR, hle])) b * Φ b ∂da,
    ENNReal.mul_lt_top hLc hΦfin, fun g hg => ?_⟩
  -- the integrand on `M_Q(𝔸)`
  let fM : AdelicGroupPoints F M[SQ] → ℝ≥0∞ := fun m =>
    ‖leviPairingKernelOf hG hi D hK hρ SR SQ Tp ω f₁ f₂ (map F M[SQ] G ι[SQ] m) g‖ₑ
  have hfm : Measurable fM :=
    ((measurable_leviPairingKernelOf hG hi D hK hρ hSQ Tp ω hf₁m hf₂m).comp
      ((map F M[SQ] G ι[SQ]).continuous.measurable.prodMk measurable_const)).enorm
  have hfinv : ∀ g₀ ∈ rationalImage F ((low[SQ]).p (L[SQ, SR, hle])),
      ∀ m : AdelicGroupPoints F M[SQ], fM (g₀ * m) = fM m := by
    intro g₀ hg₀ m
    simp only [fM]
    rw [map_mul, leviPairingKernelOf_rational_mul hG hi hν D hK hρ hRQ hSQ Tp ω hf₁P hf₂P
      (map_intrinsicParabolic_mem_rationalImage_standard hG hi hν hSQ hRQ hle hg₀)]
  have h1 := hGEN fM hfm hfinv Φ (by
    intro n hn b x hx y hy κ hκ
    have hX := hE n b x y hy κ hκ _ rfl
    have hX0 : 0 ≤ Real.exp (ω (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
          (height hi hK hρ (map F M[SQ] G ι[SQ] ((n : AdelicGroupPoints F M[SQ]) *
            (mL[SQ, SR, hle] (pp[SQ, SR, hle] b.val) *
              mL[SQ, SR, hle] (bM[SQ, SR, hle, k] x * y)) * κ))) -
        ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
          (height hi hK hρ (map F M[SQ] G ι[SQ] ((n : AdelicGroupPoints F M[SQ]) *
            (mL[SQ, SR, hle] (pp[SQ, SR, hle] b.val) *
              mL[SQ, SR, hle] (bM[SQ, SR, hle, k] x * y)) * κ))))).re *
        ‖((ArthurRelative.tau hG hi ν D (SR : Set Roots) (SQ : Set Roots)
          (height hi hK hρ (map F M[SQ] G ι[SQ] ((n : AdelicGroupPoints F M[SQ]) *
            (mL[SQ, SR, hle] (pp[SQ, SR, hle] b.val) *
              mL[SQ, SR, hle] (bM[SQ, SR, hle, k] x * y)) * κ)) - Tp) : ℤ) : ℂ)‖ :=
      mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    by_cases hb : ∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
        ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β
    · have hA := hB₁ g hg n hn b hb x hx y hy κ hκ (xb b) (hxb b)
      have hB := hB₂ g hg n hn b hb x hx y hy κ hκ (xb b) (hxb b)
      have hB' : ‖f₂ (map F M[SQ] G ι[SQ] ((n : AdelicGroupPoints F M[SQ]) *
            (mL[SQ, SR, hle] (pp[SQ, SR, hle] b.val) *
              mL[SQ, SR, hle] (bM[SQ, SR, hle, k] x * y)) * κ) * g)‖ ≤
          B₂ * Θ₂ (xb b) *
            Real.exp (r₂ * siegelRootLogSize ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν k x) *
            Real.exp (-((0 : ℕ) : ℝ) * ∑ β ∈ SR, characterLog F Tm.toGrp x.val (k ≫ β)) := by
        rw [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_one]
        exact hB
      have hreal := chart_product_le_of_interpolation hA hB' hX (hchamber x hx) (norm_nonneg _)
        hX0 hB₁0 hB₂0 (hΘ₁0 _) (hΘ₂0 _)
      have h0 : 0 ≤ B₁ * B₂ * Cn *
          ((if ∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
              ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β then
            Real.exp E * Real.exp (∑ α, sQ[ω, SQ, SR, hle, α] *
              (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α)
          else 0) * (Θ₁ (xb b) * Θ₂ (xb b))) := by
        refine mul_nonneg hC0 (mul_nonneg ?_ (mul_nonneg (hΘ₁0 _) (hΘ₂0 _)))
        rw [ite_eq_left hb]
        exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      simp only [fM, Φ]
      rw [← ofReal_norm, norm_leviPairingKernelOf, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (mul_nonneg h0 NNReal.zero_le_coe),
        mul_assoc (‖f₁ _‖ * ‖f₂ _‖)]
      exact ENNReal.ofReal_le_ofReal hreal
    · rw [ite_eq_right hb] at hX
      simp only [fM]
      rw [← ofReal_norm, norm_leviPairingKernelOf, mul_assoc (‖f₁ _‖ * ‖f₂ _‖)]
      exact (ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hX)).le.trans bot_le)
  have h2 : ∫⁻ n in LeftCosetSpace.fundamentalDomain
        (parabolicRationalNormOneSubgroup ((low[SQ]).p (L[SQ, SR, hle])))
        (isDiscrete_parabolicRationalNormOneSubgroup _),
      fM (n : AdelicGroupPoints F M[SQ]) ∂Measure.haar =
      ∫⁻ q : LeftCosetSpace (parabolicRationalNormOneSubgroup ((low[SQ]).p (L[SQ, SR, hle]))),
        fM ((q.out : normOneSubgroup F M[SQ]) : AdelicGroupPoints F M[SQ])
        ∂LeftCosetSpace.haarQuotientMeasure _ (isDiscrete_parabolicRationalNormOneSubgroup _) :=
    (LeftCosetSpace.lintegral_discreteQuotientMeasure _ _ Measure.haar
      (f := fun n : normOneSubgroup F M[SQ] => fM (n : AdelicGroupPoints F M[SQ]))
      (hfm.comp measurable_subtype_coe) (fun c₁ hc₁ w => by
        have hc₂ : (c₁ : AdelicGroupPoints F M[SQ]) ∈
            rationalImage F ((low[SQ]).p (L[SQ, SR, hle])) := by
          obtain ⟨_, ⟨q, rfl⟩, rfl⟩ := hc₁
          exact ⟨q, rfl⟩
        exact hfinv _ hc₂ _)).symm
  exact h2.trans_le h1

/-! ### The Levi pairing in the coordinates `M_Q(𝔸) = A_Q × M_Q(𝔸)¹` -/

set_option maxHeartbeats 1600000 in
/-- **Integrability of the weighted kernel of two functions with chart bounds, in the coordinates
of the canonical family.** Under the hypotheses of `exists_lintegral_leviPairingKernelOf_le` for
every compact set `Ω_g`, let `Γ` be a discrete subgroup of `M_Q(F)` whose image in `G(𝔸)` lies in
`R(F)` and which contains the rational points of the parabolic subgroup `R ∩ M_Q` of `M_Q`, `μ_M`
a Haar measure on `M_Q(𝔸)`, `β` a continuous compactly supported weight and `λ` a parameter. Then
there is `ε > 0` such that for every `ω` with `|Re ⟨ω, α̌_R − (α̌_R)_Q⟩| ≤ ε` for the projected
coroots of the simple roots `α` of `M_Q` outside `M_R`, the function
`(k, m) ↦ β(y(m)) m^λ f₁(m k) conj(f₂(m k)) e^{ω(H_R(m) − H_Q(m))} τ_R^Q(H_0(m) − T)`
is integrable on `K × Γ \ M_Q(𝔸)`.

The proof is that of `exists_integrable_leviPairing_family`, with the kernel bound
`exists_lintegral_leviPairingKernelOf_le`. -/
theorem exists_integrable_leviPairingOf_family [IsAffine G.X.left]
    {SQ SR : Finset Roots} (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ)
    (hle : Q[SR] ≤ Q[SQ]) (Tp : V T)
    {f₁ f₂ : Points → ℂ} (hf₁m : Measurable f₁) (hf₂m : Measurable f₂)
    (hf₁P : ∀ r ∈ rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)), ∀ x,
      f₁ (r * x) = f₁ x)
    (hf₂P : ∀ r ∈ rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)), ∀ x,
      f₂ (r * x) = f₂ x)
    (Θ₁ Θ₂ : (𝓕).positiveSplitComponent Q[SR] → ℝ) (hΘ₁0 : ∀ a, 0 ≤ Θ₁ a) (hΘ₂0 : ∀ a, 0 ≤ Θ₂ a)
    {n₁ n₂ : ℕ} (Dv₁ Dv₂ : (low[SQ]).relativeSimpleRoots (L[SQ, SR, hle]) → ℝ) (Gc₁ Gc₂ : ℝ → ℝ)
    (hDv : ∀ β, Dv₁ β + Dv₂ β < 0)
    (hΘ₁ : ∀ (M₀ : ℝ) (b : B[SQ, SR, hle]) (xb : (𝓕).positiveSplitComponent Q[SR])
        (t : intrinsicSubgroup F T),
        map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) xb.val = map F T.toGrp G i t.val →
        characterLog F T.toGrp t.val = cocharacterFunctional
          ((low[SQ]).relativeSplitVector (L[SQ, SR, hle])
            ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b)) →
        (∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
          ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β) →
        Θ₁ xb ≤ ‖(𝓕).halfModulus Q[SR] xb.val‖ *
          (1 + ∑ α, |(low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α|) ^ n₁ *
          Real.exp (∑ β, Dv₁ β * (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
            ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β) * Gc₁ M₀)
    (hΘ₂ : ∀ (M₀ : ℝ) (b : B[SQ, SR, hle]) (xb : (𝓕).positiveSplitComponent Q[SR])
        (t : intrinsicSubgroup F T),
        map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) xb.val = map F T.toGrp G i t.val →
        characterLog F T.toGrp t.val = cocharacterFunctional
          ((low[SQ]).relativeSplitVector (L[SQ, SR, hle])
            ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b)) →
        (∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
          ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β) →
        Θ₂ xb ≤ ‖(𝓕).halfModulus Q[SR] xb.val‖ *
          (1 + ∑ α, |(low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α|) ^ n₂ *
          Real.exp (∑ β, Dv₂ β * (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
            ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β) * Gc₂ M₀)
    (h₁ : ∀ Ωg : Set Points, IsCompact Ωg → HasRapidChartBound hG hi hν hle f₁ Θ₁ Ωg)
    (h₂ : ∀ Ωg : Set Points, IsCompact Ωg → HasModerateChartBound hG hi hν hle f₂ Θ₂ Ωg)
    (Γ : Subgroup (AdelicGroupPoints F M[SQ]))
    (hΓ : IsDiscrete (Γ : Set (AdelicGroupPoints F M[SQ])))
    (hΓ₁ : Γ ≤ rationalSubgroup F M[SQ])
    (hΓ₂ : ∀ g₀ ∈ Γ, map F M[SQ] G ι[SQ] g₀ ∈
      rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)))
    (hΓ₃ : ∀ g₀ ∈ rationalImage F ((low[SQ]).p (L[SQ, SR, hle])), g₀ ∈ Γ)
    (μM : Measure (AdelicGroupPoints F M[SQ])) (hμM : μM.IsHaarMeasure) {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F ((𝓕).P Q[SQ])) {β : (Fin n → ℝ) → ℝ}
    (hβc : Continuous β) (hβs : HasCompactSupport β)
    (lam : ComplexCharacterParameter F ((𝓕).P Q[SQ])) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ω : V T →ₗ[ℝ] ℂ, (∀ α, |sQ[ω, SQ, SR, hle, α]| ≤ ε) →
      Integrable (fun z : K × LeftCosetSpace Γ =>
        (β (parameterCoordinates F ((𝓕).P Q[SQ]) e (characterLog F ((𝓕).P Q[SQ])
            (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) z.2.out))) : ℂ) *
          parameterPower F ((𝓕).P Q[SQ]) lam
            (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) z.2.out) *
          leviPairingKernelOf hG hi D hK hρ SR SQ Tp ω f₁ f₂
            (map F ((𝓕).P Q[SQ]) G ((𝓕).p Q[SQ])
              (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) z.2.out)) (z.1 : Points))
        ((compactHaarProbability F G K hK.isCompact).prod
          (LeftCosetSpace.discreteQuotientMeasure Γ hΓ μM)) := by
  classical
  have := hμM
  have : IsAffineHom M[SQ].X.hom :=
    ((𝓕).isCompatible Q[SQ]).levi.isConnectedReductive.isAffineHom
  have ha : IsSplitComponent ((𝓕).a Q[SQ]) := ((𝓕).isCompatible Q[SQ]).splitComponent
  have hM : IsConnectedReductive M[SQ] := ((𝓕).isCompatible Q[SQ]).levi.isConnectedReductive
  obtain ⟨π', hπ'⟩ := (𝓕).exists_leviRetraction Q[SQ]
  -- the compact set of second variables of the kernel
  have hΩ := InducedInnerProductIntegrable.isCompact_image_tsupport_positiveCoordinates_mul
    (p := (𝓕).p Q[SQ]) e hM ha ha.1.1.1 hπ' hβs hK.isCompact
  obtain ⟨ε, hε, hfinC⟩ := exists_lintegral_leviPairingKernelOf_le hG hi hν D hK hρ hSQ hRQ hle Tp
    hf₁m hf₂m hf₁P hf₂P Θ₁ Θ₂ hΘ₁0 hΘ₂0 Dv₁ Dv₂ Gc₁ Gc₂ hDv hΘ₁ hΘ₂ _ (h₁ _ hΩ) (h₂ _ hΩ)
  refine ⟨ε, hε, fun ω hω => ?_⟩
  obtain ⟨Cfin, hCfin, hint⟩ := hfinC ω hω
  have hle' : ∀ g₀ ∈ parabolicRationalNormOneSubgroup ((low[SQ]).p (L[SQ, SR, hle])),
      ((g₀ : normOneSubgroup F M[SQ]) : AdelicGroupPoints F M[SQ]) ∈ Γ := by
    intro g₀ hg₀
    refine hΓ₃ _ ?_
    obtain ⟨_, ⟨q, rfl⟩, rfl⟩ := hg₀
    exact ⟨q, rfl⟩
  exact InducedInnerProductIntegrable.integrable_weightedKernel e hM ha ha.1.1.1 hπ' hK.isCompact
    μM hβc hβs lam Γ hΓ hΓ₁ _ (isDiscrete_parabolicRationalNormOneSubgroup _) hle'
    (measurable_leviPairingKernelOf hG hi D hK hρ hSQ Tp ω hf₁m hf₂m)
    (fun g₀ hg₀ m g => by
      rw [map_mul]
      exact leviPairingKernelOf_rational_mul hG hi hν D hK hρ hRQ hSQ Tp ω hf₁P hf₂P
        (hΓ₂ g₀ hg₀) _ g)
    (fun b m g => leviPairingKernelOf_positivePointMap_mul hG hi hν D hK hρ hSQ hRQ Tp ω f₁ f₂
      b m g)
    Cfin hCfin
    (fun b hb k => hint _ (Set.mul_mem_mul ⟨b, subset_tsupport _ hb, rfl⟩ k.2))

/-! ### Integrability -/

set_option maxHeartbeats 1600000 in
/-- **Integrability near `ω = 0` of the weighted kernel of two functions with chart bounds.**
Under the hypotheses of `exists_integrable_leviPairingOf_family`, there are `ε > 0` and a finite
set `S_v ⊆ 𝔞_0` such that for every `ω` with `|Re ⟨ω, v⟩| ≤ ε` for all `v ∈ S_v`, in particular
for `ω = 0`, the function
`(k, m) ↦ β(y(m)) m^λ f₁(m k) conj(f₂(m k)) e^{ω(H_R(m) − H_Q(m))} τ_R^Q(H_0(m) − T)`
is integrable on `K × (R ∩ M_Q)(F) \ M_Q(𝔸)` for the quotient of any Haar measure on `M_Q(𝔸)`.
The set `S_v` consists of the vectors `α̌_R − (α̌_R)_Q` for the projected coroots `α̌_R` of the
simple roots `α` of `M_Q` outside `M_R`.

The Levi component and the parabolic subgroup are the standard ones of a set `J` of characters
equal to the index set of `Q` in the canonical family, so that the statement applies to `J = SQ`. -/
theorem exists_integrable_leviPairingOf_of_eq [IsAffine G.X.left]
    {SQ SR : Finset Roots} (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ)
    (hle : Q[SR] ≤ Q[SQ]) (Tp : V T)
    {f₁ f₂ : Points → ℂ} (hf₁m : Measurable f₁) (hf₂m : Measurable f₂)
    (hf₁P : ∀ r ∈ rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)), ∀ x,
      f₁ (r * x) = f₁ x)
    (hf₂P : ∀ r ∈ rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)), ∀ x,
      f₂ (r * x) = f₂ x)
    (Θ₁ Θ₂ : (𝓕).positiveSplitComponent Q[SR] → ℝ) (hΘ₁0 : ∀ a, 0 ≤ Θ₁ a) (hΘ₂0 : ∀ a, 0 ≤ Θ₂ a)
    {n₁ n₂ : ℕ} (Dv₁ Dv₂ : (low[SQ]).relativeSimpleRoots (L[SQ, SR, hle]) → ℝ) (Gc₁ Gc₂ : ℝ → ℝ)
    (hDv : ∀ β, Dv₁ β + Dv₂ β < 0)
    (hΘ₁ : ∀ (M₀ : ℝ) (b : B[SQ, SR, hle]) (xb : (𝓕).positiveSplitComponent Q[SR])
        (t : intrinsicSubgroup F T),
        map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) xb.val = map F T.toGrp G i t.val →
        characterLog F T.toGrp t.val = cocharacterFunctional
          ((low[SQ]).relativeSplitVector (L[SQ, SR, hle])
            ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b)) →
        (∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
          ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β) →
        Θ₁ xb ≤ ‖(𝓕).halfModulus Q[SR] xb.val‖ *
          (1 + ∑ α, |(low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α|) ^ n₁ *
          Real.exp (∑ β, Dv₁ β * (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
            ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β) * Gc₁ M₀)
    (hΘ₂ : ∀ (M₀ : ℝ) (b : B[SQ, SR, hle]) (xb : (𝓕).positiveSplitComponent Q[SR])
        (t : intrinsicSubgroup F T),
        map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) xb.val = map F T.toGrp G i t.val →
        characterLog F T.toGrp t.val = cocharacterFunctional
          ((low[SQ]).relativeSplitVector (L[SQ, SR, hle])
            ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b)) →
        (∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
          ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β) →
        Θ₂ xb ≤ ‖(𝓕).halfModulus Q[SR] xb.val‖ *
          (1 + ∑ α, |(low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α|) ^ n₂ *
          Real.exp (∑ β, Dv₂ β * (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
            ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β) * Gc₂ M₀)
    (h₁ : ∀ Ωg : Set Points, IsCompact Ωg → HasRapidChartBound hG hi hν hle f₁ Θ₁ Ωg)
    (h₂ : ∀ Ωg : Set Points, IsCompact Ωg → HasModerateChartBound hG hi hν hle f₂ Θ₂ Ωg)
    (J : Set Roots) (hJ : J = (Q[SQ]).val)
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν J))) [μM.IsHaarMeasure] {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    {β : (Fin n → ℝ) → ℝ} (hβc : Continuous β) (hβs : HasCompactSupport β)
    (lam : ComplexCharacterParameter F (Standard.parabolicScheme i ν J)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ Sv : Finset (V T), ∀ ω : V T →ₗ[ℝ] ℂ, (∀ v ∈ Sv, |(ω v).re| ≤ ε) →
      Integrable (fun z : K × LeftCosetSpace
          (leviParabolicRationalSubgroup i ν (SR : Set Roots) J) =>
        (β (parameterCoordinates F _ e (characterLog F _
            (map F _ _ (Standard.leviToParabolic i ν J) z.2.out))) : ℂ) *
          parameterPower F _ lam (map F _ _ (Standard.leviToParabolic i ν J) z.2.out) *
          leviPairingKernelOf hG hi D hK hρ SR SQ Tp ω f₁ f₂
            (map F _ G (Standard.parabolicHom i ν J)
              (map F _ _ (Standard.leviToParabolic i ν J) z.2.out)) (z.1 : Points))
        ((compactHaarProbability F G K hK.isCompact).prod
          (leviParabolicQuotientMeasure i ν (SR : Set Roots) J μM)) := by
  classical
  subst hJ
  have hΓ₂ : ∀ g₀ ∈ leviParabolicRationalSubgroup i ν (SR : Set Roots) (Q[SQ]).val,
      map F M[SQ] G ι[SQ] g₀ ∈
        rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)) := by
    intro g₀ hg₀
    obtain ⟨w, hw, hwa⟩ :=
      Subgroup.mem_map.mp (Subgroup.mem_comap.mp (Subgroup.mem_inf.mp hg₀).2)
    have h := (mem_parabolicRationalSubgroup_iff w).mp hw
    have hwa' : (w : Points) = map F M[SQ] G ι[SQ] g₀ := hwa
    rw [← hwa']
    exact h
  have hΓ₃ : ∀ g₀ ∈ rationalImage F ((low[SQ]).p (L[SQ, SR, hle])),
      g₀ ∈ leviParabolicRationalSubgroup i ν (SR : Set Roots) (Q[SQ]).val := by
    intro g₀ hg₀
    have hR := map_intrinsicParabolic_mem_rationalImage_standard hG hi hν hSQ hRQ hle hg₀
    refine Subgroup.mem_inf.mpr ⟨rationalImage_le_rationalSubgroup _ hg₀,
      Subgroup.mem_comap.mpr ?_⟩
    exact Subgroup.mem_map.mpr ⟨⟨_, rationalImage_le_rationalSubgroup _ hR⟩,
      (mem_parabolicRationalSubgroup_iff _).mpr hR, rfl⟩
  obtain ⟨ε, hε, hint⟩ := exists_integrable_leviPairingOf_family hG hi hν D hK hρ hSQ hRQ hle Tp
    hf₁m hf₂m hf₁P hf₂P Θ₁ Θ₂ hΘ₁0 hΘ₂0 Dv₁ Dv₂ Gc₁ Gc₂ hDv hΘ₁ hΘ₂ h₁ h₂
    (leviParabolicRationalSubgroup i ν (SR : Set Roots) (Q[SQ]).val)
    (isDiscrete_leviParabolicRationalSubgroup i ν _ _) inf_le_left hΓ₂ hΓ₃ μM ‹μM.IsHaarMeasure› e
    hβc hβs lam
  refine ⟨ε, hε, Finset.univ.image fun α : (low[SQ]).relativeSimpleRoots (L[SQ, SR, hle]) =>
    (LinearMap.id - ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) :
      V T →ₗ[ℝ] V T) pc[SQ, SR, hle, α], fun ω hω => hint ω fun α => ?_⟩
  exact hω _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))

set_option maxHeartbeats 1600000 in
/-- **A relatively truncated square-integrable form against a function with a moderate chart
bound.** Let `R ⊊ Q` be standard parabolic subgroups (`Δ_0^R = SR ⊊ SQ = Δ_0^Q`), `φ ∈ 𝒜²_Q`,
`T` a truncation parameter with the decay hypothesis `hLG`, and `f₂` a measurable function on
`G(𝔸)`, left invariant under `R(F)`, with
`|f₂(ι(m) g)| ≤ B |x_b^{ρ_R}| e^{r σ(x)}` at the chart points `m = u b x y κ`
(`HasModerateChartBound` for the majorant `a ↦ |a^{ρ_R}|`, for every compact `Ω_g`). Then there
are `ε > 0` and a finite set `S_v ⊆ 𝔞_0` such that for every `ω` with `|Re ⟨ω, v⟩| ≤ ε` for all
`v ∈ S_v`, in particular for `ω = 0`, the function
`(k, m) ↦ β(y(m)) m^λ Λ^{T,R}φ(m k) conj(f₂(m k)) e^{ω(H_R(m) − H_Q(m))} τ_R^Q(H_0(m) − T)`
is integrable on `K × (R ∩ M_Q)(F) \ M_Q(𝔸)`.

Proof: `Λ^{T,R}φ` has a rapid chart bound (`hasRapidChartBound_of_interpolation`) with the
majorant `Θ₁(a) = ∑_j |ℓ_j(a)|` of the interpolation
`exists_interpolation_relativeTruncation_of_squareIntegrable`, which satisfies
`Θ₁(x_b) ≤ |x_b^{ρ_R}| (1 + ∑_α |y_α(b)|)^{n₁} e^{∑_β D_β t_β(b)} G(M)` on each chamber
`t_β(b) ≥ −M`, with `D_β < 0`. The majorant `Θ₂(a) = |a^{ρ_R}|` of `f₂` satisfies the same kind of
bound with degree `0`, `D_{2,β} = 0` and `G_2 = 1`. So `D_β + D_{2,β} < 0`, and
`exists_integrable_leviPairingOf_of_eq` applies. The two half-modulus factors cancel the inverse
Iwasawa modulus of `b` there. -/
theorem exists_integrable_relativeTruncation_mul_of_squareIntegrable [IsAffine G.X.left]
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hrho : IsClosedSubgroup rho)
    (hKmax : IsMaximalCompactSubgroup F G K)
    {SQ SR : Finset Roots} (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ) (hne : SR ≠ SQ)
    (hle : Q[SR] ≤ Q[SQ]) (Tp : V T)
    (hLG : ∀ φ' : Points → ℂ,
      (𝓕).IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q[SR] φ' →
      ∀ Ω : Set Points, IsCompact Ω → ∀ (τ : ℝ) (S : Finset Roots),
        ratSpan (S : Set Roots) = ⊤ →
      ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ (a : intrinsicSubgroup F T) (R : ℝ), 0 ≤ R →
        (∀ χ ∈ S, |eval T χ (height hi hK hρ (positiveTorusMap F i a))| ≤ R) →
        (∀ β ∈ SR, τ ≤ eval T β (height hi hK hρ (positiveTorusMap F i a))) →
        ∀ c ∈ Ω, ‖relativeTruncation hG hi D hK hρ SR Tp φ' (positiveTorusMap F i a * c)‖ ≤
          B * Real.exp (r * R) *
            Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (height hi hK hρ (positiveTorusMap F i a))))
    {φ : Points → ℂ} (J : Set Roots) (hJ : J = (Q[SQ]).val)
    (hφ : IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth
      (adelicDifferentialCommutator_of_smooth F G hsmooth) (Standard.parabolicHom i ν J)
      (Standard.unipotentToParabolic i ν J) (Standard.leviToParabolic i ν J) φ)
    {f₂ : Points → ℂ} (hf₂m : Measurable f₂)
    (hf₂P : ∀ r ∈ rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)), ∀ x,
      f₂ (r * x) = f₂ x)
    (h₂ : ∀ Ωg : Set Points, IsCompact Ωg → HasModerateChartBound hG hi hν hle f₂
      (fun a => ‖(𝓕).halfModulus Q[SR] a.val‖) Ωg)
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν J))) [μM.IsHaarMeasure] {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    {β : (Fin n → ℝ) → ℝ} (hβc : Continuous β) (hβs : HasCompactSupport β)
    (lam : ComplexCharacterParameter F (Standard.parabolicScheme i ν J)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ Sv : Finset (V T), ∀ ω : V T →ₗ[ℝ] ℂ, (∀ v ∈ Sv, |(ω v).re| ≤ ε) →
      Integrable (fun z : K × LeftCosetSpace
          (leviParabolicRationalSubgroup i ν (SR : Set Roots) J) =>
        (β (parameterCoordinates F _ e (characterLog F _
            (map F _ _ (Standard.leviToParabolic i ν J) z.2.out))) : ℂ) *
          parameterPower F _ lam (map F _ _ (Standard.leviToParabolic i ν J) z.2.out) *
          leviPairingKernelOf hG hi D hK hρ SR SQ Tp ω
            (relativeTruncation hG hi D hK hρ SR Tp φ) f₂
            (map F _ G (Standard.parabolicHom i ν J)
              (map F _ _ (Standard.leviToParabolic i ν J) z.2.out)) (z.1 : Points))
        ((compactHaarProbability F G K hK.isCompact).prod
          (leviParabolicQuotientMeasure i ν (SR : Set Roots) J μM)) := by
  classical
  subst hJ
  have hSR : SR ⊆ simpleFinset ν hG hi := hRQ.trans hSQ
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  have hSRΔ : (SR : Set Roots) ⊆ Δ := fun β hβ => hSQΔ (hRQ hβ)
  have hφA : (𝓕).IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q[SQ] φ :=
    hφ.1
  have hφc : Continuous φ := hφA.2.1.1
  have hφU := fun S (hS : S ⊆ SR) =>
    (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ (hS.trans hRQ) hφA.1).2
  have hφP := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ hRQ hφA.1).1
  have hf₁m : Measurable (relativeTruncation hG hi D hK hρ SR Tp φ) :=
    measurable_relativeTruncation hG hi hν D hK hρ hSR Tp hφc.measurable hφU
  have hf₁P : ∀ r ∈ rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)), ∀ x,
      relativeTruncation hG hi D hK hρ SR Tp φ (r * x) =
        relativeTruncation hG hi D hK hρ SR Tp φ x := by
    intro r hr x
    let a : rationalSubgroup F G := ⟨r, rationalImage_le_rationalSubgroup _ hr⟩
    have ha : a ∈ parabolicRationalSubgroup F (Standard.parabolicHom i ν (SR : Set Roots)) :=
      (mem_parabolicRationalSubgroup_iff a).mpr hr
    have hφP' : ∀ b ∈ parabolicRationalSubgroup F (Standard.parabolicHom i ν (SR : Set Roots)),
        ∀ x, φ ((b : Points) * x) = φ x :=
      fun b hb x => hφP b ((mem_parabolicRationalSubgroup_iff b).mp hb) x
    exact relativeTruncation_rationalParabolic_mul hG hi hν D hK hρ Tp hSRΔ hφP' ⟨a, ha⟩ x
  have hφR := constantTermAutomorphy F G (𝓕) (K.comap (ofInfinite F G).toMonoidHom) rho hsmooth
    hrho _ _ hle φ hφA
  have hΛφ := relativeTruncation_familyConstantTerm hG hi hν D hK hρ hRQ hSQ Tp hφc hφA.1
  have hdecφ := hLG _ hφR
  rw [hΛφ] at hdecφ
  have hfuφ := relativeTruncation_familyRadical_mul hG hi hν D hK hρ hRQ hSQ Tp hφc hφA.1
  obtain ⟨m₁, n₁, pts₁, ℓ₁, Dv₁, Gc₁, hint₁, hDv₁, -, hΘ₁⟩ :=
    exists_interpolation_relativeTruncation_of_squareIntegrable hG hi hν D hK hρ rho hsmooth hrho
      hKmax hSQ hRQ hne hle Tp hφ
  exact exists_integrable_leviPairingOf_of_eq hG hi hν D hK hρ hSQ hRQ hle Tp hf₁m hf₂m hf₁P hf₂P
    (fun a => ∑ j, ‖ℓ₁ j a‖) (fun a => ‖(𝓕).halfModulus Q[SR] a.val‖)
    (fun a => Finset.sum_nonneg fun j _ => norm_nonneg _) (fun a => norm_nonneg _)
    (n₂ := 0) Dv₁ (fun _ => 0) Gc₁ (fun _ => 1) (fun β => by simpa using hDv₁ β) hΘ₁
    (fun M₀ b xb t _ _ _ => by simp)
    (fun Ωg hΩg => hasRapidChartBound_of_interpolation hG hi hν hK hρ hSQ hRQ hle hfuφ hdecφ
      pts₁ ℓ₁ hint₁ Ωg hΩg)
    h₂ (Q[SQ]).val rfl μM e hβc hβs lam

set_option maxHeartbeats 1600000 in
/-- **Absolute convergence of the partly truncated Levi term at `ω = 0`.**
For `R ⊊ Q`, the same hypotheses as in
`exists_integrable_relativeTruncation_mul_of_squareIntegrable` give integrability of
`β(y(m)) m^{−(ρ_Q + conj ρ_Q)} Λ^{T,R}φ(m k) conj(f₂(m k)) τ_R^Q(H_0(m) − T)`.
This is the weight and choice of quotient measure of the `R`-term of
`leviTwistedTruncatedInnerProduct` for `x = x' = ρ_Q`, with the second function untruncated. -/
theorem integrable_relativeTruncation_mul_of_squareIntegrable_at_zero [IsAffine G.X.left]
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hrho : IsClosedSubgroup rho)
    (hKmax : IsMaximalCompactSubgroup F G K)
    {SQ SR : Finset Roots} (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ) (hne : SR ≠ SQ)
    (hle : Q[SR] ≤ Q[SQ]) (Tp : V T)
    (hLG : ∀ φ' : Points → ℂ,
      (𝓕).IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q[SR] φ' →
      ∀ Ω : Set Points, IsCompact Ω → ∀ (τ : ℝ) (S : Finset Roots),
        ratSpan (S : Set Roots) = ⊤ →
      ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ (a : intrinsicSubgroup F T) (R : ℝ), 0 ≤ R →
        (∀ χ ∈ S, |eval T χ (height hi hK hρ (positiveTorusMap F i a))| ≤ R) →
        (∀ β ∈ SR, τ ≤ eval T β (height hi hK hρ (positiveTorusMap F i a))) →
        ∀ c ∈ Ω, ‖relativeTruncation hG hi D hK hρ SR Tp φ' (positiveTorusMap F i a * c)‖ ≤
          B * Real.exp (r * R) *
            Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (height hi hK hρ (positiveTorusMap F i a))))
    {φ : Points → ℂ}
    (hφ : IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth
      (adelicDifferentialCommutator_of_smooth F G hsmooth)
      (Standard.parabolicHom i ν (SQ : Set Roots)) (Standard.unipotentToParabolic i ν (SQ : Set Roots))
      (Standard.leviToParabolic i ν (SQ : Set Roots)) φ)
    {f₂ : Points → ℂ} (hf₂m : Measurable f₂)
    (hf₂P : ∀ r ∈ rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)), ∀ x,
      f₂ (r * x) = f₂ x)
    (h₂ : ∀ Ωg : Set Points, IsCompact Ωg → HasModerateChartBound hG hi hν hle f₂
      (fun a => ‖(𝓕).halfModulus Q[SR] a.val‖) Ωg)
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν (SQ : Set Roots))))
    [μM.IsHaarMeasure] {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set Roots)))
    {β : (Fin n → ℝ) → ℝ} (hβc : Continuous β) (hβs : HasCompactSupport β) :
    Integrable (fun z : K × LeftCosetSpace
        (leviParabolicRationalSubgroup i ν (SR : Set Roots) (SQ : Set Roots)) =>
      let m := map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) z.2.out
      let g := map F _ G (Standard.parabolicHom i ν (SQ : Set Roots)) m
      (β (parameterCoordinates F _ e (characterLog F _ m)) : ℂ) *
        parameterPower F _ (-(halfModulusParameter F _ + parameterConj F _ (halfModulusParameter F _))) m *
        relativeTruncation hG hi D hK hρ SR Tp φ (g * (z.1 : Points)) *
        (starRingEnd ℂ) (f₂ (g * (z.1 : Points))) *
        (ArthurRelative.tau hG hi ν D (SR : Set Roots) (SQ : Set Roots) (height hi hK hρ g - Tp) : ℂ))
      ((compactHaarProbability F G K hK.isCompact).prod
        (leviParabolicQuotientMeasure i ν (SR : Set Roots) (SQ : Set Roots) μM)) := by
  have hJ := (finsetIndex_val_eq hG hi hν hSQ).symm
  obtain ⟨ε, hε, Sv, hint⟩ :=
    exists_integrable_relativeTruncation_mul_of_squareIntegrable hG hi hν D hK hρ rho hsmooth hrho
      hKmax hSQ hRQ hne hle Tp hLG (SQ : Set Roots) hJ hφ hf₂m hf₂P h₂ μM e hβc hβs
      (-(halfModulusParameter F _ + parameterConj F _ (halfModulusParameter F _)))
  have hzero : ∀ v ∈ Sv, |((0 : V T →ₗ[ℝ] ℂ) v).re| ≤ ε := by
    intro v hv
    simpa using hε.le
  refine (hint 0 hzero).congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [leviPairingKernelOf, LinearMap.zero_apply, Complex.exp_zero, mul_one]
  ring

set_option maxHeartbeats 1600000 in
/-- **Absolute convergence of the partly truncated diagonal Levi term at `ω = 0`.**
For `R = Q`, split-component equivariance gives the rapid chart bound for `Λ^{T,Q}φ` with
majorant `a ↦ |a^{ρ_Q}|`. The intrinsic index is the full group of `M_Q`, so the strict exponent
condition on its relative roots is vacuous. -/
theorem integrable_relativeTruncation_mul_of_squareIntegrable_self_at_zero [IsAffine G.X.left]
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    {SQ : Finset Roots} (hSQ : SQ ⊆ simpleFinset ν hG hi) (Tp : V T)
    (hLG : ∀ φ' : Points → ℂ,
      (𝓕).IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q[SQ] φ' →
      ∀ Ω : Set Points, IsCompact Ω → ∀ (τ : ℝ) (S : Finset Roots),
        ratSpan (S : Set Roots) = ⊤ →
      ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ (a : intrinsicSubgroup F T) (R : ℝ), 0 ≤ R →
        (∀ χ ∈ S, |eval T χ (height hi hK hρ (positiveTorusMap F i a))| ≤ R) →
        (∀ β ∈ SQ, τ ≤ eval T β (height hi hK hρ (positiveTorusMap F i a))) →
        ∀ c ∈ Ω, ‖relativeTruncation hG hi D hK hρ SQ Tp φ' (positiveTorusMap F i a * c)‖ ≤
          B * Real.exp (r * R) *
            Real.exp (-(n : ℝ) * ∑ β ∈ SQ, eval T β (height hi hK hρ (positiveTorusMap F i a))))
    {φ : Points → ℂ}
    (hφ : IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth
      (adelicDifferentialCommutator_of_smooth F G hsmooth)
      (Standard.parabolicHom i ν (SQ : Set Roots)) (Standard.unipotentToParabolic i ν (SQ : Set Roots))
      (Standard.leviToParabolic i ν (SQ : Set Roots)) φ)
    {f₂ : Points → ℂ} (hf₂m : Measurable f₂)
    (hf₂P : ∀ r ∈ rationalImage F (Standard.parabolicHom i ν (SQ : Set Roots)), ∀ x,
      f₂ (r * x) = f₂ x)
    (h₂ : ∀ Ωg : Set Points, IsCompact Ωg → HasModerateChartBound hG hi hν
      (le_rfl : Q[SQ] ≤ Q[SQ]) f₂ (fun a => ‖(𝓕).halfModulus Q[SQ] a.val‖) Ωg)
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν (SQ : Set Roots))))
    [μM.IsHaarMeasure] {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set Roots)))
    {β : (Fin n → ℝ) → ℝ} (hβc : Continuous β) (hβs : HasCompactSupport β) :
    Integrable (fun z : K × LeftCosetSpace
        (leviParabolicRationalSubgroup i ν (SQ : Set Roots) (SQ : Set Roots)) =>
      let m := map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) z.2.out
      let g := map F _ G (Standard.parabolicHom i ν (SQ : Set Roots)) m
      (β (parameterCoordinates F _ e (characterLog F _ m)) : ℂ) *
        parameterPower F _ (-(halfModulusParameter F _ + parameterConj F _ (halfModulusParameter F _))) m *
        relativeTruncation hG hi D hK hρ SQ Tp φ (g * (z.1 : Points)) *
        (starRingEnd ℂ) (f₂ (g * (z.1 : Points))) *
        (ArthurRelative.tau hG hi ν D (SQ : Set Roots) (SQ : Set Roots) (height hi hK hρ g - Tp) : ℂ))
      ((compactHaarProbability F G K hK.isCompact).prod
        (leviParabolicQuotientMeasure i ν (SQ : Set Roots) (SQ : Set Roots) μM)) := by
  classical
  have hJ := (finsetIndex_val_eq hG hi hν hSQ).symm
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  let hle : Q[SQ] ≤ Q[SQ] := le_rfl
  have formOfIndex (J : Set Roots) (hJ' : J = (Q[SQ]).val)
      (hForm : IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth
        (adelicDifferentialCommutator_of_smooth F G hsmooth)
        (Standard.parabolicHom i ν J) (Standard.unipotentToParabolic i ν J)
        (Standard.leviToParabolic i ν J) φ) :
      IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth
      (adelicDifferentialCommutator_of_smooth F G hsmooth)
      ((𝓕).p Q[SQ]) ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ]) φ := by
    subst hJ'
    exact hForm
  have hφ' := formOfIndex _ hJ hφ
  have hφA : (𝓕).IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q[SQ] φ :=
    hφ'.1
  have hφeq : IsSplitComponentEquivariant ((𝓕).p Q[SQ]) ((𝓕).l Q[SQ]) φ :=
    hφ'.2.1
  have hφc : Continuous φ := hφA.2.1.1
  have hφU := fun S (hS : S ⊆ SQ) =>
    (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ hS hφA.1).2
  have hφP := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ
    (Finset.Subset.refl SQ) hφA.1).1
  have hf₁m := measurable_relativeTruncation hG hi hν D hK hρ hSQ Tp hφc.measurable hφU
  have hf₁P : ∀ r ∈ rationalImage F (Standard.parabolicHom i ν (SQ : Set Roots)), ∀ x,
      relativeTruncation hG hi D hK hρ SQ Tp φ (r * x) =
        relativeTruncation hG hi D hK hρ SQ Tp φ x := by
    intro r hr x
    let a : rationalSubgroup F G := ⟨r, rationalImage_le_rationalSubgroup _ hr⟩
    have ha : a ∈ parabolicRationalSubgroup F (Standard.parabolicHom i ν (SQ : Set Roots)) :=
      (mem_parabolicRationalSubgroup_iff a).mpr hr
    exact relativeTruncation_rationalParabolic_mul hG hi hν D hK hρ Tp hSQΔ
      (fun b hb y => hφP b ((mem_parabolicRationalSubgroup_iff b).mp hb) y) ⟨a, ha⟩ x
  have hfuφ := relativeTruncation_familyRadical_mul hG hi hν D hK hρ (Finset.Subset.refl SQ)
    hSQ Tp hφc hφA.1
  have h₁ (Ωg : Set Points) (hΩg : IsCompact Ωg) :
      HasRapidChartBound hG hi hν hle (relativeTruncation hG hi D hK hρ SQ Tp φ)
        (fun a => ‖(𝓕).halfModulus Q[SQ] a.val‖) Ωg := by
    have hb := hasRapidChartBound_of_interpolation hG hi hν hK hρ hSQ (Finset.Subset.refl SQ) hle
      hfuφ (hLG φ hφA) (m := 1) (fun _ => 1) (fun _ a => (𝓕).halfModulus Q[SQ] a.val)
      (fun a z => by
        simpa [mul_comm] using relativeTruncation_splitComponent_mul_of_eigen hG hi hν D hK hρ
          (Finset.Subset.refl SQ) hSQ Tp hφc hφA.1 a
          ((𝓕).splitComponentEquivariant_apply Q[SQ] hφeq a.property) z) Ωg hΩg
    simpa only [Fin.sum_univ_one] using hb
  have hEmpty : IsEmpty ((low[SQ]).relativeSimpleRoots (L[SQ, SQ, hle]) : Type) := by
    rw [(𝓕).intrinsicStandardIndex_self Q[SQ]]
    exact ⟨fun a => (Finset.mem_filter.mp a.property).2
      ((mem_simpleFinset _ _).mp (Finset.mem_filter.mp a.property).1)⟩
  obtain ⟨ε, hε, Sv, hint⟩ := exists_integrable_leviPairingOf_of_eq hG hi hν D hK hρ
    hSQ (Finset.Subset.refl SQ) hle Tp hf₁m hf₂m hf₁P hf₂P
    (fun a => ‖(𝓕).halfModulus Q[SQ] a.val‖) (fun a => ‖(𝓕).halfModulus Q[SQ] a.val‖)
    (fun a => norm_nonneg _) (fun a => norm_nonneg _) (n₁ := 0) (n₂ := 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun α => (hEmpty.false α).elim)
    (fun M₀ b xb t _ _ _ => by simp) (fun M₀ b xb t _ _ _ => by simp)
    h₁ h₂ (SQ : Set Roots) hJ μM e hβc hβs
      (-(halfModulusParameter F _ + parameterConj F _ (halfModulusParameter F _)))
  have hzero : ∀ v ∈ Sv, |((0 : V T →ₗ[ℝ] ℂ) v).re| ≤ ε := by
    intro v hv
    simpa using hε.le
  refine (hint 0 hzero).congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [leviPairingKernelOf, LinearMap.zero_apply, Complex.exp_zero, mul_one]
  ring

end Langlands.Global.ArthurTruncation
