import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakLocalFactorization

/-! # The limit of the regularized inner integrals from their local factorization

Waldspurger proves assertion (8) in VI.4.1(ii) by studying the inner integrals `Y(ω, ε)` near
each point `(ω₀, 0)` and then using the compactness of the orbit `O`. This module carries out
the second step. It states the implication from
`CommonLeviRegularizedWeakLocalFactorizationStatement` to
`CommonLeviRegularizedWeakLimitStatement` and proves it. The argument is a general fact about
a compact, locally compact space with a measure (`exists_bound_tendsto_of_localFactorization`)
and the local compactness of the orbit (`orbitPoint_locallyCompactSpace`).
-/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

section General

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- **The local step.** If near `x₀` a function `Y` is a finite sum `Σ_k ζ_k y_k` at almost
every point of a neighbourhood `N₀`, with `y_k` continuous on `N₀ × [0, ε₀[`, `ζ_k` bounded
and tending to `1` almost everywhere, and `Σ_k y_k(x, 0) = L(x)` almost everywhere on `N₀`,
then on some neighbourhood of `x₀` the function `Y` is bounded almost everywhere for small
`ε > 0` and tends to `L` almost everywhere. -/
theorem exists_local_bound_tendsto [LocallyCompactSpace X] (vol : Measure X)
    (Y : X → ℝ → ℂ) (L : X → ℂ) {x₀ : X} {N₀ : Set X} (hN₀ : N₀ ∈ 𝓝 x₀) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) {n : ℕ} (ζ y : Fin n → X → ℝ → ℂ) (c : ℝ)
    (hy : ∀ k, ContinuousOn (fun x : X × ℝ => y k x.1 x.2) (N₀ ×ˢ Set.Ico 0 ε₀))
    (hζ : ∀ k, ∀ x ∈ N₀, ∀ ε ∈ Set.Ioo 0 ε₀, ‖ζ k x ε‖ ≤ c)
    (hζlim : ∀ᵐ x ∂vol, x ∈ N₀ → ∀ k, Tendsto (ζ k x) (𝓝[>] 0) (𝓝 1))
    (hY : ∀ᵐ x ∂vol, x ∈ N₀ → ∀ ε ∈ Set.Ioo 0 ε₀, Y x ε = ∑ k, ζ k x ε * y k x ε)
    (hL : ∀ᵐ x ∂vol, x ∈ N₀ → ∑ k, y k x 0 = L x) :
    ∃ U ∈ 𝓝 x₀, ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∃ B : ℝ,
      (∀ ε ∈ Set.Ioo 0 ε₁, ∀ᵐ x ∂vol, x ∈ U → ‖Y x ε‖ ≤ B) ∧
      ∀ᵐ x ∂vol, x ∈ U → Tendsto (Y x) (𝓝[>] 0) (𝓝 (L x)) := by
  obtain ⟨U, hU, hUN, hUc⟩ := local_compact_nhds hN₀
  have hε₁ : 0 < ε₀ / 2 := half_pos hε₀
  have hsub : U ×ˢ Set.Icc 0 (ε₀ / 2) ⊆ N₀ ×ˢ Set.Ico 0 ε₀ := by
    rintro ⟨x, ε⟩ ⟨hx, hε⟩
    exact ⟨hUN hx, hε.1, lt_of_le_of_lt hε.2 (half_lt_self hε₀)⟩
  have hcpt : IsCompact (U ×ˢ Set.Icc 0 (ε₀ / 2)) := hUc.prod isCompact_Icc
  choose D hD using fun k => hcpt.exists_bound_of_continuousOn ((hy k).mono hsub)
  refine ⟨U, hU, ε₀ / 2, hε₁, ∑ k, c * D k, ?_, ?_⟩
  · intro ε hε
    filter_upwards [hY] with x hx hxU
    have hxN : x ∈ N₀ := hUN hxU
    have hε' : ε ∈ Set.Ioo 0 ε₀ := ⟨hε.1, lt_trans hε.2 (half_lt_self hε₀)⟩
    rw [hx hxN ε hε']
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul]
    have h1 := hζ k x hxN ε hε'
    have h2 : ‖y k x ε‖ ≤ D k := hD k (x, ε) ⟨hxU, hε.1.le, hε.2.le⟩
    exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  · filter_upwards [hζlim, hY, hL] with x hxζ hxY hxL hxU
    have hxN : x ∈ N₀ := hUN hxU
    have hpath : Tendsto (fun ε : ℝ => (x, ε)) (𝓝[>] 0) (𝓝[N₀ ×ˢ Set.Ico 0 ε₀] (x, 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuous_const.prodMk continuous_id).tendsto' (0 : ℝ) (x, 0) rfl).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
        exact ⟨hxN, hε.1.le, hε.2⟩
    have hyk : ∀ k, Tendsto (y k x) (𝓝[>] 0) (𝓝 (y k x 0)) := fun k =>
      ((hy k).continuousWithinAt ⟨hxN, le_refl 0, hε₀⟩).tendsto.comp hpath
    have hsum : Tendsto (fun ε => ∑ k, ζ k x ε * y k x ε) (𝓝[>] 0)
        (𝓝 (∑ k, (1 : ℂ) * y k x 0)) :=
      tendsto_finsetSum _ fun k _ => (hxζ hxN k).mul (hyk k)
    simp only [one_mul, hxL hxN] at hsum
    refine hsum.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    exact (hxY hxN ε hε).symm

/-- **From local factorizations to a global bound and limit.** On a compact, locally compact
space with a measure, suppose every point `x₀` has a neighbourhood on which `Y` has a local
factorization as in `exists_local_bound_tendsto`. Then there are `ε₀ > 0` and `B` such that
`‖Y(x, ε)‖ ≤ B` at almost every `x` for every `ε ∈ ]0, ε₀[`, and `Y(x, ε) → L(x)` as
`ε → 0⁺` at almost every `x`. -/
theorem exists_bound_tendsto_of_localFactorization [CompactSpace X] [LocallyCompactSpace X]
    (vol : Measure X) (Y : X → ℝ → ℂ) (L : X → ℂ)
    (h : ∀ x₀ : X, ∃ N₀ ∈ 𝓝 x₀, ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∃ (n : ℕ) (ζ y : Fin n → X → ℝ → ℂ) (c : ℝ),
        (∀ k, ContinuousOn (fun x : X × ℝ => y k x.1 x.2) (N₀ ×ˢ Set.Ico 0 ε₀)) ∧
        (∀ k, ∀ x ∈ N₀, ∀ ε ∈ Set.Ioo 0 ε₀, ‖ζ k x ε‖ ≤ c) ∧
        (∀ᵐ x ∂vol, x ∈ N₀ → ∀ k, Tendsto (ζ k x) (𝓝[>] 0) (𝓝 1)) ∧
        (∀ᵐ x ∂vol, x ∈ N₀ → ∀ ε ∈ Set.Ioo 0 ε₀, Y x ε = ∑ k, ζ k x ε * y k x ε) ∧
        (∀ᵐ x ∂vol, x ∈ N₀ → ∑ k, y k x 0 = L x)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ B : ℝ,
      (∀ ε ∈ Set.Ioo 0 ε₀, ∀ᵐ x ∂vol, ‖Y x ε‖ ≤ B) ∧
      ∀ᵐ x ∂vol, Tendsto (Y x) (𝓝[>] 0) (𝓝 (L x)) := by
  have hloc : ∀ x₀ : X, ∃ U ∈ 𝓝 x₀, ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∃ B : ℝ,
      (∀ ε ∈ Set.Ioo 0 ε₁, ∀ᵐ x ∂vol, x ∈ U → ‖Y x ε‖ ≤ B) ∧
      ∀ᵐ x ∂vol, x ∈ U → Tendsto (Y x) (𝓝[>] 0) (𝓝 (L x)) := by
    intro x₀
    obtain ⟨N₀, hN₀, ε₀, hε₀, n, ζ, y, c, hy, hζ, hζlim, hY, hL⟩ := h x₀
    exact exists_local_bound_tendsto vol Y L hN₀ hε₀ ζ y c hy hζ hζlim hY hL
  choose U hU ε₁ hε₁ B hB hlim using hloc
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover U hU
  have hcover : ∀ x : X, ∃ z ∈ s, x ∈ U z := by
    intro x
    have hx : x ∈ ⋃ z ∈ s, U z := by rw [hs]; trivial
    simpa only [Set.mem_iUnion, exists_prop] using hx
  let E : Finset ℝ := insert 1 (s.image ε₁)
  have hE : E.Nonempty := Finset.insert_nonempty _ _
  refine ⟨E.min' hE, ?_, ∑ z ∈ s, |B z|, ?_, ?_⟩
  · obtain ⟨e, he, hmin⟩ : ∃ e ∈ E, E.min' hE = e := ⟨_, Finset.min'_mem E hE, rfl⟩
    rw [hmin]
    rcases Finset.mem_insert.1 he with rfl | he
    · exact one_pos
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 he
      exact hε₁ z
  · intro ε hε
    have hall : ∀ᵐ x ∂vol, ∀ z ∈ s, x ∈ U z → ‖Y x ε‖ ≤ B z := by
      refine (eventually_all_finset s).2 fun z hz => hB z ε ⟨hε.1, ?_⟩
      exact lt_of_lt_of_le hε.2
        (Finset.min'_le E _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ε₁ hz)))
    filter_upwards [hall] with x hx
    obtain ⟨z, hz, hxz⟩ := hcover x
    exact (hx z hz hxz).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun z => |B z|) (fun _ _ => abs_nonneg _) hz))
  · have hall : ∀ᵐ x ∂vol, ∀ z ∈ s, x ∈ U z → Tendsto (Y x) (𝓝[>] 0) (𝓝 (L x)) :=
      (eventually_all_finset s).2 fun z _ => hlim z
    filter_upwards [hall] with x hx
    obtain ⟨z, hz, hxz⟩ := hcover x
    exact hx z hz hxz

end General

open WeylOrbits WeylSections WeylDescent InvariantComparison

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}

variable {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu

/-- The orbit is compact: the unitary unramified characters of the literal Levi form a compact
group, by their finite circle coordinates. -/
theorem orbitPoint_compactSpace (t : Theta) : CompactSpace (GlobalForm.OrbitPoint a ha mu t) := by
  let : CompactSpace (unitaryUnramifiedCharacters (chosenLeviModel t.1).normCharacters) :=
    (chosenLeviModel t.1).unitaryCoordinates.symm.toHomeomorph.compactSpace
  exact compactSpace_discreteSeriesOrbit _ _ _ _ _

/-- The orbit is locally compact: it is the image of the unitary unramified characters, which
are locally compact by their finite circle coordinates, under an open quotient map. -/
theorem orbitPoint_locallyCompactSpace (t : Theta) :
    LocallyCompactSpace (GlobalForm.OrbitPoint a ha mu t) := by
  let : LocallyCompactSpace (unitaryUnramifiedCharacters (chosenLeviModel t.1).normCharacters) :=
    (chosenLeviModel t.1).unitaryCoordinates.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  exact (isOpenQuotientMap_discreteSeriesOrbitMap _ _ _ _ _).locallyCompactSpace

set_option hygiene false in
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))
  {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  {ν : cocharacterLattice S}
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

/-- **The limit of the regularized inner integrals from their local factorization**
(Waldspurger VI.4.1, proof of (ii), the passage from the neighbourhood of a point `(χ, 0)` to
assertion (8), pp. 312–313). The local factorization of the inner integrals near every point of
the orbit implies their bound for small `ε` and their limit as `ε → 0⁺`. -/
def CommonLeviRegularizedWeakLimitReductionStatement : Prop :=
  CommonLeviRegularizedWeakLocalFactorizationStatement C hindex Q hK hPK ρ hi →
    CommonLeviRegularizedWeakLimitStatement C hindex Q hK hPK ρ hi

/-- `CommonLeviRegularizedWeakLocalFactorizationStatement` implies
`CommonLeviRegularizedWeakLimitStatement`. -/
theorem commonLeviRegularizedWeakLimitReduction :
    CommonLeviRegularizedWeakLimitReductionStatement C hindex Q hK hPK ρ hi := by
  intro hloc hgen hρ hvert hcompat hhaar hschw τ hτ t q hq hnorm W lift hlift hFactor v m
  let := hG.finite_relativeWeylGroup i hi
  let := orbitPoint_compactSpace (a := a) (ha := ha) (mu := mu) t
  let := orbitPoint_locallyCompactSpace (a := a) (ha := ha) (mu := mu) t
  exact exists_bound_tendsto_of_localFactorization
    (GlobalSynthesis.componentOrbitMeasure a ha mu hindex t)
    (fun ω ε => commonLeviRegularizedWeakInner C Q hK τ t q hFactor ε v m ω)
    (fun ω => sourceWeylScale hG C.presentation hK t.1 •
      semistandardWeylConjugacySum i t.1.toLevi q.toLevi (C.centralizer_le t.1)
        (fun w => constantTermWeylOrbit C (lift w) v ω 1 m))
    (hloc hgen hρ hvert hcompat hhaar hschw τ hτ t q hq hnorm lift hlift hFactor v m)

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
