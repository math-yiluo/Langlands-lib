import Langlands.BaseChange.SatakeCharacter
import Langlands.BaseChange.SatakePrincipalSeriesSection
import Langlands.TraceFormula.PiTwistedOrbitalProduct
import Langlands.BaseChange.BorelJacquetNormalization
import Langlands.Representation.RankinSelberg.RankOneMatrixWhittakerComparisonLevelSets

/-!
# Separation of bi-invariant functions by spherical sections on products

A family of weights `Φ z` on a group `G` separates the bi-`K`-invariant test functions if a
continuous compactly supported bi-`K`-invariant function whose integrals against all `Φ z`
vanish is zero. For `GL_{r+1}` of a `p`-adic field and the normalized spherical sections of the
unramified principal series this is the separation of the spherical Hecke algebra by its Satake
characters. The property passes to finite products of groups, with the products of the weights.
See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology Filter

namespace Langlands.BaseChange

universe u v w

section Abstract

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The weights `Φ z` separate the continuous compactly supported bi-`K`-invariant functions
on `G` for the measure `μ`: such a function whose integrals against all the `Φ z` vanish is
zero. -/
def SphericalSeparation [MeasurableSpace G] {Z : Type*} (μ : Measure G) (K : Set G)
    (Φ : Z → G → ℂ) : Prop :=
  ∀ h : G → ℂ, Continuous h → HasCompactSupport h →
    (∀ k ∈ K, ∀ g, h (k * g) = h g) → (∀ k ∈ K, ∀ g, h (g * k) = h g) →
    (∀ z, ∫ g, h g * Φ z g ∂μ = 0) → h = 0

/-- Separation is transported along an isomorphism of topological groups carrying the measure,
the invariance set and the weights. -/
theorem SphericalSeparation.of_equiv [MeasurableSpace G] {G' : Type v} [Group G']
    [TopologicalSpace G'] [MeasurableSpace G'] [BorelSpace G] [BorelSpace G'] {Z Z' : Type w}
    {μ : Measure G} {μ' : Measure G'} {K : Set G} {K' : Set G'} {Φ : Z → G → ℂ}
    {Φ' : Z' → G' → ℂ} (e : G ≃ₜ* G') (hμ : Measure.map e μ = μ')
    (hK : ∀ g, e g ∈ K' ↔ g ∈ K) (eZ : Z ≃ Z') (hΦ : ∀ z g, Φ' (eZ z) (e g) = Φ z g)
    (h : SphericalSeparation μ K Φ) : SphericalSeparation μ' K' Φ' := by
  intro h' hc hcs hl hr hz
  let E : G ≃ᵐ G' := e.toHomeomorph.toMeasurableEquiv
  have hE : (E : G → G') = e := rfl
  have key : h' ∘ e = 0 := by
    refine h _ (hc.comp e.continuous) (hcs.comp_homeomorph e.toHomeomorph) ?_ ?_ ?_
    · intro k hk g
      change h' (e (k * g)) = h' (e g)
      rw [map_mul]
      exact hl _ ((hK k).mpr hk) _
    · intro k hk g
      change h' (e (g * k)) = h' (e g)
      rw [map_mul]
      exact hr _ ((hK k).mpr hk) _
    · intro z
      have hz' := hz (eZ z)
      rw [← hμ, ← hE, integral_map_equiv] at hz'
      refine Eq.trans ?_ hz'
      refine integral_congr_ae (ae_of_all _ fun g => ?_)
      change h' (e g) * Φ z g = h' (e g) * Φ' (eZ z) (e g)
      rw [hΦ]
  funext g'
  have hg := congrFun key (e.symm g')
  simpa using hg

/-- A trivial group is separated by the constant weight one, for a probability measure. -/
theorem SphericalSeparation.of_subsingleton [MeasurableSpace G] [Subsingleton G] [Nonempty G]
    {Z : Type w} [Nonempty Z] {μ : Measure G} [IsProbabilityMeasure μ] {K : Set G}
    {Φ : Z → G → ℂ} (hΦ : ∀ z g, Φ z g = 1) : SphericalSeparation μ K Φ := by
  intro h _ _ _ _ hz
  obtain ⟨z⟩ := ‹Nonempty Z›
  obtain ⟨g₀⟩ := ‹Nonempty G›
  have hconst : (fun g => h g * Φ z g) = fun _ => h g₀ := by
    funext g
    rw [hΦ, mul_one, Subsingleton.elim g g₀]
  have h0 := hz z
  rw [hconst, integral_const, probReal_univ, one_smul] at h0
  funext g
  rw [Subsingleton.elim g g₀, h0]
  rfl

variable [IsTopologicalGroup G]

/-- Separation passes to products, with the products of the weights. -/
theorem SphericalSeparation.prod [MeasurableSpace G] {G₁ : Type v} [Group G₁] [TopologicalSpace G₁]
    [IsTopologicalGroup G₁] [T2Space G] [T2Space G₁] [SecondCountableTopology G]
    [SecondCountableTopology G₁] [MeasurableSpace G₁] [BorelSpace G] [BorelSpace G₁]
    {Z₀ Z₁ : Type w} {μ₀ : Measure G} {μ₁ : Measure G₁} [SigmaFinite μ₀] [SigmaFinite μ₁]
    [IsFiniteMeasureOnCompacts μ₀] [IsFiniteMeasureOnCompacts μ₁]
    {K₀ : Set G} {K₁ : Set G₁} (hK₀ : IsOpen K₀) (h1₀ : (1 : G) ∈ K₀) (h1₁ : (1 : G₁) ∈ K₁)
    {Φ₀ : Z₀ → G → ℂ} {Φ₁ : Z₁ → G₁ → ℂ} (hΦ₀ : ∀ z, Continuous (Φ₀ z))
    (hΦ₁ : ∀ z, Continuous (Φ₁ z)) (h₀ : SphericalSeparation μ₀ K₀ Φ₀)
    (h₁ : SphericalSeparation μ₁ K₁ Φ₁) :
    SphericalSeparation (μ₀.prod μ₁) (K₀ ×ˢ K₁)
      (fun (z : Z₀ × Z₁) (g : G × G₁) => Φ₀ z.1 g.1 * Φ₁ z.2 g.2) := by
  intro h hc hcs hl hr hz
  have hTc : IsCompact (tsupport h) := hcs
  have hslice : ∀ g₀ : G, (fun g₁ => h (g₀, g₁)) = 0 := by
    intro g₀
    refine h₁ _ (hc.comp (Continuous.prodMk_right g₀)) ?_ ?_ ?_ ?_
    · refine HasCompactSupport.intro (hTc.image continuous_snd) fun g₁ hg₁ => ?_
      by_contra hne
      exact hg₁ ⟨(g₀, g₁), subset_tsupport _ hne, rfl⟩
    · intro k hk g₁
      have := hl (1, k) ⟨h1₀, hk⟩ (g₀, g₁)
      simpa using this
    · intro k hk g₁
      have := hr (1, k) ⟨h1₀, hk⟩ (g₀, g₁)
      simpa using this
    · intro z₁
      let H : G → ℂ := fun g₀ => ∫ g₁, h (g₀, g₁) * Φ₁ z₁ g₁ ∂μ₁
      have hHr : ∀ k ∈ K₀, ∀ g, H (g * k) = H g := by
        intro k hk g
        refine integral_congr_ae (ae_of_all _ fun g₁ => ?_)
        have := hr (k, 1) ⟨hk, h1₁⟩ (g, g₁)
        simp only [Prod.mk_mul_mk, mul_one] at this
        simp only [this]
      have hHl : ∀ k ∈ K₀, ∀ g, H (k * g) = H g := by
        intro k hk g
        refine integral_congr_ae (ae_of_all _ fun g₁ => ?_)
        have := hl (k, 1) ⟨hk, h1₁⟩ (g, g₁)
        simp only [Prod.mk_mul_mk, one_mul] at this
        simp only [this]
      have hH : H = 0 := by
        refine h₀ H (Langlands.RankinSelberg.isLocallyConstant_of_mul_right_invariant hK₀ h1₀
          (fun g k hk => hHr k hk g)).continuous ?_ hHl hHr ?_
        · refine HasCompactSupport.intro (hTc.image continuous_fst) fun g hg => ?_
          have hzero : (fun g₁ => h (g, g₁) * Φ₁ z₁ g₁) = 0 := by
            funext g₁
            by_contra hne
            have hne' : h (g, g₁) ≠ 0 := fun h0 => hne (by simp [h0])
            exact hg ⟨(g, g₁), subset_tsupport _ hne', rfl⟩
          change ∫ g₁, h (g, g₁) * Φ₁ z₁ g₁ ∂μ₁ = 0
          rw [hzero]
          exact integral_zero _ _
        · intro z₀
          have hint : Integrable (fun g : G × G₁ => h g * (Φ₀ z₀ g.1 * Φ₁ z₁ g.2))
              (μ₀.prod μ₁) :=
            (hc.mul (((hΦ₀ z₀).comp continuous_fst).mul ((hΦ₁ z₁).comp continuous_snd))
              ).integrable_of_hasCompactSupport hcs.mul_right
          have hF := integral_prod _ hint
          rw [hz (z₀, z₁)] at hF
          refine Eq.trans ?_ hF.symm
          refine integral_congr_ae (ae_of_all _ fun g => ?_)
          change (∫ g₁, h (g, g₁) * Φ₁ z₁ g₁ ∂μ₁) * Φ₀ z₀ g = _
          rw [← integral_mul_const]
          refine integral_congr_ae (ae_of_all _ fun g₁ => ?_)
          simp only
          ring
      exact congrFun hH g₀
  funext g
  exact congrFun (hslice g.1) g.2

end Abstract

section Pi

open Langlands.TraceFormula

/-- Separation passes to finite products indexed by `Fin m`, with the products of the
weights. -/
theorem SphericalSeparation.pi : ∀ (m : ℕ) {G : Fin m → Type v} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
    [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
    {Z : Fin m → Type w} (μ : ∀ i, Measure (G i)) [∀ i, SigmaFinite (μ i)]
    [∀ i, IsFiniteMeasureOnCompacts (μ i)] (K : ∀ i, Set (G i)) (Φ : ∀ i, Z i → G i → ℂ),
    (∀ i, IsOpen (K i)) → (∀ i, (1 : G i) ∈ K i) → (∀ i z, Continuous (Φ i z)) →
    (∀ i, SphericalSeparation (μ i) (K i) (Φ i)) →
    SphericalSeparation (Measure.pi μ) (Set.univ.pi K)
      (fun (z : ∀ i, Z i) (g : ∀ i, G i) => ∏ i, Φ i (z i) (g i))
  | 0, G, _, _, _, _, _, _, _, Z, μ, _, _, K, Φ, _, _, _, _ => by
    have : ∀ i, IsProbabilityMeasure (μ i) := fun i => i.elim0
    have : ∀ i, Nonempty (Z i) := fun i => i.elim0
    exact SphericalSeparation.of_subsingleton (fun z g => Finset.prod_of_isEmpty _)
  | m + 1, G, _, _, _, _, _, _, _, Z, μ, _, _, K, Φ, hK, h1, hΦ, h => by
    have ht := SphericalSeparation.pi m (G := fun i : Fin m => G i.succ)
      (Z := fun i : Fin m => Z i.succ) (fun i => μ i.succ) (fun i => K i.succ)
      (fun i => Φ i.succ) (fun i => hK i.succ) (fun i => h1 i.succ) (fun i => hΦ i.succ)
      (fun i => h i.succ)
    have h1' : (1 : ∀ i : Fin m, G i.succ) ∈ Set.univ.pi fun i : Fin m => K i.succ :=
      fun i _ => h1 i.succ
    have hP := SphericalSeparation.prod (hK 0) (h1 0) h1' (hΦ 0)
      (fun (z : ∀ i : Fin m, Z i.succ) => continuous_finsetProd _ fun (i : Fin m) _ =>
        (hΦ i.succ (z i)).comp (continuous_apply i)) (h 0) ht
    refine hP.of_equiv (finSuccPiEquiv G) (map_finSuccPiEquiv_prod_pi μ) ?_
      (Fin.consEquiv Z) ?_
    · intro g
      simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, Fin.forall_fin_succ,
        finSuccPiEquiv_apply_zero, finSuccPiEquiv_apply_succ]
    · intro z g
      rw [Fin.prod_univ_succ]
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, finSuccPiEquiv_apply_zero,
        finSuccPiEquiv_apply_succ]
      rfl

end Pi

section GeneralLinear

open Correspondence Langlands.Unramified

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (r : ℕ)

/-- The normalized spherical sections of the unramified principal series separate the
bi-`GL_{r+1}(O_F)`-invariant test functions on `GL_{r+1}(F)`: this is the separation of the
spherical Hecke algebra by its Satake characters. -/
theorem sphericalSeparation_generalLinear :
    SphericalSeparation (sphericalHaar F r)
      (sphericalOpenSubgroup F r : Set (GeneralLinear (r + 1) F.Carrier))
      (fun z : Fin (r + 1) → ℂˣ => sphericalPrincipalSeriesSection F z) := by
  intro h hc hcs hl hr hz
  let K := sphericalOpenSubgroup F r
  let f₀ : HarmonicAnalysis.SchwartzBruhat (GeneralLinear (r + 1) F.Carrier) :=
    ⟨h, Langlands.RankinSelberg.isLocallyConstant_of_mul_right_invariant K.isOpen K.one_mem
      (fun g k hk => hr k hk g), hcs⟩
  have hf₀ : f₀ ∈ Hecke.TestFunction.biInvariant K.toSubgroup K.toSubgroup :=
    ⟨fun k x => hl k k.2 x, fun k x => hr k k.2 x⟩
  let f : SphericalHeckeAlgebra F r := ⟨f₀, hf₀⟩
  have hf : f = 0 := by
    refine (satakeCharacter p F r).2 f fun s ω hω => ?_
    obtain ⟨z, rfl⟩ := Eigenvalues.ofTuple_surjective (r + 1) s
    rw [satakeCharacter_eq_integral_sphericalPrincipalSeriesSection F z ω hω f]
    exact hz z
  funext g
  have hg := congrArg (fun f : SphericalHeckeAlgebra F r => f g) hf
  exact hg

open Correspondence in
/-- On an invertible upper triangular matrix with diagonal orders `ν`, the normalized spherical
section is `(√q)^(-ρ(ν))` times `∏ z_k^(ν_k)`, where `q` is the residue cardinality and
`ρ(ν) = Σ_{i<j} (ν_i - ν_j)` (`regularElementaryRho`); `(√q)^(-ρ(ν))` is the half modulus. -/
theorem sphericalPrincipalSeriesSection_of_isUpperTriangular (z : Fin (r + 1) → ℂˣ)
    (b : GeneralLinear (r + 1) F.Carrier) (hb : b.val.IsUpperTriangular)
    (ν : Fin (r + 1) → ℤ) (hν : ∀ k, F.canonicalTopologicalData.ord (b.val k k) = ν k) :
    sphericalPrincipalSeriesSection F z b =
      ((Real.sqrt (F.canonicalTopologicalData.residueCardinality : ℝ) : ℝ) : ℂ) ^
          (-regularElementaryRho ν) * ∏ k, (z k : ℂ) ^ ν k := by
  have hB : b ∈ (borelShape r).parabolic F.Carrier :=
    GeneralLinear.BlockShape.mem_parabolic_of_isUpperTriangular (borelShape r) b hb
  let d : Fin (r + 1) → F.Carrierˣ := fun k =>
    GeneralLinear.determinant ((borelShape r).leviProjection F.Carrier ⟨b, hB⟩ k)
  have hU : ∀ k, Unique (Fin ((borelShape r).size k)) := fun _ =>
    inferInstanceAs (Unique (Fin 1))
  have hidx : ∀ k (i : Fin ((borelShape r).size k)), (borelShape r).index k i = k :=
    fun k i => GeneralLinear.BlockShape.singletons_index (n := r + 1) k i
  have hentry : ∀ k (i j : Fin ((borelShape r).size k)),
      ((borelShape r).leviProjection F.Carrier ⟨b, hB⟩ k).val i j = b.val k k := by
    intro k i j
    rw [GeneralLinear.BlockShape.leviProjection_apply, hidx, hidx]
  have hd : ∀ k, (d k : F.Carrier) = b.val k k := by
    intro k
    have := hU k
    change Matrix.det (((borelShape r).leviProjection F.Carrier ⟨b, hB⟩ k).val) = _
    rw [Matrix.det_unique]
    exact hentry k _ _
  have hlevi : (borelShape r).leviProjection F.Carrier ⟨b, hB⟩ =
      GeneralLinear.BlockShape.singletonLevi F.Carrier d := by
    funext k
    apply Units.ext
    ext i j
    obtain rfl : i = j := Subsingleton.elim i j
    rw [hentry]
    change b.val k k = ((GeneralLinear.scalar (d k) : GeneralLinear 1 F.Carrier) :
      Matrix (Fin 1) (Fin 1) F.Carrier) i i
    simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    exact (hd k).symm.trans (Matrix.diagonal_apply_eq (fun _ => (d k : F.Carrier)) i).symm
  refine (sphericalPrincipalSeriesSection_borel F z ⟨b, hB⟩).trans ?_
  have hq : (0 : ℝ) ≤ (F.canonicalTopologicalData.residueCardinality : ℝ) := Nat.cast_nonneg _
  congr 1
  · rw [PadicField.TopologicalData.parabolicHalfModulus_apply,
      PadicField.TopologicalData.leviHalfModulus_apply, hlevi, Real.coe_sqrt]
    have hm := leviModulus_singletonLevi_of_ord F d ν (fun k => by rw [hd]; exact hν k)
    change ((Real.sqrt ((F.canonicalTopologicalData.leviModulus
      (GeneralLinear.BlockShape.singletons (r + 1))
      (GeneralLinear.BlockShape.singletonLevi F.Carrier d) : NNReal) : ℝ) : ℝ) : ℂ) = _
    rw [hm]
    have hs : Real.sqrt ((F.canonicalTopologicalData.residueCardinality : ℝ) ^
        (-regularElementaryRho ν)) =
        Real.sqrt (F.canonicalTopologicalData.residueCardinality : ℝ) ^
          (-regularElementaryRho ν) := by
      rw [Real.sqrt_eq_iff_mul_self_eq (zpow_nonneg hq _) (zpow_nonneg (Real.sqrt_nonneg _) _),
        ← mul_zpow, Real.mul_self_sqrt hq]
    rw [hs]
    push_cast
    rfl
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [character_apply]
    change ((z k ^ F.canonicalTopologicalData.ord (d k : F.Carrier) : ℂˣ) : ℂ) = _
    rw [hd, hν, Units.val_zpow_eq_zpow_val]

/-- The normalized spherical section is continuous, being locally constant. -/
theorem continuous_sphericalPrincipalSeriesSection (z : Fin (r + 1) → ℂˣ) :
    Continuous (sphericalPrincipalSeriesSection F z) :=
  (isLocallyConstant_sphericalPrincipalSeriesSection F z).continuous

end GeneralLinear

section Cosets

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G]

/-- Integration of a finitely supported function on `G ⧸ J` against a right `J`-invariant
weight is a finite sum over the support, when the left invariant measure gives the open
subgroup `J` volume one. -/
theorem integral_cosetFunction_mul {J : Subgroup G} (hJ : IsOpen (J : Set G)) (μ : Measure G)
    [μ.IsMulLeftInvariant] (hμ : μ (J : Set G) = 1) (a : G ⧸ J →₀ ℚ) (φ : G → ℂ)
    (hφ : ∀ g, ∀ k ∈ J, φ (g * k) = φ g) :
    ∫ g, ((a (g : G ⧸ J) : ℚ) : ℂ) * φ g ∂μ =
      ∑ q ∈ a.support, ((a q : ℚ) : ℂ) * φ q.out := by
  classical
  let S : G ⧸ J → Set G := fun q => {g | q.out⁻¹ * g ∈ J}
  have hS : ∀ q, MeasurableSet (S q) := fun q =>
    (hJ.preimage (continuous_const.mul continuous_id)).measurableSet
  have hSμ : ∀ q, μ (S q) = 1 := fun q => by
    rw [← hμ]
    exact measure_preimage_mul μ q.out⁻¹ J
  have hmem : ∀ q g, g ∈ S q ↔ (g : G ⧸ J) = q := fun q g => by
    change q.out⁻¹ * g ∈ J ↔ _
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    exact eq_comm
  have hfun : (fun g : G => ((a (g : G ⧸ J) : ℚ) : ℂ) * φ g) =
      fun g : G => ∑ q ∈ a.support, (S q).indicator (fun _ => ((a q : ℚ) : ℂ) * φ q.out) g := by
    funext g
    rw [Finset.sum_eq_single (g : G ⧸ J)]
    · rw [Set.indicator_of_mem ((hmem _ _).mpr rfl)]
      congr 1
      have hk : (g : G ⧸ J).out⁻¹ * g ∈ J := (hmem _ g).mpr rfl
      have := hφ (g : G ⧸ J).out _ hk
      rwa [mul_inv_cancel_left] at this
    · intro q _ hq
      exact Set.indicator_of_notMem (fun h => hq ((hmem q g).mp h).symm) _
    · intro hg
      rw [Finsupp.notMem_support_iff.mp hg]
      simp
  rw [hfun, integral_finsetSum]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_indicator (hS q), setIntegral_const, measureReal_def, hSμ, ENNReal.toReal_one,
      one_smul]
  · intro q _
    exact (integrableOn_const (by rw [hSμ]; exact ENNReal.one_ne_top)).integrable_indicator (hS q)

end Cosets

end Langlands.BaseChange
