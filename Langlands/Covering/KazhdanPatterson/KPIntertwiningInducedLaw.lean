import Langlands.Covering.KazhdanPatterson.KPMetaplecticForms
import Langlands.Covering.GenuineBorelFlatTorusLaw
import Langlands.Covering.KazhdanPatterson.KPEisensteinSeries

/-!
# The induced law of the Kazhdan–Patterson intertwining integrals

For a flat family `F` through a section `f ∈ 𝓕₀(ω)` of Kazhdan and Patterson (§II.1) and a
permutation `w`, this module shows that the height-normalized intertwining integral
`g ↦ I_w (F ν) g / ∏ᵢ ‖tᵢ‖^{(wν)ᵢ}` (`t` an Iwasawa diagonal of the image of `g`) satisfies the
left transformation law of `𝓕₀(ω₁)` for the conjugate character `ω₁ = ʷω` and is left invariant
under the rational diagonal torus, for every `ν ∈ ℂʳ`. Consequently it lies in `𝓕₀(ω₁)` as soon as
it is continuous, smooth in the archimedean directions and of finite level.
-/
noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Covering.GenuineAutomorphic
open scoped NNReal

universe u v w

namespace Langlands.Covering.GenuineAutomorphic

section RationalTorus

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

/-- The height character is trivial on principal ideles (product formula). -/
theorem borelHeightCharacter_diagonalUnits (ν : Fin r → ℂ) (d : Fin r → Kˣ) :
    borelHeightCharacter ν (fun k => diagonalUnits K (d k)) = 1 := by
  simp [borelHeightCharacter, IdeleAbsoluteValue.full_diagonalUnits]

variable {E : Type v} [Group E] {p : E →* AdelicGL K r} [TopologicalSpace E]
  {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s)

include U in
/-- Every member of the flat family through a function left invariant under `s(T(K))` is left
invariant under `s(T(K))`. -/
theorem IsFlatBorelFamily.apply_mem_rationalTorusInvariantFunctions {f : E → ℂ}
    {F : (Fin r → ℂ) → E → ℂ} (hF : IsFlatBorelFamily p f F)
    (hf : f ∈ rationalTorusInvariantFunctions s) (ν : Fin r → ℂ) :
    F ν ∈ rationalTorusInvariantFunctions s := by
  intro d e
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p e)
  have hd : IsBorelIwasawaDiagonal
      (p (s (GroupScheme.GeneralLinear.diagonalMatrixUnits K d) * e))
      ((fun k => diagonalUnits K (d k)) * t) := by
    rw [map_mul, U.map_rational, Langlands.KazhdanPatterson.rational_diagonalMatrixUnits]
    exact ht.diagonal_mul _
  rw [hF ν _ _ hd, hF ν e t ht, borelHeightCharacter_mul, borelHeightCharacter_diagonalUnits,
    one_mul, hf d e]

include U in
/-- The flat family through a function left invariant under `s(T(K))` consists of functions left
invariant under `s(T(K))`. -/
theorem flatBorelFamily_mem_rationalTorusInvariantFunctions {G : E → ℂ}
    (hG : G ∈ rationalTorusInvariantFunctions s) (ν : Fin r → ℂ) :
    flatBorelFamily p G ν ∈ rationalTorusInvariantFunctions s :=
  (isFlatBorelFamily_flatBorelFamily p G).apply_mem_rationalTorusInvariantFunctions U hG ν

section Intertwining

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩

/-- **Rational torus invariance of the intertwining integrals.** If `f` is left invariant under
the image `s(T(K))` of the rational diagonal torus, so is `I_w f`: for `t ∈ T(K)`, the
substitution `n ↦ t⁻¹ n t` on `N_w(𝔸_K)` has Jacobian `∏ |tᵢ / tⱼ| = 1` by the product formula, and
`P_w⁻¹ t P_w` is again in `T(K)`. No integrability is assumed. -/
theorem borelIntertwiningIntegral_mem_rationalTorusInvariantFunctions {n : ℕ} (hn : 0 < n)
    (hcent : p.ker ≤ Subgroup.center E) (hpow : ∀ z ∈ p.ker, z ^ n = 1)
    (l : upperUnipotent r (Adeles K) →* E) (hl : IsCompatibleBorelLift U l)
    (μ : Measure (Adeles K)) [SigmaFinite μ] [μ.IsAddHaarMeasure]
    (w : Equiv.Perm (Fin r)) {f : E → ℂ} (hf : f ∈ rationalTorusInvariantFunctions s) :
    borelIntertwiningIntegral U μ w f ∈ rationalTorusInvariantFunctions s := by
  intro d g
  have hm : p (s (GroupScheme.GeneralLinear.diagonalMatrixUnits K d)) =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)
        (fun k => diagonalUnits K (d k)) := by
    rw [U.map_rational, Langlands.KazhdanPatterson.rational_diagonalMatrixUnits]
  have hf' : ∀ e, f ((s (GroupScheme.GeneralLinear.permGL K w))⁻¹ *
      s (GroupScheme.GeneralLinear.diagonalMatrixUnits K d) *
        s (GroupScheme.GeneralLinear.permGL K w) * e) = 1 * f e := by
    intro e
    rw [← map_inv, ← map_mul, ← map_mul, permGL_inv_mul_diagonalMatrixUnits_mul, one_mul,
      hf (d ∘ w) e]
  rw [borelIntertwiningIntegral_diagonal_mul U hn hcent hpow l hl μ w f _ _ hm 1 hf' g]
  simp [IdeleAbsoluteValue.full_diagonalUnits]

end Intertwining

end RationalTorus

end Langlands.Covering.GenuineAutomorphic

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction

section Torus

variable (K : Type u) [Field K] [NumberField K] (r n : ℕ) (c : ℤ)

/-- The image `H_{n,𝔸} Z_𝔸` of `H̃_{n,𝔸} Z̃_𝔸` consists of diagonal matrices. -/
theorem kpPowerCenterImage_le_range :
    kpPowerCenterImage K r n c ≤
      (GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)).range :=
  Subgroup.map_le_range _ _

end Torus

section General

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)

/-- `H̃_{n,𝔸} Z̃_𝔸` lies over the adelic diagonal torus. -/
theorem kpPowerCenterPreimage_le_borelTorusPreimage :
    kpPowerCenterPreimage D c ≤ borelTorusPreimage (kpNumberFieldAdelicProjection D) :=
  Subgroup.comap_mono (kpPowerCenterImage_le_range K r n c)

private theorem ker_le_center :
    (kpNumberFieldAdelicProjection D).ker ≤ Subgroup.center D.cocycle.Extension :=
  fun z hz => Subgroup.mem_center_iff.mpr fun y =>
    (kpNumberFieldAdelicProjection_ker_commute D z hz y).symm

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- The height-normalized intertwining integral `g ↦ I_w G g / ∏ᵢ ‖tᵢ‖^{(wν)ᵢ}` on the
Kazhdan–Patterson cover, with `(wν)ᵢ = ν_{w⁻¹ i}` and `t` the diagonal of an Iwasawa factorization
of the image of `g` in `GL_r(𝔸_K)`: the flat family through `I_w G` at `-wν`. For `G = F ν`, `F` the
flat family through a section `f`, this is the normalization of the intertwining integral in
`KPEisensteinContinuationProperties` (`borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining`). -/
def kpNormalizedIntertwining (w : Equiv.Perm (Fin r)) (G : D.cocycle.Extension → ℂ)
    (ν : Fin r → ℂ) : D.cocycle.Extension → ℂ :=
  letI := D.adelicTopology
  flatBorelFamily (kpNumberFieldAdelicProjection D)
    (borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ w G)
    (-fun i => ν (w⁻¹ i))

/-- `I_w G g = ∏ᵢ ‖tᵢ‖^{(wν)ᵢ} · kpNormalizedIntertwining w G ν g` for every Iwasawa diagonal `t`
of the image of `g`. -/
theorem borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining (w : Equiv.Perm (Fin r))
    (G : D.cocycle.Extension → ℂ) (ν : Fin r → ℂ) {g : D.cocycle.Extension}
    {t : Fin r → Ideles K} (ht : IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t) :
    letI := D.adelicTopology
    borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ w G g =
      borelHeightCharacter (fun i => ν (w⁻¹ i)) t *
        kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w G ν g :=
  eq_borelHeightCharacter_mul_flatBorelFamily_neg _ _ ht

/-- **The law of the normalized Kazhdan–Patterson intertwining integrals.** Let `ω₁ = ʷω` be the
conjugate of `ω` by `σ(P_w)`, `f ∈ 𝓕₀(ω)`, `F` the flat family through `f`, and `μ` a Haar
measure on `𝔸_K` of covolume one. For every `ν ∈ ℂʳ`, the function
`kpNormalizedIntertwining w (F ν) ν`, that is `g ↦ I_w (F ν) g / ∏ᵢ ‖tᵢ‖^{(wν)ᵢ}`, satisfies the
left transformation law of `𝓕₀(ω₁)` and is left invariant under the rational diagonal torus. No
integrability is assumed. -/
theorem isBorelInducedLaw_kpNormalizedIntertwining (hμ : IsCovolumeOneAdeleHaar μ)
    (w : Equiv.Perm (Fin r)) {ω ω₁ : kpPowerCenterPreimage D c →* ℂˣ}
    (hω : IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K w)) ω ω₁)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    {F : (Fin r → ℂ) → D.cocycle.Extension → ℂ}
    (hF : IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F) (ν : Fin r → ℂ) :
    letI := D.adelicTopology
    IsBorelInducedLaw (kpNumberFieldAdelicProjection D)
        (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (kpPowerCenterPreimage D c)
        (kpPowerCenterPreimage_le_borelPreimage D c) ω₁
        (kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F ν) ν) ∧
      kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F ν) ν ∈
        rationalTorusInvariantFunctions σ := by
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel _
  have : BorelSpace (Adeles K) := ⟨rfl⟩
  have : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
  have : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
  have := hμ.1
  set U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  have hn : 0 < n := Nat.pos_of_neZero n
  have hcent := ker_le_center D
  have hpow : ∀ z ∈ (kpNumberFieldAdelicProjection D).ker, z ^ n = 1 :=
    fun z hz => kpNumberFieldAdelicProjection_ker_pow D hA z hz
  have hsurj := kpNumberFieldAdelicProjection_surjective D
  have hl : IsCompatibleBorelLift U (borelUnipotentSplitting hcent hpow hn hsurj).val :=
    isCompatibleBorelLift_splitting U hn hcent hpow hsurj
  obtain ⟨⟨-, -, -, hlaw⟩, hrat⟩ := hf
  refine ⟨isBorelInducedLaw_flatBorelFamily_borelIntertwiningIntegral U hn hcent hpow _ hl μ
    (kpPowerCenterPreimage_le_borelPreimage D c) (kpPowerCenterPreimage_le_borelTorusPreimage D c)
    w hω hlaw hF ν, ?_⟩
  exact flatBorelFamily_mem_rationalTorusInvariantFunctions U
    (borelIntertwiningIntegral_mem_rationalTorusInvariantFunctions U hn hcent hpow _ hl μ w
      (hF.apply_mem_rationalTorusInvariantFunctions U hrat ν)) _

/-- **Reduction of `I_w : 𝓕₀(ω) → 𝓕₀(ʷω)` to regularity.** Under the hypotheses of
`isBorelInducedLaw_kpNormalizedIntertwining`, the function `kpNormalizedIntertwining w (F ν) ν`
lies in `𝓕₀(ω₁)` as soon as it is continuous, smooth in the archimedean directions and of finite
level. -/
theorem kpNormalizedIntertwining_mem_kpEisensteinSections (hμ : IsCovolumeOneAdeleHaar μ)
    (w : Equiv.Perm (Fin r)) {ω ω₁ : kpPowerCenterPreimage D c →* ℂˣ}
    (hω : IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K w)) ω ω₁)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    {F : (Fin r → ℂ) → D.cocycle.Extension → ℂ}
    (hF : IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F) (ν : Fin r → ℂ)
    (hcont : letI := D.adelicTopology
      Continuous (kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F ν) ν))
    (hsmooth : letI := D.adelicTopology
      IsArchimedeanSmooth (kpNumberFieldAdelicProjection D)
        (kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F ν) ν))
    (hlevel : letI := D.adelicTopology
      HasFiniteLevel (kpNumberFieldAdelicProjection D)
        (kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F ν) ν)) :
    kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F ν) ν ∈
      kpEisensteinSections D c σ hOpen hπ hA hσ ω₁ := by
  obtain ⟨hlaw, hrat⟩ :=
    isBorelInducedLaw_kpNormalizedIntertwining D c hOpen hπ hA σ hσ μ hμ w hω hf hF ν
  exact ⟨⟨hcont, hsmooth, hlevel, hlaw⟩, hrat⟩

end General

end Langlands.KazhdanPatterson
