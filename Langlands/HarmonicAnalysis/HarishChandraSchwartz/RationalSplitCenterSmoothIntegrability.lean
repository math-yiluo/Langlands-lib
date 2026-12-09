import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalOrbitFourierInversion

/-! # Integrability over the split centre of the inversion integrands of smooth functions -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open Langlands.AlgebraicGeometry.PointTopology Langlands.Plancherel
open Langlands.HarmonicAnalysis.TorusFourier
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.HarishChandraSchwartz

section Coset

variable {Z : Type*} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  [MeasurableSpace Z] [OpensMeasurableSpace Z] {Z₀ : Subgroup Z}

/-- **Integrability from summable coset values**: for `Z₀` open with `Z / Z₀` countable,
`ρ` left invariant with `ρ(Z₀) < ∞`, and `F` almost everywhere strongly measurable with
`‖F‖` right `Z₀`-invariant, absolute summability of the values `‖F(q̇)‖` at the coset
representatives gives integrability of `F`. -/
theorem integrable_of_summable_norm_cosetValues [MeasurableMul Z] [Countable (Z ⧸ Z₀)]
    {ρ : Measure Z} [ρ.IsMulLeftInvariant] (hZ₀ : IsOpen (Z₀ : Set Z))
    (hfin : ρ (Z₀ : Set Z) < ∞) {E : Type*} [NormedAddCommGroup E] {F : Z → E}
    (hmeas : AEStronglyMeasurable F ρ) (hF : ∀ z, ∀ b ∈ Z₀, ‖F (z * b)‖ = ‖F z‖)
    (hs : Summable fun q : Z ⧸ Z₀ => ‖cosetValues Z₀ F q‖) : Integrable F ρ := by
  have : DiscreteTopology (Z ⧸ Z₀) := QuotientGroup.discreteTopology hZ₀
  let s : Z ⧸ Z₀ → Set Z := fun q => QuotientGroup.mk ⁻¹' {q}
  have hsm : ∀ q, MeasurableSet (s q) := fun q =>
    ((isOpen_discrete {q}).preimage QuotientGroup.continuous_mk).measurableSet
  have hU : (⋃ q, s q) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨QuotientGroup.mk z, rfl⟩
  have hμs : ∀ q, ρ (s q) = ρ (Z₀ : Set Z) := fun q => by
    rw [show s q = QuotientGroup.mk ⁻¹' {q} from rfl, preimage_mk_singleton,
      measure_preimage_mul]
  have hval : ∀ q, ∀ z ∈ s q, ‖F z‖ = ‖cosetValues Z₀ F q‖ := by
    intro q z hz
    have hz' : (QuotientGroup.mk z : Z ⧸ Z₀) = q := hz
    have hmem : q.out⁻¹ * z ∈ Z₀ := by
      rw [← hz']
      exact QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk z : Z ⧸ Z₀))
    rw [cosetValues, ← hF q.out _ hmem, mul_inv_cancel_left]
  rw [← integrable_norm_iff hmeas, ← integrableOn_univ, ← hU]
  refine integrableOn_iUnion_of_summable_integral_norm (fun q => ?_) ?_
  · refine (integrableOn_const (C := ‖cosetValues Z₀ F q‖)
      (by rw [hμs]; exact hfin.ne)).congr_fun (fun z hz => (hval q z hz).symm) (hsm q)
  · refine (hs.mul_left (ρ (Z₀ : Set Z)).toReal).congr fun q => ?_
    have hc : ∫ z in s q, ‖‖F z‖‖ ∂ρ = ∫ _ in s q, ‖cosetValues Z₀ F q‖ ∂ρ := by
      refine setIntegral_congr_fun (hsm q) fun z hz => ?_
      rw [norm_norm, hval q z hz]
    rw [hc, setIntegral_const, measureReal_def, hμs, smul_eq_mul]

end Coset

universe u uV

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]

local instance instRationalSplitCenterSmoothIntegrability1 :
    TopologicalSpace (GroupScheme.rationalPoints G) :=
  rationalPointTopology F G.X
local instance instRationalSplitCenterSmoothIntegrability2 :
    NonarchimedeanGroup (GroupScheme.rationalPoints G) :=
  rationalPoints_nonarchimedeanGroup G

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
  (s : T.toGrp ⟶ G) (hs : GroupScheme.IsCentral s)
  (hindex : (RenardCartan.splitValuationImage s).FiniteIndex)

/-- **Integrability over `A_G` for smooth functions on `Im X(G)`**: if `f` pulled back to the
canonical torus coordinates is smooth, `c` and `η` are continuous unitary characters of
`A_G = s(T(F))` and `ν` is a left invariant measure on `A_G` with `ν(A_G ∩ G¹) < ∞`, then the
inversion integrand `a ↦ η(a⁻¹) ∫_{Im X(G)} f(χ) χ(a) c(a) dχ` is integrable. Its norm at `a` is
the norm of the Fourier coefficient of `f` at the valuation coordinates of `a`, and these
coefficients are absolutely summable. -/
theorem integrable_rationalSplitCenterInversionIntegrand
    (hG : GroupScheme.IsConnectedReductive G)
    [MeasurableSpace (GroupScheme.rationalPoints.map s).range]
    [BorelSpace (GroupScheme.rationalPoints.map s).range]
    (ν : Measure (GroupScheme.rationalPoints.map s).range) [ν.IsMulLeftInvariant]
    (hfin : ν (Subtype.val ⁻¹'
      (rationalCommonNormKernel G : Set (GroupScheme.rationalPoints G))) < ∞)
    (c eta : (GroupScheme.rationalPoints.map s).range →* Circle)
    (hc : Continuous c) (heta : Continuous eta)
    {f : unitaryUnramifiedCharacters (fun ψ => (rationalNormCharacters G ψ).toMul) → ℂ}
    (hf : IsSmoothFiniteTorusFunction (fun z =>
      f ((rationalCanonicalUnitaryUnramifiedCharacterCoordinates G hG).symm z))) :
    Integrable (rationalSplitCenterInversionIntegrand s hs hindex c eta f) ν := by
  classical
  set K := rationalCanonicalUnitaryUnramifiedCharacterCoordinates G hG
  have := compactSpace_rationalUnitaryUnramifiedCharacters G
  let n : GroupScheme.rationalPoints G → Fin (rationalImageRank G) → ℤ :=
    rationalValuationCoordinates G hG
  let N : (GroupScheme.rationalPoints.map s).range →*
      Multiplicative (Fin (rationalImageRank G) → ℤ) :=
    { toFun := fun a => Multiplicative.ofAdd (n a)
      map_one' := by
        show Multiplicative.ofAdd (rationalValuationCoordinates G hG 1) = 1
        rw [rationalValuationCoordinates_one, ofAdd_zero]
      map_mul' := fun a b => by
        show Multiplicative.ofAdd (rationalValuationCoordinates G hG (a * b)) = _
        rw [rationalValuationCoordinates_mul, ofAdd_add] }
  have hNker : ∀ a : (GroupScheme.rationalPoints.map s).range,
      N a = 1 ↔ (a : GroupScheme.rationalPoints G) ∈ rationalCommonNormKernel G :=
    fun a => ofAdd_eq_one.trans (rationalValuationCoordinates_eq_zero_iff hG a)
  let mu : Measure (Fin (rationalImageRank G) → Circle) :=
    Measure.map K (rationalUnitaryUnramifiedCharacterHaar s hs hindex)
  have : mu.IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map _ K
  have : IsFiniteMeasure (rationalUnitaryUnramifiedCharacterHaar s hs hindex) := inferInstance
  have : IsFiniteMeasure mu := Measure.isFiniteMeasure_map _ _
  let Fz : (Fin (rationalImageRank G) → Circle) → ℂ := fun z => f (K.symm z)
  have hchar : ∀ (χ : unitaryUnramifiedCharacters (fun ψ => (rationalNormCharacters G ψ).toMul))
      (g : GroupScheme.rationalPoints G), ((χ.val g : ℂˣ) : ℂ) = torusCharacter (n g) (K χ) := by
    intro χ g
    have h1 := rationalUnitaryUnramifiedCharacter_apply G hG (K χ) g
    rwa [ContinuousMulEquiv.symm_apply_apply] at h1
  have hcoeff : ∀ g : GroupScheme.rationalPoints G,
      ∫ χ, f χ * ((χ.val g : ℂˣ) : ℂ) ∂rationalUnitaryUnramifiedCharacterHaar s hs hindex =
        torusFourierCoeff mu Fz (n g) := by
    intro g
    have hmap : mu = Measure.map K.toHomeomorph.toMeasurableEquiv
        (rationalUnitaryUnramifiedCharacterHaar s hs hindex) := rfl
    rw [torusFourierCoeff, hmap, integral_map_equiv]
    congr 1
    funext χ
    rw [hchar χ g]
    show f χ * torusCharacter (n g) (K χ) = f (K.symm (K χ)) * torusCharacter (n g) (K χ)
    rw [ContinuousMulEquiv.symm_apply_apply]
  -- closed form of the integrand
  have hform : ∀ a : (GroupScheme.rationalPoints.map s).range,
      rationalSplitCenterInversionIntegrand s hs hindex c eta f a =
        ((eta a⁻¹ : Circle) : ℂ) * (torusFourierCoeff mu Fz (n a) * (c a : ℂ)) := by
    intro a
    have h1 : ∀ χ : unitaryUnramifiedCharacters (fun ψ => (rationalNormCharacters G ψ).toMul),
        f χ * (((χ.val (a : GroupScheme.rationalPoints G) : ℂˣ) : ℂ) * (c a : ℂ)) =
          f χ * ((χ.val (a : GroupScheme.rationalPoints G) : ℂˣ) : ℂ) * (c a : ℂ) :=
      fun χ => by ring
    simp only [rationalSplitCenterInversionIntegrand, h1]
    rw [integral_mul_const, hcoeff]
  have hnorm : ∀ a : (GroupScheme.rationalPoints.map s).range,
      ‖rationalSplitCenterInversionIntegrand s hs hindex c eta f a‖ =
        ‖torusFourierCoeff mu Fz (n a)‖ := by
    intro a
    rw [hform, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, mul_one]
  have hn0 : ∀ b ∈ N.ker, n b = 0 := fun b hb =>
    (rationalValuationCoordinates_eq_zero_iff hG b).mpr ((hNker b).mp (MonoidHom.mem_ker.mp hb))
  have hninv : ∀ a, ∀ b ∈ N.ker, n ((a * b : (GroupScheme.rationalPoints.map s).range) :
      GroupScheme.rationalPoints G) = n a := by
    intro a b hb
    show rationalValuationCoordinates G hG (a * b) = _
    rw [rationalValuationCoordinates_mul, show rationalValuationCoordinates G hG b = 0 from
      hn0 b hb, add_zero]
  have hker_set : (N.ker : Set (GroupScheme.rationalPoints.map s).range) =
      Subtype.val ⁻¹' (rationalCommonNormKernel G : Set (GroupScheme.rationalPoints G)) := by
    ext a
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage]
    exact hNker a
  have hopen : IsOpen (N.ker : Set (GroupScheme.rationalPoints.map s).range) := by
    rw [hker_set]
    exact (isOpen_rationalCommonNormKernel G).preimage continuous_subtype_val
  have : Countable ((GroupScheme.rationalPoints.map s).range ⧸ N.ker) :=
    (Multiplicative.toAdd.injective.comp (QuotientGroup.kerLift_injective N)).countable
  have : DiscreteTopology ((GroupScheme.rationalPoints.map s).range ⧸ N.ker) :=
    QuotientGroup.discreteTopology hopen
  -- the Fourier coefficient at `n(a)` is locally constant in `a`
  have hcoeffc : Continuous fun a : (GroupScheme.rationalPoints.map s).range =>
      torusFourierCoeff mu Fz (n a) := by
    have heq : (fun a : (GroupScheme.rationalPoints.map s).range =>
        torusFourierCoeff mu Fz (n a)) =
        (cosetValues N.ker (fun a : (GroupScheme.rationalPoints.map s).range =>
          torusFourierCoeff mu Fz (n a))) ∘ QuotientGroup.mk := by
      funext a
      exact (cosetValues_mk (Z₀ := N.ker)
        (F := fun a : (GroupScheme.rationalPoints.map s).range => torusFourierCoeff mu Fz (n a))
        (fun z b hb => congrArg (torusFourierCoeff mu Fz) (hninv z b hb)) a).symm
    rw [heq]
    exact continuous_of_discreteTopology.comp QuotientGroup.continuous_mk
  have hmeas : AEStronglyMeasurable (rationalSplitCenterInversionIntegrand s hs hindex c eta f)
      ν := by
    have heq : rationalSplitCenterInversionIntegrand s hs hindex c eta f =
        fun a => ((eta a⁻¹ : Circle) : ℂ) * (torusFourierCoeff mu Fz (n a) * (c a : ℂ)) :=
      funext hform
    rw [heq]
    exact (((continuous_subtype_val.comp heta).comp continuous_inv).mul
      (hcoeffc.mul (continuous_subtype_val.comp hc))).aestronglyMeasurable
  have hfin' : ν (N.ker : Set (GroupScheme.rationalPoints.map s).range) < ∞ := by
    rw [hker_set]
    exact hfin
  refine integrable_of_summable_norm_cosetValues hopen hfin' hmeas
    (fun a b hb => by rw [hnorm, hnorm, hninv a b hb]) ?_
  -- the valuation coordinates of the coset representatives are pairwise distinct
  have he : ∀ q : (GroupScheme.rationalPoints.map s).range ⧸ N.ker,
      n (q.out : (GroupScheme.rationalPoints.map s).range) =
        Multiplicative.toAdd (QuotientGroup.kerLift N q) := by
    intro q
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rw [QuotientGroup.kerLift_mk]
    rfl
  have hinj : Function.Injective fun q : (GroupScheme.rationalPoints.map s).range ⧸ N.ker =>
      n (q.out : (GroupScheme.rationalPoints.map s).range) := by
    intro q q' h
    refine QuotientGroup.kerLift_injective N (Multiplicative.toAdd.injective ?_)
    simp only at h
    rw [← he, ← he]
    exact h
  have hsum := summable_norm_torusFourierCoeff mu (f := Fz) hf
  refine (hsum.comp_injective hinj).congr fun q => ?_
  simp only [Function.comp_apply, cosetValues, hnorm]

/-- **Integrability over `A_G` of the orbit inversion integrand of a smooth function**: if `Φ`
is continuous on the orbit `O` of `ω₀`, its pullback to the canonical torus coordinates through
`χ ↦ χ ω₀` is smooth, the twist law `cc(χ ω₀) = χ|_{A_G} · c` holds for continuous unitary
characters `c` and `η` of `A_G`, and `ν` is left invariant with `ν(A_G ∩ G¹) < ∞`, then
`a ↦ η(a⁻¹) ∫_O Φ(ω) cc(ω)(a) dω` is integrable. -/
theorem integrable_rationalOrbitInversionIntegrand
    [MeasurableSpace (GroupScheme.rationalPoints G ⧸ (GroupScheme.rationalPoints.map s).range)]
    (mu : Measure (GroupScheme.rationalPoints G ⧸ (GroupScheme.rationalPoints.map s).range))
    (hG : GroupScheme.IsConnectedReductive G) :
    letI := (GroupScheme.rationalPoints.map s).range.normal_of_le_center hs.range_le_center
    ∀ [Measure.IsHaarMeasure mu]
      (omega : DiscreteSeriesClass.{u, uV}
        (GroupScheme.rationalPoints.map s).range hs.range_le_center mu)
      [MeasurableSpace (GroupScheme.rationalPoints.map s).range]
      [BorelSpace (GroupScheme.rationalPoints.map s).range]
      (ν : Measure (GroupScheme.rationalPoints.map s).range) [ν.IsMulLeftInvariant],
      ν (Subtype.val ⁻¹'
        (rationalCommonNormKernel G : Set (GroupScheme.rationalPoints G))) < ∞ →
      ∀ (cc : discreteSeriesOrbit (GroupScheme.rationalPoints.map s).range hs.range_le_center mu
        (fun psi => (rationalNormCharacters G psi).toMul) omega →
          (GroupScheme.rationalPoints.map s).range →* Circle)
      (c eta : (GroupScheme.rationalPoints.map s).range →* Circle),
      Continuous c → Continuous eta →
      (∀ χ a, ((cc (discreteSeriesOrbitMap (GroupScheme.rationalPoints.map s).range
          hs.range_le_center mu (fun psi => (rationalNormCharacters G psi).toMul) omega χ) a :
            Circle) : ℂ) = ((χ.val (a : GroupScheme.rationalPoints G) : ℂˣ) : ℂ) * (c a : ℂ)) →
      ∀ {Φ : discreteSeriesOrbit (GroupScheme.rationalPoints.map s).range hs.range_le_center mu
        (fun psi => (rationalNormCharacters G psi).toMul) omega → ℂ}, Continuous Φ →
      IsSmoothFiniteTorusFunction (fun z => Φ (discreteSeriesOrbitMap
        (GroupScheme.rationalPoints.map s).range hs.range_le_center mu
        (fun psi => (rationalNormCharacters G psi).toMul) omega
        ((rationalCanonicalUnitaryUnramifiedCharacterCoordinates G hG).symm z))) →
      Integrable (rationalOrbitInversionIntegrand s hs mu hindex omega cc eta Φ) ν := by
  let := (GroupScheme.rationalPoints.map s).range.normal_of_le_center hs.range_le_center
  intro _ omega _ _ ν _ hfin cc c eta hc heta hcc Φ hΦ hsmooth
  have hfun := rationalOrbitInversionIntegrand_eq s hs mu hindex hG omega cc c eta hcc hΦ
  have hint := (integrable_rationalSplitCenterInversionIntegrand s hs hindex hG ν hfin c eta hc
    heta (f := fun χ => Φ (discreteSeriesOrbitMap (GroupScheme.rationalPoints.map s).range
      hs.range_le_center mu (fun psi => (rationalNormCharacters G psi).toMul) omega χ))
    hsmooth).const_mul (Nat.card (discreteSeriesStabilizer
      (GroupScheme.rationalPoints.map s).range hs.range_le_center mu
      (fun psi => (rationalNormCharacters G psi).toMul) omega) : ℂ)⁻¹
  exact hint.congr (ae_of_all _ fun a => (hfun a).symm)

end Langlands.HarishChandraSchwartz
