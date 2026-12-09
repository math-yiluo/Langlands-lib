import Langlands.Covering.KazhdanPatterson.KPNumberFieldFiniteTopologies
import Langlands.Covering.KazhdanPatterson.KPNumberFieldTameSplittings
import Langlands.Covering.KazhdanPatterson.KPLocalIntegralSplittingProof
import Langlands.Covering.KazhdanPatterson.TameIntegralSectionUniqueness

/-! # Normalization of the tame finite-place splitting -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open IsDedekindDomain NumberField KTheory ValuativeRel
open GlobalClassFieldTheory.Reciprocity
open Matrix (SpecialLinearGroup)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection projection_surjective sectionMap)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

section Coefficients

variable {F A B : Type u} [Field F] [CommGroup A] [CommGroup B] {r : ℕ}
  (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
  (ρ : (typeASteinbergProjection r F).ker →* A)
  {J : Subgroup (SpecialLinearGroup (Fin (r + 1)) F)}
  (s : J →* (steinbergPushoutCocycle hc ρ).Extension)
  (H : Fˣ →* Fˣ →* A) (c : ℤ) (φ : A ≃* B) (H' : Fˣ →* Fˣ →* B)
  (hH : ∀ a b, H' a b = φ (H a b)) (n : ℕ) (hn : (n : F) ≠ 0) (hB : ∀ b : B, b ^ n = 1)

/-- In the pushout coordinates with coefficients in `B`, the image of the section on the level
has the coefficient of the supplied special-linear splitting, transported by `φ`. -/
theorem kpSteinbergLevelCoverEquiv_sectionMap_of_mem
    (g : GeneralLinear r F) (hg : determinantEmbedding g ∈ J) :
    steinbergKPCocycle_equiv hc (φ.toMonoidHom.comp ρ) n hn hB H' c
      (kpSteinbergLevelCoverEquiv hc ρ s H c φ H' hH n hn hB
        (sectionMap (kpPullbackCocycle ((steinbergPushoutCocycle hc ρ).levelNormalizedCocycle s)
          H c) g)) = ⟨φ (s ⟨determinantEmbedding g, hg⟩).left, g⟩ := by
  rw [kpSteinbergLevelCoverEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  apply NormalizedTwoCocycle.Extension.ext
  · change φ 1 * φ ((steinbergPushoutCocycle hc ρ).levelCochain s (determinantEmbedding g)) = _
    rw [map_one, one_mul]
    exact congrArg φ
      ((steinbergPushoutCocycle hc ρ).levelCochain_of_mem s ⟨determinantEmbedding g, hg⟩)
  · rfl

end Coefficients

namespace WeilHilbertSymbol

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (v : HeightOneSpectrum (𝓞 K))
  (hv : (.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)

set_option quotPrecheck false in
local notation "Fᵥ" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "Dᵥ" => kpFiniteTameSplitData hζ c hc ρ hJ s hs v hv
local notation "σᵥ" => kpFinitePlaceLocalCocycle hζ v c hc ρ

/-- The transported level lift at a tame finite place is the normalized integral splitting
in the local Kazhdan–Patterson coordinates when the kernel characters have the prescribed
values on the Steinberg defects and `r ≥ 2`. -/
def KPFiniteTameNormalizationStatement : Prop :=
    (∀ (w : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1))
      (a b : (placeCompletion K w)ˣ),
      ρ w (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ w a b)⁻¹) →
    2 ≤ r →
    IsKPNormalizedIntegralSplitData (F := Fᵥ) (r := r) (n := n)
      σᵥ Dᵥ (kpFinitePlace_natCast_ne_zero v)

set_option maxHeartbeats 350000 in
theorem isKPNormalizedIntegralSplitData_kpFiniteTameSplitData :
    KPFiniteTameNormalizationStatement hζ c hc ρ hJ s hs v hv := by
  intro hcoeff hr
  let D := Dᵥ
  let σ := σᵥ
  let ψ := kpFinitePlaceKernelCharacter hζ v ρ
  let H := kpFinitePlaceHilbertPairing hζ v
  let hn := kpFinitePlace_natCast_ne_zero (n := n) v
  let hA := kpFinitePlace_rootsOfUnity_pow (n := n) v
  let σP := steinbergPushoutCocycle (F := Fᵥ) (hc (.inl v)) ψ
  let E := steinbergKPCocycle_equiv (F := Fᵥ) (hc (.inl v)) ψ n hn hA H c
  let O := (valuation Fᵥ).integer
  have hO : kpNumberFieldIntegralRings (.inl v) = O :=
    Subring.ext (mem_kpNumberFieldIntegralRings_iff v)
  have hbase : D.base.toSubgroup = GeneralLinearGroup.integralSubgroup (Fin r) O :=
    congrArg (GeneralLinearGroup.integralSubgroup (Fin r)) hO
  let Jv : Subgroup (SpecialLinearGroup (Fin (r + 1)) Fᵥ) := J (.inl v)
  let sv : Jv →* (steinbergPushoutCocycle (F := Fᵥ) (hc (.inl v)) (ρ (.inl v))).Extension :=
    s (.inl v)
  have hJ' : integralSpecialLinear (r + 1) O ≤ Jv := by
    change _ ≤ J (.inl v)
    rw [hJ (.inl v) hv, hO]
    exact le_rfl
  have htame : (n : 𝓀[Fᵥ]) ≠ 0 := natCast_residue_finitePlaceCompletion_ne_zero v hv
  have hnInv : (n : Fᵥ)⁻¹ ∈ O := by
    have hunit : IsUnit (n : O) := (IsLocalRing.residue_ne_zero_iff_isUnit (n : O)).mp (by
      rw [map_natCast]
      exact htame)
    obtain ⟨unit, hunit⟩ := hunit
    have hval : ((unit : O) : Fᵥ) = (n : Fᵥ) :=
      (congrArg (fun x : O => (x : Fᵥ)) hunit).trans (map_natCast O.subtype n)
    have hinv : (((unit⁻¹ : Oˣ) : O) : Fᵥ) = (n : Fᵥ)⁻¹ := by
      change ((Units.map O.subtype.toMonoidHom unit⁻¹ : Fᵥˣ) : Fᵥ) = _
      rw [map_inv, Units.val_inv_eq_inv_val]
      exact congrArg Inv.inv hval
    rw [← hinv]
    exact (↑(unit⁻¹ : Oˣ) : O).property
  have hq : Function.Surjective (projection σP) := projection_surjective σP
  have hcentral := σP.ker_projection_le_center
  have hpow := σP.ker_projection_pow n hA
  have hψ (α : TypeARoot (r + 1)) (a b : Fᵥˣ) :
      ψ (typeASteinbergDefect α a b) = H⁻¹ a b :=
    kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff α a b
  have hH (a : Fᵥˣ) (ha : a ∈ O.toSubmonoid.units)
      (b : Fᵥˣ) (hb : b ∈ O.toSubmonoid.units) : H a b = 1 := by
    change kpFinitePlaceHilbertPairing hζ v a b = 1
    rw [kpNumberFieldPlacePairing_finite hζ v a b]
    refine (congrArg (kpFinitePlaceCoefficientEquiv hζ v)
      (kpNumberFieldPlacePairing_apply hζ (.inl v) a b)).trans ?_
    change kpFinitePlaceCoefficientEquiv hζ v (finitePlaceSteinbergSymbol v hζ b a) = 1
    rw [finitePlaceSteinbergSymbol_units v hζ hv
      (mem_finitePlaceUnits_of_valuation_eq_one v (valuation_eq_one_of_mem_integer_units hb))
      (mem_finitePlaceUnits_of_valuation_eq_one v (valuation_eq_one_of_mem_integer_units ha)),
      map_one]
  have hT : HasTrivialCorootDefectsOn n hq hn hcentral hpow (tameIwahoriLevel Fᵥ).V := by
    intro i j hij a ha b hb
    have hab : H⁻¹ a b = 1 := by
      change (H a b)⁻¹ = 1
      rw [hH a ha b hb, inv_one]
    exact steinbergPushout_rootCorootPowerDefect_eq_one_of_symbol (F := Fᵥ) (hc (.inl v)) ψ n hn hA
      H⁻¹ hψ hij hab
  have hP : ∀ (k : Fin r), ∀ u ∈ (tameIwahoriLevel Fᵥ).V,
      (u : Fᵥ) - 1 ∈ (tameIwahoriLevel Fᵥ).𝔞 → ∀ b : Fᵥˣ,
      rootCorootPowerDefect n hq hn hcentral hpow (Fin.castSucc_lt_succ (i := k)).ne u b = 1 :=
    fun _ _ hu hu1 b => steinbergPushout_rootCorootPowerDefect_eq_one (F := Fᵥ)
      (hc (.inl v)) ψ n hn hA H⁻¹ hψ _ (mem_powers_of_principalLevel_one htame hu hu1) b
  let canonical := tameIntegralSection n hq hn hcentral hpow hT hP hr
  let coefficientMap : NormalizedTwoCocycle.MapData (steinbergPushoutCocycle (F := Fᵥ)
      (hc (.inl v)) (ρ (.inl v))) σP (kpFinitePlaceCoefficientEquiv hζ v).toMonoidHom
      (MonoidHom.id (SpecialLinearGroup (Fin (r + 1)) Fᵥ)) := {
    cochain _ := 1
    equivariant _ _ := rfl
    compatible g h := by
      change (kpFinitePlaceCoefficientEquiv hζ v) ((steinbergPushoutCocycle (F := Fᵥ)
        (hc (.inl v)) (ρ (.inl v))) (g, h)) * 1 = (1 * 1) * σP (g, h)
      simp only [mul_one, one_mul]
      rfl }
  let integralInclusion : integralSpecialLinear (r + 1) O →* Jv := Subgroup.inclusion hJ'
  let transported := coefficientMap.toMonoidHom.comp (sv.comp integralInclusion)
  have htrans (a : integralSpecialLinear (r + 1) O) :
      projection σP (transported a) = a.val := hs (.inl v) (integralInclusion a)
  have heq : transported = canonical :=
    tameIntegralSection_eq_of_splitting (projection σP) n hn hnInv hcentral hpow
      transported canonical htrans
      (tameIntegralSection_projects n hq hn hcentral hpow hT hP hr)
  let toIntegralSL (k : D.base) : integralSpecialLinear (r + 1) O :=
    ⟨determinantEmbedding k.val, determinantEmbedding_mem_integral _
      (show k.val ∈ GeneralLinearGroup.integralSubgroup (Fin r) O from hbase ▸ k.property)⟩
  have hLift (k : D.base) : E (D.lift k) = ⟨(canonical (toIntegralSL k)).left, k.val⟩ := by
    let a := integralInclusion (toIntegralSL k)
    have he := kpSteinbergLevelCoverEquiv_sectionMap_of_mem (F := Fᵥ) (hc (.inl v)) (ρ (.inl v))
      (s (.inl v)) (kpNumberFieldPlacePairing hζ (.inl v)) c (kpFinitePlaceCoefficientEquiv hζ v)
      H (kpNumberFieldPlacePairing_finite hζ v) n hn hA k.val a.property
    refine he.trans (NormalizedTwoCocycle.Extension.ext ?_ rfl)
    rw [← heq]
    change (kpFinitePlaceCoefficientEquiv hζ v) (s (.inl v) a).left =
      (kpFinitePlaceCoefficientEquiv hζ v) (s (.inl v) a).left * 1
    rw [mul_one]
  have hMonomial (k : D.base) (hk : IsSpecialLinearMonomial (determinantEmbedding k.val)) :
      D.lift k = sectionMap σ k.val := by
    apply E.injective
    rw [hLift]
    apply NormalizedTwoCocycle.Extension.ext
    · have hSection := steinbergKPCocycle_equiv_left (F := Fᵥ) (hc (.inl v)) ψ n hn hA H c
        (sectionMap σ k.val)
      have hCanon := congrArg NormalizedTwoCocycle.Extension.left
        (tameIntegralSection_eq_sectionMap n hq hn hcentral hpow hT hP hr (toIntegralSL k) hk)
      refine Eq.trans ?_ hSection.symm
      change (canonical (toIntegralSL k)).left =
        1 * ((powerBruhatLiftData n hq hn hcentral hpow).sectionMap (determinantEmbedding k.val)).left
      rw [one_mul]
      exact hCanon
    · rfl
  refine ⟨hbase, ?_, ?_, ?_⟩
  · rintro k ⟨d, hd⟩
    apply hMonomial
    rw [hd, diagonalUnits_eq_monomialRepresentative]
    exact isSpecialLinearMonomial_determinantEmbedding 1 d
  · rintro k ⟨w, hw⟩
    apply hMonomial
    rw [hw, permutation_eq_monomialRepresentative]
    exact isSpecialLinearMonomial_determinantEmbedding w 1
  · intro k hk
    let U := (GeneralLinear.BlockShape.singletons r).unipotentSubgroup Fᵥ
    have hUpper : U ≤ (slUpperUnipotent (r + 1) Fᵥ).comap determinantEmbedding := by
      intro g hg
      change g ∈ (GeneralLinear.BlockShape.singletons r).unipotentSubgroup Fᵥ at hg
      rw [GeneralLinear.BlockShape.singletons_unipotentSubgroup] at hg
      exact determinantEmbedding_mem_upperUnipotent ⟨g, hg⟩
    have hTrivial (g h : U) : H (GeneralLinear.determinant g.val)
        (GeneralLinear.determinant h.val) = 1 := by
      have hg : g.val ∈ (GeneralLinear.BlockShape.singletons r).unipotentSubgroup Fᵥ := g.property
      rw [GeneralLinear.BlockShape.singletons_unipotentSubgroup] at hg
      rw [determinant_eq_one_of_mem_upperUnipotent hg, map_one, MonoidHom.one_apply]
    let upper := determinantTwistedPullbackSplitting σP determinantEmbedding H (c + 1) hUpper
      (splitUpperHom n hq hn hcentral hpow) (splitUpperHom_projects' n hq hn hcentral hpow) hTrivial
    let liftUpper : U →* σ.Extension := E.symm.toMonoidHom.comp upper.val
    have hUpperProjects (g : U) : projection σ (liftUpper g) = g.val :=
      (congrArg NormalizedTwoCocycle.Extension.right (E.apply_symm_apply (upper.val g))).trans
        (upper.property g)
    have hUniq := (blockUnipotentSplitting (GeneralLinear.BlockShape.singletons r) n hn
      (projection σ) (projection_surjective σ) σ.ker_projection_le_center
      (σ.ker_projection_pow n hA)).uniq ⟨liftUpper, hUpperProjects⟩
    have hUpperEq : upperUnipotentLift σ hn = liftUpper := (congrArg Subtype.val hUniq).symm
    let a : U := ⟨k.val, mem_singletons_unipotentSubgroup hk⟩
    show D.lift k ∈ (upperUnipotentLift σ hn).range
    refine ⟨a, ?_⟩
    rw [hUpperEq]
    apply E.injective
    change E (E.symm (upper.val a)) = E (D.lift k)
    refine (E.apply_symm_apply (upper.val a)).trans (Eq.trans ?_ (hLift k).symm)
    apply NormalizedTwoCocycle.Extension.ext
    · change (splitUpperHom n hq hn hcentral hpow
        ⟨determinantEmbedding k.val, hUpper a.property⟩).left = (canonical (toIntegralSL k)).left
      exact congrArg NormalizedTwoCocycle.Extension.left
        (tameIntegralSection_eq_splitUpperHom n hq hn hcentral hpow hT hP hr
          (toIntegralSL k) (hUpper a.property)).symm
    · rfl

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
