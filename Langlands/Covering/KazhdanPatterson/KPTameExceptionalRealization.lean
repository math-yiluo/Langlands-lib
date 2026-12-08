import Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleTameMatrix
import Langlands.Covering.KazhdanPatterson.KPRootPowerWeyl
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIrreducibilityReduction
import Langlands.Covering.KazhdanPatterson.TorusPreimageHeisenberg
import Langlands.Representation.CommutatorTwistModel
import Langlands.Representation.Twist.ContinuousCharacterProof
import Langlands.KTheory.HilbertNormResidueLocalLawsProof

/-! # A tame unit-symmetric realization of a central character -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection sectionMap)
open GaloisCohomology (UnitsModPow mem_unitsPow)
open GroupTheory (IsMaximalCommutative)
open scoped ValuativeRel

attribute [local instance] trivialCoefficientAction

universe u

section Hilbert

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]

/-- The left radical of the Hilbert symbol of order `n`, or of its inverse, is the subgroup of
`n`-th powers. -/
theorem hilbert_forall_eq_one_iff_exists_pow (hζ : (primitiveRoots n F).Nonempty)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) {H : Fˣ →* Fˣ →* rootsOfUnity n F}
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (a : Fˣ) : (∀ b, H a b = 1) ↔ ∃ w : Fˣ, w ^ n = a := by
  let s := KTheory.hilbertNormResiduePairing hζ
  have hrad (a : Fˣ) : (∀ b, s a b = 1) ↔ ∃ w : Fˣ, w ^ n = a := by
    constructor
    · intro ha
      let q := KTheory.pairingOnUnitPowerQuotient n s
      have hq : Function.Injective q := (KTheory.hilbertNormResidue_localLaws.{u} hζ).2.1
      have hqa : q (a : UnitsModPow F n) = 1 :=
        QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun b => ha b)
      exact mem_unitsPow.mp ((QuotientGroup.eq_one_iff a).mp ((map_eq_one_iff q hq).mp hqa))
    · rintro ⟨w, rfl⟩ b
      rw [map_pow, MonoidHom.pow_apply, hA]
  rcases hH with rfl | rfl
  · exact hrad a
  · simpa only [s, MonoidHom.inv_apply, inv_eq_one] using hrad a

/-- An integral unit has normalized absolute value one. -/
theorem residueNormalizedAbsoluteValue_eq_one_of_mem_unitGroup {x : Fˣ}
    (hx : x ∈ FML.unitGroup F) : LocalField.residueNormalizedAbsoluteValue F (x : F) = 1 := by
  have h1 : Langlands.Plancherel.fieldNormUnits F x = 1 := by
    rw [← MonoidHom.mem_ker, Langlands.Plancherel.fieldNormUnits_ker F]
    exact hx
  rw [← Langlands.Plancherel.fieldNormUnits_val F x, h1]
  rfl

end Hilbert

section PowerSection

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

/-- An exceptional central character has root power characters trivial on the integral
units. -/
theorem kpRootPowerCharacter_eq_one_of_exceptional
    {ω : Subgroup.center (leviPreimage (singletons (r + 1)) σ) →* ℂˣ}
    (hω : IsKPExceptionalCharacter σ H c hA hσ ω) (i j : Fin (r + 1)) {x : Fˣ}
    (hx : x ∈ FML.unitGroup F) : kpRootPowerCharacter σ H c n hA hσ ω i j x = 1 := by
  apply Units.ext
  rw [kpRootPowerCharacter_exceptional σ H c hA hσ ω hω i j, MonoidHom.zpow_apply,
    Units.val_zpow_eq_zpow_val, kpAbsoluteValueCharacter_apply,
    residueNormalizedAbsoluteValue_eq_one_of_mem_unitGroup hx, Complex.ofReal_one, one_zpow,
    Units.val_one]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- If every root power character of `ω` is trivial on the integral units, then the value of `ω`
at the power section of an integral diagonal `v` depends only on the product of the entries of
`v`. -/
theorem apply_kpTorusPowerSection_eq_mulSingle_prod
    {ω : Subgroup.center (leviPreimage (singletons (r + 1)) σ) →* ℂˣ}
    (hω : ∀ (i j : Fin (r + 1)) (x : Fˣ), x ∈ FML.unitGroup F →
      kpRootPowerCharacter σ H c n hA hσ ω i j x = 1)
    {v : Fin (r + 1) → Fˣ} (hv : ∀ i, v i ∈ FML.unitGroup F) :
    ω (kpTorusPowerSection σ H c n hA hσ v) =
      ω (kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle 0 (∏ i, v i))) := by
  let χ := ω.comp (kpTorusPowerSection σ H c n hA hσ)
  have hsingle : ∀ (i : Fin (r + 1)) (x : Fˣ), x ∈ FML.unitGroup F →
      χ (Pi.mulSingle i x) = χ (Pi.mulSingle 0 x) := by
    intro i x hx
    have h : (Pi.mulSingle i x : Fin (r + 1) → Fˣ) =
        Pi.mulSingle 0 x * kpRootDiagonal i 0 x := by
      have hd : kpRootDiagonal i 0 x =
          (Pi.mulSingle i x : Fin (r + 1) → Fˣ) * (Pi.mulSingle 0 x : Fin (r + 1) → Fˣ)⁻¹ := rfl
      rw [hd, mul_comm (Pi.mulSingle i x : Fin (r + 1) → Fˣ), mul_inv_cancel_left]
    rw [h, map_mul]
    have h2 : χ (kpRootDiagonal i 0 x) = 1 := hω i 0 x hx
    rw [h2, mul_one]
  change χ v = χ (Pi.mulSingle 0 (∏ i, v i))
  have hv' : v = ∏ i, Pi.mulSingle i (v i) := (Finset.univ_prod_mulSingle v).symm
  have hprod : (Pi.mulSingle 0 (∏ i, v i) : Fin (r + 1) → Fˣ) = ∏ i, Pi.mulSingle 0 (v i) :=
    map_prod (MonoidHom.mulSingle (fun _ : Fin (r + 1) => Fˣ) 0) v Finset.univ
  conv_lhs => rw [hv']
  rw [hprod, map_prod, map_prod]
  exact Finset.prod_congr rfl fun i _ => hsingle i (v i) (hv i)

variable (D₀ : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- Let the root power characters of `ω` be trivial on the integral units. Then `ω` is trivial on
the central elements of the lifted integral subgroup whose diagonal coordinates have product
one. Such an element has coordinates `t` in the radical of the torus commutator pairing with
`∏ tᵢ = 1`, so each `tᵢ` is an `n`-th power `vᵢⁿ` of an integral unit, and the element is the
power section of `v`; there `ω` only sees `∏ vᵢ`, an `n`-th root of unity. -/
theorem eq_one_of_mem_range_of_prod_eq_one [NeZero n]
    (hD₀ : IsKPNormalizedIntegralSplitData σ D₀ hn) (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ w : Fˣ, w ^ n = a)
    {ω : Subgroup.center (leviPreimage (singletons (r + 1)) σ) →* ℂˣ}
    (hω : ∀ (i j : Fin (r + 1)) (x : Fˣ), x ∈ FML.unitGroup F →
      kpRootPowerCharacter σ H c n hA hσ ω i j x = 1)
    (z : Subgroup.center (leviPreimage (singletons (r + 1)) σ))
    (hz : ((z : leviPreimage (singletons (r + 1)) σ) : σ.Extension) ∈ D₀.lift.range)
    (hdet : ∏ i, torusUnits σ (z : leviPreimage (singletons (r + 1)) σ) i = 1) : ω z = 1 := by
  have hn0 : n ≠ 0 := NeZero.ne n
  set t := torusUnits σ (z : leviPreimage (singletons (r + 1)) σ) with ht_def
  have htU : ∀ i, t i ∈ FML.unitGroup F := torusUnits_mem_unitGroup_of_mem_range σ D₀ hn hD₀ hz
  have htR : t ∈ torusRadical H c := (mem_center_leviPreimage_iff σ H c hσ _).mp z.property
  have hδ : diagonalDeterminant t ^ (2 * c + 1) = 1 := by
    rw [show diagonalDeterminant t = ∏ i, t i from rfl, hdet, one_zpow]
  have hcoord := (mem_torusRadical_iff_coordinate H hskew c t).mp htR
  choose w hw using fun i => (hrad _).mp (hcoord i)
  let v : Fin (r + 1) → Fˣ := fun i => (w i)⁻¹
  have hvt (i : Fin (r + 1)) : v i ^ n = t i := by
    simp only [v, inv_pow, hw i, hδ, one_div, inv_inv]
  have hvU (i : Fin (r + 1)) : v i ∈ FML.unitGroup F :=
    mem_unitGroup_of_pow_mem hn0 (by rw [hvt i]; exact htU i)
  have hvn : v ^ n = t := funext fun i => hvt i
  have hsec : (((kpTorusPowerSection σ H c n hA hσ v :
      Subgroup.center (leviPreimage (singletons (r + 1)) σ)) :
        leviPreimage (singletons (r + 1)) σ) : σ.Extension) ∈ D₀.lift.range := by
    rw [kpTorusPowerSection_apply_coe, hvn]
    exact sectionMap_diagonalUnits_mem_range σ D₀ hn hD₀ htU
  have hzv : z = kpTorusPowerSection σ H c n hA hσ v := by
    apply Subtype.ext
    apply Subtype.ext
    rw [← mul_inv_eq_one]
    refine eq_one_of_mem_range_of_projection_eq_one σ D₀
      (D₀.lift.range.mul_mem hz (D₀.lift.range.inv_mem hsec)) ?_
    rw [map_mul, map_inv, mul_inv_eq_one, kpTorusPowerSection_apply_coe, hvn,
      ← diagonalUnits_kpTorusCoordinates σ]
    exact (NormalizedTwoCocycle.Extension.projection_sectionMap σ _).symm
  rw [hzv, apply_kpTorusPowerSection_eq_mulSingle_prod H c hA hσ hω hvU]
  have hζn : (∏ i, v i) ^ n = 1 := by
    rw [← Finset.prod_pow]
    simp only [hvt]
    exact hdet
  have h1 : kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle 0 (∏ i, v i)) =
      kpTorusPowerSection σ H c n hA hσ 1 := by
    apply Subtype.ext
    apply Subtype.ext
    rw [kpTorusPowerSection_apply_coe, kpTorusPowerSection_apply_coe, ← Pi.mulSingle_pow, hζn,
      Pi.mulSingle_one, one_pow]
  rw [h1, map_one, map_one]

set_option maxHeartbeats 1000000 in
/-- Under the same hypotheses, the restriction of `ω` to the central elements of the lifted
integral subgroup is `η` of the product of the diagonal coordinates, for some character `η` of
`Fˣ`. -/
theorem exists_eq_apply_prod_of_mem_range [NeZero n]
    (hD₀ : IsKPNormalizedIntegralSplitData σ D₀ hn) (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ w : Fˣ, w ^ n = a)
    {ω : Subgroup.center (leviPreimage (singletons (r + 1)) σ) →* ℂˣ}
    (hω : ∀ (i j : Fin (r + 1)) (x : Fˣ), x ∈ FML.unitGroup F →
      kpRootPowerCharacter σ H c n hA hσ ω i j x = 1) :
    ∃ η : Fˣ →* ℂˣ, ∀ z : Subgroup.center (leviPreimage (singletons (r + 1)) σ),
      ((z : leviPreimage (singletons (r + 1)) σ) : σ.Extension) ∈ D₀.lift.range →
        ω z = η (∏ i, torusUnits σ (z : leviPreimage (singletons (r + 1)) σ) i) := by
  let M := leviPreimage (singletons (r + 1)) σ
  let N : Subgroup (Subgroup.center M) :=
    D₀.lift.range.comap (M.subtype.comp (Subgroup.center M).subtype)
  let f : Subgroup.center M →* Fˣ :=
    diagonalDeterminant.comp ((torusUnits σ).comp (Subgroup.center M).subtype)
  let g : N →* Fˣ := f.comp N.subtype
  have hle : g.ker ≤ (ω.comp N.subtype).ker := by
    intro x hx
    have hx' : ∏ i, torusUnits σ ((x : Subgroup.center M) : M) i = 1 := hx
    have hxr : (((x : Subgroup.center M) : M) : σ.Extension) ∈ D₀.lift.range := x.property
    exact eq_one_of_mem_range_of_prod_eq_one H c hA hσ D₀ hn hD₀ hskew hrad hω x.val hxr hx'
  let q : N ⧸ g.ker →* ℂˣ := QuotientGroup.lift g.ker (ω.comp N.subtype) hle
  let η₀ : g.range →* ℂˣ := q.comp (QuotientGroup.quotientKerEquivRange g).symm.toMonoidHom
  have hη₀ (x : N) : η₀ ⟨g x, x, rfl⟩ = ω x := by
    have h : (QuotientGroup.quotientKerEquivRange g).symm ⟨g x, x, rfl⟩ = (x : N ⧸ g.ker) := by
      rw [MulEquiv.symm_apply_eq]
      exact Subtype.ext rfl
    change q ((QuotientGroup.quotientKerEquivRange g).symm ⟨g x, x, rfl⟩) = ω x
    rw [h, QuotientGroup.lift_mk]
    rfl
  obtain ⟨η, hη, -⟩ := CommutatorTwistModel.exists_extend_character (E := ℂ) (⊥ : Subgroup Fˣ)
    g.range (fun a b => by
      rw [Subgroup.mem_bot, mul_right_comm a b a⁻¹, mul_inv_cancel, one_mul, mul_inv_cancel])
    η₀ (fun y hy => by
      have : y = 1 := Subtype.ext (Subgroup.mem_bot.mp hy)
      rw [this, map_one])
  refine ⟨η, fun z hz => ?_⟩
  have h := hη ⟨g ⟨z, hz⟩, ⟨z, hz⟩, rfl⟩
  rw [hη₀] at h
  have hg : g ⟨z, hz⟩ = ∏ i, torusUnits σ (z : M) i := rfl
  rw [← hg]
  exact h.symm

end PowerSection

section Realization

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} [NeZero n]
  {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- Every genuine principal series datum `P` whose root power characters are trivial on the
integral units (for instance an exceptional one) has the same central character as a tame,
unit-symmetric datum, in the spirit of the choice of `ω'` on the standard maximal isotropic
subgroup in Kazhdan–Patterson, Section I.3 (printed p. 77). The character of the latter on the tame inducing
subgroup restricts to the central character of `P` on the centre, and to `η(t₁ ⋯ t_{r+1})` on
the distinguished lifts of the integral diagonal matrices. -/
theorem KPPrincipalSeriesCharacter.exists_isTameUnitSymmetric_centralCharacter
    (hζ : (primitiveRoots n F).Nonempty) {H : Fˣ →* Fˣ →* rootsOfUnity n F}
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hn : (n : F) ≠ 0) (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    {D₀ : LocalSplitData (projection σ)} (hD₀ : IsKPNormalizedIntegralSplitData σ D₀ hn)
    (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (P : KPPrincipalSeriesCharacter σ D ε)
    (hω : ∀ (i j : Fin (r + 1)) (x : Fˣ), x ∈ FML.unitGroup F →
      kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i j x = 1) :
    ∃ P₀ : KPPrincipalSeriesCharacter σ D ε,
      P₀.centralCharacter = P.centralCharacter ∧ P₀.IsTameUnitSymmetric c := by
  have hskew : ∀ a b, H b a = (H a b)⁻¹ := hilbert_swap hζ hH
  have hrad := hilbert_forall_eq_one_iff_exists_pow hζ hA hH
  have hmax : IsMaximalCommutative (kpTameInducingSubgroup σ c) :=
    isMaximalCommutative_kpTameInducingSubgroup σ H c hσ hζ hH
      (natCast_residue_ne_zero_of_abs_eq_one hn hn1)
  let ω := P.centralCharacter
  obtain ⟨η, hη⟩ := exists_eq_apply_prod_of_mem_range H c hA hσ D₀ hn hD₀ hskew hrad hω
  let M := leviPreimage (singletons (r + 1)) σ
  let Ω := kpTameInducingSubgroup σ c
  let ι : Subgroup.center M →* Ω := Subgroup.inclusion hmax.center_le
  let J : Subgroup Ω := D₀.lift.range.comap (M.subtype.comp Ω.subtype)
  let f : M →* Fˣ := diagonalDeterminant.comp (torusUnits σ)
  let ω' : Subgroup.center M →* ℂˣ := ω * (η.comp (f.comp (Subgroup.center M).subtype))⁻¹
  have hι : ∀ z g, ι z * g = g * ι z := fun z g =>
    Subtype.ext (Subgroup.mem_center_iff.mp z.property (g : M)).symm
  have hgen : ∀ g : Ω, ∃ z, ∃ k ∈ J, g = ι z * k := by
    intro g
    obtain ⟨z, hz, u, hu, hg⟩ :=
      exists_mem_center_mul_torusSection σ H c hA hσ hskew g.property
    exact ⟨⟨z, hz⟩, ⟨torusSection σ u, torusSection_mem_kpTameInducingSubgroup σ c hu⟩,
      sectionMap_diagonalUnits_mem_range σ D₀ hn hD₀ hu, Subtype.ext hg⟩
  have hω' : ∀ z, ι z ∈ J → ω' z = 1 := by
    intro z hz
    change ω z * (η (f z))⁻¹ = 1
    rw [hη z hz]
    exact mul_inv_cancel (η (f z))
  obtain ⟨χ', ⟨hχι, hχJ⟩, -⟩ := exists_unique_extension_of_central_mul ι hι J hgen ω' hω'
  let χ : Ω →* ℂˣ := χ' * η.comp (f.comp Ω.subtype)
  have hχω : χ.comp ι = ω := by
    refine MonoidHom.ext fun z => ?_
    have h := DFunLike.congr_fun hχι z
    change χ' (ι z) * η (f z) = ω z
    rw [MonoidHom.comp_apply] at h
    rw [h]
    change ω z * (η (f z))⁻¹ * η (f z) = ω z
    rw [inv_mul_cancel_right]
  have hcont : letI := D.topology; Continuous χ := by
    let : TopologicalSpace σ.Extension := D.topology
    let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
    let : T2Space σ.Extension := D.t2Space
    let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    let : T2Space M := inferInstanceAs (T2Space (leviPreimage (BlockShape.singletons (r + 1)) σ))
    let : NonarchimedeanGroup M :=
      subgroupNonarchimedean (leviPreimage (BlockShape.singletons (r + 1)) σ)
    have hN := isHeisenbergType_leviPreimage_singletons σ hn
    have hZopen : IsOpen ((Subgroup.center M : Subgroup M) : Set M) := by
      have : (Subgroup.center M).FiniteIndex := hN.isSpecialPair.finiteIndex
      refine (Subgroup.center M).isOpen_of_isClosed_of_finiteIndex ?_
      rw [Subgroup.coe_center, ← Set.centralizer_univ]
      exact Set.isClosed_centralizer _
    have hωc : Continuous ω :=
      P.continuous_character.comp (continuous_inclusion P.maximal.center_le)
    have hker : IsOpen (ω.ker : Set (Subgroup.center M)) :=
      isOpen_ker_of_continuous_complex_character _ hωc
    apply continuous_of_isOpen_ker_units χ
    refine Subgroup.isOpen_mono (H₁ := ((ω.ker).map (Subgroup.center M).subtype).comap Ω.subtype)
      ?_ ((hZopen.isOpenMap_subtype_val _ hker).preimage continuous_subtype_val)
    rintro x ⟨z, hz, hzx⟩
    have hx : x = ι z := Subtype.ext hzx.symm
    rw [MonoidHom.mem_ker, hx, ← MonoidHom.comp_apply, hχω]
    exact hz
  refine ⟨⟨Ω, hmax, χ, hcont, fun a => by
      have h := DFunLike.congr_fun hχω
        ⟨_, leviPreimageCoefficientInclusion_mem_center (singletons (r + 1)) σ a⟩
      exact h.trans (P.coefficient a)⟩,
    hχω, rfl, η, fun t htP ht => ?_⟩
  change χ' ⟨torusSection σ t, htP⟩ * η (f (torusSection σ t)) = η (∏ j, t j)
  rw [hχJ _ (sectionMap_diagonalUnits_mem_range σ D₀ hn hD₀ ht), one_mul]
  change η (diagonalDeterminant (torusUnits σ (torusSection σ t))) = η (∏ j, t j)
  rw [torusUnits_torusSection]
  rfl

/-- An exceptional genuine principal series datum has the same central character as a tame,
unit-symmetric datum. -/
theorem KPPrincipalSeriesCharacter.exists_isTameUnitSymmetric_of_exceptional
    (hζ : (primitiveRoots n F).Nonempty) {H : Fˣ →* Fˣ →* rootsOfUnity n F}
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hn : (n : F) ≠ 0) (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    {D₀ : LocalSplitData (projection σ)} (hD₀ : IsKPNormalizedIntegralSplitData σ D₀ hn)
    (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (P : KPPrincipalSeriesCharacter σ D ε)
    (hexc : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter) :
    ∃ P₀ : KPPrincipalSeriesCharacter σ D ε,
      P₀.centralCharacter = P.centralCharacter ∧ P₀.IsTameUnitSymmetric c :=
  P.exists_isTameUnitSymmetric_centralCharacter hζ hH hn hn1 hD₀ c hA hσ
    fun i j _ hx => kpRootPowerCharacter_eq_one_of_exceptional H c hA hσ hexc i j hx

end Realization

end Langlands.KazhdanPatterson
