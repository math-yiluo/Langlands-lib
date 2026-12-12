import Langlands.Covering.KazhdanPatterson.KPSphericalModel
import Langlands.Covering.KazhdanPatterson.KPSimpleLaurent
import Langlands.Covering.KazhdanPatterson.KPSimpleIntertwiner
import Langlands.Covering.KazhdanPatterson.KPScalarPowerValues
import Langlands.Covering.KazhdanPatterson.KPIntertwiningCoordinates
import Langlands.Covering.KazhdanPatterson.KPBlockKeyStep
import Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleHilbertShell
import Langlands.Covering.KazhdanPatterson.KPTameCanonicalExtension

/-! # The spherical model of the tame Kazhdan–Patterson cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa Conductor GeneralLinear.TorusConjugateIntegral
open NormalizedTwoCocycle.Extension (inl inl_injective projection projection_surjective sectionMap
  projection_sectionMap range_inl_eq_ker_projection)
open ValuativeRel
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData σ D hn)

local notation "v" => valuation F
local notation "K" => integralSubgroup (FML.ringOfIntegers F) m
local notation "Zt" => Subgroup.center σ.Extension

include hD in
private theorem kpSphericalIntegral_eq_base : K = D.base.toSubgroup := by
  rw [hD.1]
  ext g
  rw [Conductor.mem_integralSubgroup, GeneralLinearGroup.mem_integralSubgroup]

/-- The given compact splitting on the integral subgroup defined by the canonical valuation. -/
def kpSphericalIntegralLift : K →* σ.Extension :=
  D.lift.comp (Subgroup.inclusion (kpSphericalIntegral_eq_base hD).le)

theorem projection_kpSphericalIntegralLift (k : K) :
    projection σ (kpSphericalIntegralLift hD k) = k := D.projects _

theorem range_kpSphericalIntegralLift : (kpSphericalIntegralLift hD).range = D.lift.range := by
  ext e
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨⟨k, (kpSphericalIntegral_eq_base hD).ge k.2⟩, rfl⟩

theorem kpSphericalIntegralLift_diagonal (a : Fin (m + 1) → Fˣ) (ha : diagonalUnits a ∈ K) :
    kpSphericalIntegralLift hD ⟨_, ha⟩ = sectionMap σ (diagonalUnits a) :=
  hD.2.1 _ ⟨a, rfl⟩

theorem kpSphericalIntegralLift_upper (x : upperUnipotent (m + 1) F) (k : K)
    (hx : x.val = k.val) : kpUpperUnipotentLift σ hn x = kpSphericalIntegralLift hD k := by
  have hk : kpSphericalIntegralLift hD k ∈ kpWhittakerSubgroup σ D hn :=
    hD.2.2.2 _ (hx ▸ x.2)
  have hq : projection σ (kpSphericalIntegralLift hD k) ∈ upperUnipotent (m + 1) F := by
    rw [projection_kpSphericalIntegralLift, ← hx]
    exact x.2
  have he := kpUpperUnipotentLift_projection σ D hn hk hq
  rw [← he]
  congr 1
  exact Subtype.ext (hx.trans (projection_kpSphericalIntegralLift hD k).symm)

private def kpLongIntegral : K :=
  ⟨weylLong (m + 1) F, permutation_mem_integralSubgroup Fin.revPerm⟩

private def reverseLower : lowerUnipotent (m + 1) F →* upperUnipotent (m + 1) F :=
  ((MulAut.conj (weylLong (m + 1) F)).toMonoidHom.comp (lowerUnipotent (m + 1) F).subtype)
    |>.codRestrict _ (fun x => x.2)

/-- The canonical lower unipotent splitting, transported from the upper unipotent splitting
by the long permutation. -/
def kpSphericalLowerLift : lowerUnipotent (m + 1) F →* σ.Extension :=
  (MulAut.conj (kpSphericalIntegralLift hD kpLongIntegral)⁻¹).toMonoidHom.comp
    ((kpUpperUnipotentLift σ hn).comp reverseLower)

theorem projection_kpSphericalLowerLift (x : lowerUnipotent (m + 1) F) :
    projection σ (kpSphericalLowerLift hD x) = x := by
  change projection σ (_⁻¹ * kpUpperUnipotentLift σ hn (reverseLower x) * _⁻¹⁻¹) = _
  simp only [map_mul, map_inv, inv_inv, projection_kpSphericalIntegralLift,
    projection_kpUpperUnipotentLift]
  change (weylLong (m + 1) F)⁻¹ * (weylLong (m + 1) F * x.val * (weylLong (m + 1) F)⁻¹) *
    weylLong (m + 1) F = x.val
  group

theorem conj_kpSphericalLowerLift (e : σ.Extension) (x : lowerUnipotent (m + 1) F)
    (hx : projection σ e * x.val * (projection σ e)⁻¹ ∈ lowerUnipotent (m + 1) F) :
    e * kpSphericalLowerLift hD x * e⁻¹ = kpSphericalLowerLift hD ⟨_, hx⟩ := by
  let l := kpSphericalIntegralLift hD kpLongIntegral
  let L := weylLong (m + 1) F
  let x' : lowerUnipotent (m + 1) F := ⟨_, hx⟩
  have hp : projection σ (l * e * l⁻¹) = L * projection σ e * L⁻¹ := by
    simp only [map_mul, map_inv, l, projection_kpSphericalIntegralLift]
    rfl
  have he : projection σ (l * e * l⁻¹) * (reverseLower x).val *
      (projection σ (l * e * l⁻¹))⁻¹ = (reverseLower x').val := by
    rw [hp]
    change (L * projection σ e * L⁻¹) * (L * x.val * L⁻¹) *
      (L * projection σ e * L⁻¹)⁻¹ =
      L * (projection σ e * x.val * (projection σ e)⁻¹) * L⁻¹
    group
  have hmem : projection σ (l * e * l⁻¹) * (reverseLower x).val *
      (projection σ (l * e * l⁻¹))⁻¹ ∈ upperUnipotent (m + 1) F := by
    rw [he]
    exact (reverseLower x').2
  have hu := conj_kpUpperUnipotentLift hn (l * e * l⁻¹) (reverseLower x) hmem
  rw [show (⟨_, hmem⟩ : upperUnipotent (m + 1) F) = reverseLower x' from Subtype.ext he] at hu
  change e * (l⁻¹ * kpUpperUnipotentLift σ hn (reverseLower x) * l⁻¹⁻¹) * e⁻¹ =
    l⁻¹ * kpUpperUnipotentLift σ hn (reverseLower x') * l⁻¹⁻¹
  rw [← hu]
  group

theorem kpSphericalIntegralLift_lower (x : lowerUnipotent (m + 1) F) (k : K)
    (hx : x.val = k.val) : kpSphericalLowerLift hD x = kpSphericalIntegralLift hD k := by
  let p : K := kpLongIntegral
  let κ := kpSphericalIntegralLift hD
  have he : (reverseLower x).val = (p * k * p⁻¹).val := by
    change weylLong (m + 1) F * x.val * (weylLong (m + 1) F)⁻¹ = _
    rw [hx]
    rfl
  change (κ p)⁻¹ * kpUpperUnipotentLift σ hn (reverseLower x) * (κ p)⁻¹⁻¹ = κ k
  have h := kpSphericalIntegralLift_upper hD _ _ he
  change kpUpperUnipotentLift σ hn (reverseLower x) = κ (p * k * p⁻¹) at h
  rw [h, map_mul, map_mul, map_inv]
  group

section Torus

variable (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ a b : Fin (m + 1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
  (ϖ : Fˣ)

/-- The lift of the uniformizer lattice under the section on diagonal powers. -/
def kpSphericalTorus : Multiplicative (Fin (m + 1) → ℤ) →* σ.Extension :=
  ((leviPreimage (BlockShape.singletons (m + 1)) σ).subtype.comp
    ((Subgroup.center (leviPreimage (BlockShape.singletons (m + 1)) σ)).subtype.comp
      (kpTorusPowerSection σ H c n hA hσ))).comp
    { toFun := fun b i => ϖ ^ (Multiplicative.toAdd b) i
      map_one' := funext fun _ => zpow_zero _
      map_mul' := fun _ _ => funext fun _ => zpow_add _ _ _ }

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpSphericalTorus_apply (b : Multiplicative (Fin (m + 1) → ℤ)) :
    kpSphericalTorus H c hA hσ ϖ b =
      sectionMap σ (diagonalUnits ((fun i => ϖ ^ (Multiplicative.toAdd b) i : Fin (m + 1) → Fˣ) ^ n)) :=
  rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem projection_kpSphericalTorus (b : Multiplicative (Fin (m + 1) → ℤ)) :
    projection σ (kpSphericalTorus H c hA hσ ϖ b) = torus ϖ (n • Multiplicative.toAdd b) := by
  rw [kpSphericalTorus_apply, projection_sectionMap, torus]
  congr 1
  funext i
  simp only [Pi.pow_apply, Pi.smul_apply, nsmul_eq_mul, ← zpow_natCast, ← zpow_mul]
  rw [mul_comm]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpSphericalTorus_constant :
    kpSphericalTorus H c hA hσ ϖ (Multiplicative.ofAdd 1) = scalarPowerLift σ n ϖ := by
  rw [kpSphericalTorus_apply, scalarPowerLift, ← diagonalUnits_const_eq_scalar]
  congr 2
  funext i
  simp

theorem kpSphericalTorus_commute_diagonal (b : Multiplicative (Fin (m + 1) → ℤ))
    (d : Fin (m + 1) → Fˣ) (hd : diagonalUnits d ∈ K) :
    kpSphericalTorus H c hA hσ ϖ b * kpSphericalIntegralLift hD ⟨_, hd⟩ =
      kpSphericalIntegralLift hD ⟨_, hd⟩ * kpSphericalTorus H c hA hσ ϖ b := by
  rw [kpSphericalTorus_apply, kpSphericalIntegralLift_diagonal]
  exact sectionMap_diagonalUnits_pow_comm H c hA hσ _ ⟨_,
    ⟨BlockShape.singletonLevi F d, leviEmbedding_singletonLevi_eq_diagonalUnits d⟩⟩

theorem kpSphericalTorus_perm (w : Equiv.Perm (Fin (m + 1)))
    (hw : permutation (m + 1) F w ∈ K) (b : Multiplicative (Fin (m + 1) → ℤ)) :
    (kpSphericalIntegralLift hD ⟨_, hw⟩)⁻¹ * kpSphericalTorus H c hA hσ ϖ b *
      kpSphericalIntegralLift hD ⟨_, hw⟩ =
      kpSphericalTorus H c hA hσ ϖ (Multiplicative.ofAdd (Multiplicative.toAdd b ∘ w)) := by
  simp only [kpSphericalTorus_apply]
  exact conj_sectionMap_diagonalUnits_pow σ H c hA hσ (projection_kpSphericalIntegralLift hD _) _

end Torus

section Tame

variable [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hσ : ∀ a b : Fin (m + 1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)

include hH hn1 hϖ in
/-- If a lift of a uniformizer diagonal commutes with the integral diagonal lifts,
its lattice representative differs from it by a central element. -/
theorem kpSphericalTorus_of_commute_integral (e : σ.Extension) (lam : Fin (m + 1) → ℤ)
    (he : projection σ e = torus ϖ lam)
    (hcomm : ∀ (u : Fin (m + 1) → Fˣ) (hu : diagonalUnits u ∈ K),
      e * kpSphericalIntegralLift hD ⟨_, hu⟩ = kpSphericalIntegralLift hD ⟨_, hu⟩ * e) :
    ∃ (b : Multiplicative (Fin (m + 1) → ℤ)) (z : Zt),
      e = kpSphericalTorus H c hA hσ ϖ b * z.val := by
  let d : Fin (m + 1) → Fˣ := fun i => ϖ ^ lam i
  let x : leviPreimage (BlockShape.singletons (m + 1)) σ :=
    ⟨e, ⟨BlockShape.singletonLevi F d, (leviEmbedding_singletonLevi_eq_diagonalUnits d).trans
      he.symm⟩⟩
  have hx : torusUnits σ x = d := (torusUnits_eq_iff σ x d).mpr he
  have hskew := hilbert_swap hζ hH
  have htest (i : Fin (m + 1)) (u : Fˣ) (hu : u ∈ FML.unitGroup F) :
      H (diagonalDeterminant d ^ (2 * c + 1) / d i) u = 1 := by
    let a : Fin (m + 1) → Fˣ := Pi.mulSingle i u
    have ha : diagonalUnits a ∈ K := by
      rw [kpSphericalIntegral_eq_base hD, hD.1, diagonalUnits_mem_integralSubgroup_iff]
      intro j
      by_cases hj : j = i
      · subst j
        simpa [a] using hu
      · rw [show a j = 1 from Pi.mulSingle_eq_of_ne hj _]
        exact one_mem _
    have h := hcomm a ha
    rw [kpSphericalIntegralLift_diagonal] at h
    have hp := (commute_leviPreimage_iff σ H c hσ x (torusSection σ a)).mp (Subtype.ext h)
    rwa [hx, torusUnits_torusSection, torusCommutatorPairing_mulSingle H hskew] at hp
  let A : ℤ := (∑ i, lam i) * (2 * c + 1)
  have hprod (s : Finset (Fin (m + 1))) : (∏ i ∈ s, d i) = ϖ ^ (∑ i ∈ s, lam i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]
  have hcoord (i : Fin (m + 1)) :
      diagonalDeterminant d ^ (2 * c + 1) / d i = ϖ ^ (A - lam i) := by
    rw [diagonalDeterminant_apply, hprod, ← zpow_mul, zpow_sub]
    rfl
  have hπ := ord_eq_one_of_isUniformizingElement hϖ
  have hpow (k : ℕ) : FML.ord F ((ϖ : F) ^ k) = ((k : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, hπ, nsmul_one]
    rfl
  have hord (j : ℤ) : FML.ord F ((ϖ ^ j : Fˣ) : F) = (j : WithTop ℤ) := by
    rw [Units.val_zpow_eq_zpow_val]
    cases j with
    | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, hpow]
    | negSucc k => rw [zpow_negSucc, AddValuation.map_inv, hpow]; rfl
  have hdvd (i : Fin (m + 1)) : (n : ℤ) ∣ A - lam i := by
    apply (hilbert_forall_unitGroup_eq_one_iff hζ hH (natCast_residue_ne_zero_of_abs_eq_one hn hn1)
      _ (hord (A - lam i))).mp
    intro u hu
    rw [← hcoord]
    exact htest i u hu
  choose k hk using hdvd
  let b : Fin (m + 1) → ℤ := fun i => -k i
  let a : Fin (m + 1) → Fˣ := fun i => ϖ ^ b i
  let δ : Fˣ := ϖ ^ A
  have hb (i : Fin (m + 1)) : d i = a i ^ n * δ := by
    change ϖ ^ lam i = (ϖ ^ b i) ^ n * ϖ ^ A
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 1
    calc lam i = A - (A - lam i) := by ring
      _ = b i * (n : ℤ) + A := by rw [hk]; dsimp [b]; ring
  have hd : d ∈ torusRadical H c := by
    apply (mem_torusRadical_iff_coordinate H hskew c d).mpr
    intro i u
    rw [hcoord, hk i, mul_comm, zpow_mul, zpow_natCast]
    exact (map_pow (H.flip u) _ n).trans (hA _)
  have hδ : (fun _ : Fin (m + 1) => δ) = d * (a ^ n)⁻¹ := by
    funext i
    change δ = d i * (a i ^ n)⁻¹
    rw [hb, mul_comm (a i ^ n) δ, mul_inv_cancel_right]
  have hrad : (fun _ : Fin (m + 1) => δ) ∈ torusRadical H c := by
    rw [hδ]
    exact mul_mem hd (inv_mem (pow_mem_torusRadical H c n hA a))
  let t := kpSphericalTorus H c hA hσ ϖ (Multiplicative.ofAdd b)
  have hproj : projection σ (t⁻¹ * e) = scalar δ := by
    rw [map_mul, map_inv, he]
    change (diagonalUnits (a ^ n))⁻¹ * diagonalUnits d = _
    rw [← map_inv, ← map_mul, ← diagonalUnits_const_eq_scalar]
    exact congrArg (fun d => diagonalUnits d) ((mul_comm _ _).trans hδ.symm)
  have hz : t⁻¹ * e ∈ Zt :=
    (scalarLift_mem_center_iff σ H c hσ n hn hA _ δ hproj).mpr hrad
  exact ⟨Multiplicative.ofAdd b, ⟨_, hz⟩, (mul_inv_cancel_left t e).symm⟩

variable (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (χt : Subgroup.center σ.Extension →* ℂˣ)
  (hε : ∀ a, χt ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a)

include hH hn1 hϖ hε in
/-- A diagonal lift either admits a nontrivial genuine commutator with an integral diagonal
or is a power-lattice lift times a central element. -/
theorem kpSphericalTorus_dichotomy (e : σ.Extension) (lam : Fin (m + 1) → ℤ)
    (he : projection σ e = torus ϖ lam) :
    (∃ (d : Fin (m + 1) → Fˣ) (hd : diagonalUnits d ∈ K) (z : Zt),
      kpSphericalIntegralLift hD ⟨_, hd⟩ * e * (kpSphericalIntegralLift hD ⟨_, hd⟩)⁻¹ =
        z.val * e ∧ χt z ≠ 1) ∨
    ∃ (b : Multiplicative (Fin (m + 1) → ℤ)) (z : Zt),
      e = kpSphericalTorus H c hA hσ ϖ b * z.val := by
  classical
  by_cases hh : ∀ (d : Fin (m + 1) → Fˣ) (hd : diagonalUnits d ∈ K),
      e * kpSphericalIntegralLift hD ⟨_, hd⟩ = kpSphericalIntegralLift hD ⟨_, hd⟩ * e
  · exact Or.inr (kpSphericalTorus_of_commute_integral hD hζ hn1 hA H c hH hσ hϖ e lam he hh)
  · push Not at hh
    obtain ⟨d, hd, hne⟩ := hh
    let k := kpSphericalIntegralLift hD ⟨_, hd⟩
    have hk : projection σ k = diagonalUnits d := projection_kpSphericalIntegralLift hD _
    have hp : ⁅k, e⁆ ∈ (projection σ).ker := by
      rw [MonoidHom.mem_ker, map_commutatorElement, hk, he, commutatorElement_eq_one_iff_mul_comm]
      change diagonalUnits d * diagonalUnits (fun i => ϖ ^ lam i) =
        diagonalUnits (fun i => ϖ ^ lam i) * diagonalUnits d
      rw [← map_mul, ← map_mul, mul_comm]
    rw [← range_inl_eq_ker_projection] at hp
    obtain ⟨a, ha⟩ := hp
    have hconj : k * e * k⁻¹ = inl σ a * e := by
      rw [ha, commutatorElement_def]
      group
    have hnontriv : χt ⟨inl σ a, σ.inl_mem_center a⟩ ≠ 1 := by
      rw [hε]
      intro h
      have ha1 : a = 1 := ε.property (h.trans (map_one ε.val).symm)
      apply hne
      rw [ha1, map_one] at ha
      exact (commutatorElement_eq_one_iff_mul_comm.mp ha.symm).symm
    exact Or.inl ⟨d, hd, ⟨inl σ a, σ.inl_mem_center a⟩, hconj, hnontriv⟩

/-- The tame Kazhdan–Patterson extension with an unramified genuine character of its center
realizes the spherical model for the `n`-th-power lattice. -/
def kpCoverSphericalModel (hunr : ∀ z : Zt, z.val ∈ D.lift.range → χt z = 1) :
    CoverSphericalModel v m σ.Extension Zt where
  n := n
  n_ne_zero := NeZero.ne n
  ϖ := ϖ
  hϖ := hϖ
  proj := projection σ
  ζ := (Subgroup.center σ.Extension).subtype
  ζ_comm z e := (Subgroup.mem_center_iff.mp z.property e).symm
  proj_ζ z := by
    have h := σ.right_mem_center z.property
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at h
    obtain ⟨a, ha⟩ := h
    exact ⟨a, ha.symm⟩
  ker_proj e he := by
    have h : e ∈ (projection σ).ker := he
    exact ⟨⟨e, σ.ker_projection_le_center h⟩, rfl⟩
  χ := χt
  κ := kpSphericalIntegralLift hD
  proj_κ := projection_kpSphericalIntegralLift hD
  χ_eq_one z k hz := by
    apply hunr
    rw [← range_kpSphericalIntegralLift hD]
    exact ⟨k, hz.symm⟩
  nU := kpUpperUnipotentLift σ hn
  proj_nU := projection_kpUpperUnipotentLift σ hn
  conj_nU := conj_kpUpperUnipotentLift hn
  nU_eq_κ := kpSphericalIntegralLift_upper hD
  nL := kpSphericalLowerLift hD
  proj_nL := projection_kpSphericalLowerLift hD
  conj_nL := conj_kpSphericalLowerLift hD
  nL_eq_κ := kpSphericalIntegralLift_lower hD
  t := kpSphericalTorus H c hA hσ ϖ
  proj_t := projection_kpSphericalTorus H c hA hσ ϖ
  tC := ⟨scalarPowerLift σ n ϖ, scalarPowerLift_mem_center σ n hA ϖ⟩
  ζ_tC := (kpSphericalTorus_constant H c hA hσ ϖ).symm
  t_comm_κ := kpSphericalTorus_commute_diagonal hD H c hA hσ ϖ
  perm_conj_t := kpSphericalTorus_perm hD H c hA hσ ϖ
  dichotomy := fun e lam he => by
    have h := kpSphericalTorus_dichotomy hD hζ hn1 hA H c hH hσ hϖ ε χt hε e lam he
    rcases h with h | ⟨b, z, hz⟩
    · exact Or.inl h
    · refine Or.inr ⟨b, z, 1, ?_⟩
      rw [map_one, mul_one]
      exact hz

end Tame

end Langlands.KazhdanPatterson
