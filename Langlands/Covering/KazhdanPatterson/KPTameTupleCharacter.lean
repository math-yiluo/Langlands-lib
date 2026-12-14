import Langlands.Covering.KazhdanPatterson.KPTameCanonicalExtension

/-! # Tame genuine inducing characters with prescribed power values -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension
open ValuativeRel

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

/-- The diagonal character of a tuple of multiplicative characters. -/
def kpTupleCharacter (χ : Fin r → Fˣ →* ℂˣ) : (Fin r → Fˣ) →* ℂˣ where
  toFun t := ∏ i, χ i (t i)
  map_one' := by simp
  map_mul' x y := by simp [Finset.prod_mul_distrib]

theorem kpTupleCharacter_root (χ : Fin r → Fˣ →* ℂˣ) {i j : Fin r} (h : i ≠ j) (x : Fˣ) :
    kpTupleCharacter χ (kpRootDiagonal i j x) = (χ i / χ j) x := by
  change (∏ k, χ k (kpRootDiagonal i j x k)) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ _⟩)]
  have he : ∏ k ∈ (Finset.univ.erase i).erase j, χ k (kpRootDiagonal i j x k) = 1 := by
    apply Finset.prod_eq_one
    intro k hk
    simp only [Finset.mem_erase] at hk
    simp [kpRootDiagonal_apply h, hk.1, hk.2.1]
  rw [he]
  simp [kpRootDiagonal_apply h, h.symm, div_eq_mul_inv]

local notation "T" => leviPreimage (singletons r) σ
local notation "Z" => Subgroup.center T
local notation "S" => kpTorusPowerSection σ H c n hA hσ

/-- The coefficients and the power section together in the centre of the covered torus. -/
def kpCoefficientPowerSection : (rootsOfUnity n F × (Fin r → Fˣ)) →* Z :=
  let ι := (leviCoefficientInclusion σ (singletons r)).codRestrict Z
    (leviPreimageCoefficientInclusion_mem_center (singletons r) σ)
  { toFun := fun z => ι z.1 * S z.2
    map_one' := by simp
    map_mul' := by
      intro x y
      simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_assoc]
      rw [← mul_assoc (ι y.1), ← mul_assoc (S x.2)]
      have hc : ι y.1 * S x.2 = S x.2 * ι y.1 :=
        Subtype.ext (Subgroup.mem_center_iff.mp (S x.2).property _)
      rw [hc] }

local notation "A" => kpCoefficientPowerSection σ H c hA hσ

private theorem coeffPower_val (a : rootsOfUnity n F) (t : Fin r → Fˣ) :
    (A (a,t)).val.val = inl σ a * sectionMap σ (diagonalUnits (t ^ n)) := rfl

variable [ValuativeRel F] (hgcd : Int.gcd (n : ℤ) (r * (1 + 2 * c) - 1) = 1)

include hgcd in
private theorem tameCoordinates {x : T} (hx : x ∈ kpTameInducingSubgroup σ c) :
    ∃ t u : Fin r → Fˣ, (∀ i, u i ∈ FML.unitGroup F) ∧ torusUnits σ x = t ^ n * u := by
  obtain ⟨δ, hδ, hj⟩ := hx
  have hd : n.gcd ((r : ℤ) - 1 + 2 * r * c).natAbs = 1 := by
    rw [show (r : ℤ) - 1 + 2 * r * c = r * (1 + 2 * c) - 1 by ring]
    simpa [Int.gcd] using hgcd
  rw [hd, Nat.div_one] at hδ
  obtain ⟨u₀, hu₀, _, ⟨a, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp hδ
  choose uj huj b' hb' hjb using fun j => Subgroup.mem_sup.mp (hj j)
  choose b hb using hb'
  refine ⟨fun i => a * b i, fun i => u₀ * uj i, fun i => mul_mem hu₀ (huj i), ?_⟩
  funext i
  have h := hjb i
  rw [eq_div_iff_mul_eq'] at h
  rw [← h, ← hb i]
  simp only [Pi.mul_apply, Pi.pow_apply, powMonoidHom_apply, mul_pow]
  ac_rfl

include hgcd in
private theorem tameGeneration {x : T} (hx : x ∈ kpTameInducingSubgroup σ c) :
    ∃ z, ∃ u : Fin r → Fˣ, (∀ i, u i ∈ FML.unitGroup F) ∧ x = (A z).val * torusSection σ u := by
  obtain ⟨t, u, hu, hx'⟩ := tameCoordinates σ c hgcd hx
  let y := sectionMap σ (diagonalUnits (t ^ n)) * sectionMap σ (diagonalUnits u)
  have hp : x.val * y⁻¹ ∈ (inl σ).range := by
    rw [range_inl_eq_ker_projection, MonoidHom.mem_ker, map_mul, map_inv,
      ← diagonalUnits_kpTorusCoordinates σ x, hx', map_mul]
    simp [y]
  obtain ⟨a, ha⟩ := hp
  refine ⟨(a,t), u, hu, Subtype.ext ?_⟩
  rw [Subgroup.coe_mul, coeffPower_val, torusSection_coe, mul_assoc]
  exact (eq_mul_inv_iff_mul_eq.mp ha).symm

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (hD : IsKPNormalizedIntegralSplitData σ D hn)

include hD in
private theorem coeffPower_integral (a : rootsOfUnity n F) (t : Fin r → Fˣ)
    (h : (A (a,t)).val.val ∈ D.lift.range) : a = 1 ∧ ∀ i, t i ∈ FML.unitGroup F := by
  have hp : torusUnits σ (A (a,t)).val = t ^ n := by
    rw [torusUnits_eq_iff, coeffPower_val, map_mul, projection_inl, one_mul, projection_sectionMap]
  have hu (i : Fin r) : (t ^ n) i ∈ FML.unitGroup F := by
    rw [← hp]
    exact torusUnits_mem_unitGroup_of_mem_range σ D hn hD h i
  refine ⟨?_, fun i => mem_unitGroup_of_pow_mem (show n ≠ 0 from fun e => hn (by rw [e]; simp)) (hu i)⟩
  rw [coeffPower_val] at h
  have ha := D.lift.range.mul_mem h (D.lift.range.inv_mem (sectionMap_diagonalUnits_mem_range σ D hn hD hu))
  rw [mul_inv_cancel_right] at ha
  apply inl_injective σ
  rw [map_one]
  exact eq_one_of_mem_range_of_projection_eq_one σ D ha (projection_inl _ _)

/-- The power-section prescription determines every root character. -/
theorem KPPrincipalSeriesCharacter.root_eq_tuple_ratio
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} (P : KPPrincipalSeriesCharacter σ D ε)
    (χ : Fin r → Fˣ →* ℂˣ) (hp : ∀ t, P.centralCharacter (S t) = kpTupleCharacter χ t)
    {i j : Fin r} (h : i ≠ j) :
    kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i j = χ i / χ j := by
  apply MonoidHom.ext
  intro x
  exact (hp (kpRootDiagonal i j x)).trans (kpTupleCharacter_root χ h x)

include hgcd hD in
/-- With the coprimality condition on the rank and twist, every unramified tuple
is the power pullback of a canonical tame genuine inducing character. -/
theorem exists_kpTameTupleCharacter [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (htame : (n : 𝓀[F]) ≠ 0) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (χ : Fin r → Fˣ →* ℂˣ) (hu : ∀ i x, x ∈ FML.unitGroup F → χ i x = 1) :
    ∃ P : KPPrincipalSeriesCharacter σ D ε, P.IsCanonicalTame σ D c ∧
      ∀ t, P.centralCharacter (S t) = kpTupleCharacter χ t := by
  let Ω := kpTameInducingSubgroup σ c
  have hm := isMaximalCommutative_kpTameInducingSubgroup σ H c hσ hζ hH htame
  let ι := (Subgroup.inclusion hm.center_le).comp (A)
  let J : Subgroup Ω := D.lift.range.comap ((T).subtype.comp Ω.subtype)
  have hc : ∀ z g, ι z * g = g * ι z := fun z g =>
    Subtype.ext (Subgroup.mem_center_iff.mp (A z).property (g : T)).symm
  have hg : ∀ g : Ω, ∃ z, ∃ k ∈ J, g = ι z * k := by
    intro g
    obtain ⟨z, u, h, he⟩ := tameGeneration σ H c hA hσ hgcd g.property
    exact ⟨z, ⟨torusSection σ u, torusSection_mem_kpTameInducingSubgroup σ c h⟩,
      sectionMap_diagonalUnits_mem_range σ D hn hD h, Subtype.ext he⟩
  let ω : (rootsOfUnity n F × (Fin r → Fˣ)) →* ℂˣ :=
    ε.val.comp (MonoidHom.fst _ (Fin r → Fˣ)) *
      (kpTupleCharacter χ).comp (MonoidHom.snd (rootsOfUnity n F) _)
  have hw : ∀ z, ι z ∈ J → ω z = 1 := by
    rintro ⟨a,t⟩ h
    obtain ⟨rfl, ht⟩ := coeffPower_integral σ H c hA hσ D hn hD a t h
    change ε.val 1 * (∏ i, χ i (t i)) = 1
    rw [map_one, one_mul]
    exact Finset.prod_eq_one fun i _ => hu i _ (ht i)
  obtain ⟨μ, ⟨hμ, hJ⟩, _⟩ := exists_unique_extension_of_central_mul ι hc J hg ω hw
  have hcont : letI := D.topology; Continuous μ := by
    let := D.topology
    have := D.isTopologicalGroup
    apply Weil.continuous_of_open_kernel
    refine Subgroup.isOpen_mono (H₁ := J) (fun k hk => hJ k hk) ?_
    exact (hD.compact_open.2).preimage (continuous_subtype_val.comp continuous_subtype_val)
  have he (a : rootsOfUnity n F) (t : Fin r → Fˣ) :
      μ (ι (a,t)) = ε.val a * kpTupleCharacter χ t := DFunLike.congr_fun hμ (a,t)
  refine ⟨⟨Ω, hm, μ, hcont, ?_⟩, ⟨rfl, fun x hx => hJ x hx⟩, ?_⟩
  · intro a
    have h := he a 1
    have e : A (a,1) = ⟨_, leviPreimageCoefficientInclusion_mem_center (singletons r) σ a⟩ := by
      change _ * S 1 = _
      rw [map_one, mul_one]
      rfl
    simp only [ι, MonoidHom.comp_apply, e, map_one, mul_one] at h
    exact h
  · intro t
    have h := he 1 t
    have e : A (1,t) = S t := by
      change _ * S t = _
      rw [map_one, one_mul]
    simp only [ι, MonoidHom.comp_apply, e, map_one, one_mul] at h
    exact h

end Langlands.KazhdanPatterson
