import Langlands.Covering.KazhdanPatterson.KPUnramifiedPrincipalSeriesStatement
import Langlands.Covering.KazhdanPatterson.KPTameTorusOrthogonality
import Langlands.Covering.KazhdanPatterson.KPTorusCenterDecomposition
import Langlands.Covering.KazhdanPatterson.CoverCenter
import Langlands.Covering.KazhdanPatterson.KPWeylStabilizer
import Langlands.Weil.Representation.ContinuityProof

/-!
# The canonical tame extension of an unramified central character
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.BlockShape (singletons singletonLevi)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupTheory (IsMaximalCommutative isMaximalCommutative_iff_centralizer_eq)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

section Commutator

variable {F : Type u} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

omit σ in
theorem diagonalUnits_injective :
    Function.Injective (diagonalUnits : (Fin r → Fˣ) →* GeneralLinear r F) := by
  intro t s h
  funext i
  apply Units.ext
  have h' := congrArg (fun g : GeneralLinear r F => g.val i i) h
  simpa using h'

theorem torusDiagonal_eq_diagonalUnits (t : Fin r → Fˣ) : torusDiagonal F r t = diagonalUnits t :=
  Units.ext ((BlockShape.leviEmbedding_singletonLevi_val F t).trans
    (GeneralLinear.Iwasawa.diagonalUnits_val t).symm)

/-- The torus coordinates of an element are determined by its projection. -/
theorem torusUnits_eq_iff (x : leviPreimage (singletons r) σ) (t : Fin r → Fˣ) :
    torusUnits σ x = t ↔ projection σ x = diagonalUnits t := by
  rw [← diagonalUnits_kpTorusCoordinates σ x]
  exact diagonalUnits_injective.eq_iff.symm

/-- The lift of a diagonal matrix by the distinguished section, as an element of the covered
torus. -/
def torusSection (t : Fin r → Fˣ) : leviPreimage (singletons r) σ :=
  ⟨sectionMap σ (diagonalUnits t), mem_leviPreimage_singletons_of_projection_eq σ (s := t)
    (torusDiagonal_eq_diagonalUnits t).symm⟩

@[simp] theorem torusSection_coe (t : Fin r → Fˣ) :
    ((torusSection σ t : leviPreimage (singletons r) σ) : σ.Extension) =
      sectionMap σ (diagonalUnits t) := rfl

@[simp] theorem torusUnits_torusSection (t : Fin r → Fˣ) : torusUnits σ (torusSection σ t) = t :=
  (torusUnits_eq_iff σ _ t).mpr rfl

theorem torusUnits_surjective : Function.Surjective (torusUnits σ) :=
  fun t => ⟨torusSection σ t, torusUnits_torusSection σ t⟩

variable (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hσ : ∀ t v : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

include hσ in
/-- Kazhdan–Patterson §0.3: the commutator of two elements of the covered torus is the
coefficient given by the torus commutator pairing of their diagonal coordinates. -/
theorem commutatorElement_leviPreimage (x y : leviPreimage (singletons r) σ) :
    ⁅x, y⁆ = leviCoefficientInclusion σ (singletons r)
      (torusCommutatorPairing H c (torusUnits σ x) (torusUnits σ y)) := by
  apply Subtype.ext
  have hx : (x : σ.Extension).right = diagonalUnits (torusUnits σ x) :=
    (diagonalUnits_kpTorusCoordinates σ x).symm
  have hy : (y : σ.Extension).right = diagonalUnits (torusUnits σ y) :=
    (diagonalUnits_kpTorusCoordinates σ y).symm
  have hc : Commute (x : σ.Extension).right (y : σ.Extension).right :=
    commute_projection_leviPreimage_singletons σ x y
  change ⁅(x : σ.Extension), (y : σ.Extension)⁆ = inl σ _
  rw [CentralTwoCocycle.commutator_of_commute σ _ _ hc, hx, hy, hσ, hσ,
    torusCommutatorPairing_apply]

include hσ in
/-- Two elements of the covered torus commute exactly when the torus commutator pairing of
their coordinates is trivial. -/
theorem commute_leviPreimage_iff (x y : leviPreimage (singletons r) σ) :
    x * y = y * x ↔ torusCommutatorPairing H c (torusUnits σ x) (torusUnits σ y) = 1 := by
  rw [← commutatorElement_eq_one_iff_mul_comm, commutatorElement_leviPreimage σ H c hσ,
    ← map_one (leviCoefficientInclusion σ (singletons r))]
  refine (Function.Injective.eq_iff ?_)
  intro a b h
  exact NormalizedTwoCocycle.Extension.inl_injective σ (congrArg Subtype.val h)

include hσ in
theorem isMulCommutative_iff_isTorusIsotropic (S : Subgroup (leviPreimage (singletons r) σ)) :
    IsMulCommutative S ↔ IsTorusIsotropic H c (S.map (torusUnits σ)) := by
  rw [isMulCommutative_iff_of_setLike]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (commute_leviPreimage_iff σ H c hσ x y).mp (h x hx y hy)
  · intro h x hx y hy
    exact (commute_leviPreimage_iff σ H c hσ x y).mpr
      (h _ (Subgroup.mem_map_of_mem _ hx) _ (Subgroup.mem_map_of_mem _ hy))

include hσ in
/-- The preimage in the covered torus of a maximal isotropic subgroup of the diagonal group is
maximal commutative. -/
theorem isMaximalCommutative_comap_torusUnits {T : Subgroup (Fin r → Fˣ)}
    (hT : Maximal (IsTorusIsotropic H c) T) : IsMaximalCommutative (T.comap (torusUnits σ)) := by
  let p := torusUnits σ
  have hmap (T : Subgroup (Fin r → Fˣ)) : (T.comap p).map p = T :=
    Subgroup.map_comap_eq_self_of_surjective (torusUnits_surjective σ) T
  have hab (T : Subgroup (Fin r → Fˣ)) :
      IsMulCommutative (T.comap p) ↔ IsTorusIsotropic H c T := by
    rw [isMulCommutative_iff_isTorusIsotropic σ H c hσ, hmap]
  refine ⟨(hab T).mpr hT.1, ?_⟩
  intro K hK hle
  apply Subgroup.map_le_iff_le_comap.mp
  apply hT.2 ((isMulCommutative_iff_isTorusIsotropic σ H c hσ K).mp hK)
  rw [← hmap T]
  exact Subgroup.map_mono hle

end Commutator

section Extension

variable {G Z M : Type*} [Group G] [Group Z] [CommGroup M]

/-- A character of a central subgroup extends uniquely to a character trivial on a subgroup `J`,
provided every element is a central element times an element of `J` and the character is trivial
on the central elements lying in `J`. -/
theorem exists_unique_extension_of_central_mul (ι : Z →* G) (hι : ∀ z g, ι z * g = g * ι z)
    (J : Subgroup G) (hgen : ∀ g, ∃ z, ∃ k ∈ J, g = ι z * k) (ω : Z →* M)
    (hω : ∀ z, ι z ∈ J → ω z = 1) :
    ∃! χ : G →* M, χ.comp ι = ω ∧ ∀ k ∈ J, χ k = 1 := by
  have key : ∀ z z' k k', k ∈ J → k' ∈ J → ι z * k = ι z' * k' → ω z = ω z' := by
    intro z z' k k' hk hk' h
    have h' : ι (z'⁻¹ * z) = k' * k⁻¹ := by
      rw [map_mul, map_inv, eq_mul_inv_iff_mul_eq, mul_assoc, h, ← mul_assoc, inv_mul_cancel,
        one_mul]
    have h1 := hω (z'⁻¹ * z) (h' ▸ J.mul_mem hk' (J.inv_mem hk))
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1.symm
  choose zf kf hkf hgf using hgen
  have hval : ∀ g z k, k ∈ J → g = ι z * k → ω (zf g) = ω z := fun g z k hk h =>
    key _ _ _ _ (hkf g) hk ((hgf g).symm.trans h)
  let χ : G →* M :=
    { toFun := fun g => ω (zf g)
      map_one' := by
        rw [hval 1 1 1 J.one_mem (by rw [map_one, one_mul]), map_one]
      map_mul' := by
        intro g h
        have hgh : g * h = ι (zf g * zf h) * (kf g * kf h) := by
          conv_lhs => rw [hgf g, hgf h]
          rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc (kf g), ← hι (zf h) (kf g),
            mul_assoc]
        change ω (zf (g * h)) = ω (zf g) * ω (zf h)
        rw [hval _ _ _ (J.mul_mem (hkf g) (hkf h)) hgh, map_mul] }
  have hχι : χ.comp ι = ω := by
    ext z
    exact hval (ι z) z 1 J.one_mem (mul_one _).symm
  have hχJ : ∀ k ∈ J, χ k = 1 := by
    intro k hk
    change ω (zf k) = 1
    rw [hval k 1 k hk (by rw [map_one, one_mul]), map_one]
  refine ⟨χ, ⟨hχι, hχJ⟩, ?_⟩
  rintro χ' ⟨hχ'ι, hχ'J⟩
  ext g
  rw [hgf g, map_mul, map_mul, hχJ _ (hkf g), hχ'J _ (hkf g), ← MonoidHom.comp_apply,
    ← MonoidHom.comp_apply, hχι, hχ'ι]

end Extension

section Integral

variable {F : Type u} [Field F] [ValuativeRel F]

theorem mem_unitGroup_iff_valuation (u : Fˣ) :
    u ∈ FML.unitGroup F ↔ ValuativeRel.valuation F (u : F) = 1 :=
  Valuation.mem_unitGroup_iff ..

/-- A field unit is an integral unit exactly when it and its inverse are integral. -/
theorem mem_unitGroup_iff_mem_ringOfIntegers (u : Fˣ) :
    u ∈ FML.unitGroup F ↔
      (u : F) ∈ FML.ringOfIntegers F ∧ ((u⁻¹ : Fˣ) : F) ∈ FML.ringOfIntegers F := by
  rw [mem_unitGroup_iff_valuation, FML.ringOfIntegers, Valuation.mem_integer_iff,
    Valuation.mem_integer_iff, Units.val_inv_eq_inv_val, map_inv₀]
  constructor
  · intro h
    rw [h, inv_one]
    exact ⟨le_rfl, le_rfl⟩
  · rintro ⟨h1, h2⟩
    have hpos : 0 < ValuativeRel.valuation F (u : F) :=
      zero_lt_iff.mpr ((map_ne_zero _).mpr u.ne_zero)
    exact le_antisymm h1 ((inv_le_one₀ hpos).mp h2)

/-- A field unit with an integral-unit positive power is an integral unit. -/
theorem mem_unitGroup_of_pow_mem {x : Fˣ} {k : ℕ} (hk : k ≠ 0)
    (h : x ^ k ∈ FML.unitGroup F) : x ∈ FML.unitGroup F := by
  rw [mem_unitGroup_iff_valuation] at h ⊢
  rw [Units.val_pow_eq_pow_val, map_pow] at h
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  rcases le_total (ValuativeRel.valuation F (x : F)) 1 with ha | ha
  · refine le_antisymm ha ?_
    calc (1 : _) = ValuativeRel.valuation F (x : F) ^ k := h.symm
      _ ≤ ValuativeRel.valuation F (x : F) ^ 1 := pow_le_pow_right_of_le_one' ha hk1
      _ = _ := pow_one _
  · refine le_antisymm ?_ ha
    calc ValuativeRel.valuation F (x : F) = ValuativeRel.valuation F (x : F) ^ 1 :=
          (pow_one _).symm
      _ ≤ ValuativeRel.valuation F (x : F) ^ k := pow_le_pow_right' ha hk1
      _ = 1 := h

/-- A diagonal matrix is integral exactly when its diagonal entries are integral units. -/
theorem diagonalUnits_mem_integralSubgroup_iff {r : ℕ} (t : Fin r → Fˣ) :
    diagonalUnits t ∈ GeneralLinearGroup.integralSubgroup (Fin r) (FML.ringOfIntegers F) ↔
      ∀ i, t i ∈ FML.unitGroup F := by
  rw [GeneralLinearGroup.mem_integralSubgroup, ← map_inv]
  simp only [GeneralLinear.Iwasawa.diagonalUnits_val, Matrix.diagonal_apply]
  constructor
  · rintro ⟨h1, h2⟩ i
    refine (mem_unitGroup_iff_mem_ringOfIntegers (t i)).mpr ⟨?_, ?_⟩
    · simpa using h1 i i
    · simpa using h2 i i
  · intro h
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · split_ifs
      · exact ((mem_unitGroup_iff_mem_ringOfIntegers (t i)).mp (h i)).1
      · exact Subring.zero_mem _
    · split_ifs
      · exact ((mem_unitGroup_iff_mem_ringOfIntegers (t i)).mp (h i)).2
      · exact Subring.zero_mem _

end Integral

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

include hn in
theorem diagonalUnits_mem_base (hD : IsKPNormalizedIntegralSplitData σ D hn) {t : Fin r → Fˣ}
    (ht : ∀ i, t i ∈ FML.unitGroup F) : diagonalUnits t ∈ D.base := by
  change diagonalUnits t ∈ D.base.toSubgroup
  rw [hD.1]
  exact (diagonalUnits_mem_integralSubgroup_iff t).mpr ht

/-- The distinguished section at an integral diagonal matrix lies in the lifted integral
subgroup. -/
theorem sectionMap_diagonalUnits_mem_range (hD : IsKPNormalizedIntegralSplitData σ D hn)
    {t : Fin r → Fˣ} (ht : ∀ i, t i ∈ FML.unitGroup F) :
    sectionMap σ (diagonalUnits t) ∈ D.lift.range :=
  ⟨⟨diagonalUnits t, diagonalUnits_mem_base σ D hn hD ht⟩, hD.2.1 _ ⟨t, rfl⟩⟩

/-- An element of the covered torus in the lifted integral subgroup has integral unit
coordinates. -/
theorem torusUnits_mem_unitGroup_of_mem_range (hD : IsKPNormalizedIntegralSplitData σ D hn)
    {x : leviPreimage (singletons r) σ} (hx : (x : σ.Extension) ∈ D.lift.range) (i : Fin r) :
    torusUnits σ x i ∈ FML.unitGroup F := by
  obtain ⟨k, hk⟩ := hx
  have h : diagonalUnits (torusUnits σ x) ∈
      GeneralLinearGroup.integralSubgroup (Fin r) (FML.ringOfIntegers F) := by
    rw [diagonalUnits_kpTorusCoordinates σ x, ← hk, D.projects, ← hD.1]
    exact k.property
  exact (diagonalUnits_mem_integralSubgroup_iff _).mp h i

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- The lifted integral subgroup meets the kernel of the projection trivially. -/
theorem eq_one_of_mem_range_of_projection_eq_one {y : σ.Extension} (hy : y ∈ D.lift.range)
    (h1 : projection σ y = 1) : y = 1 := by
  obtain ⟨k, rfl⟩ := hy
  have hk : k = 1 := Subtype.ext ((D.projects k).symm.trans h1)
  rw [hk, map_one]

variable (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hσ in
/-- An element of the covered torus is central exactly when its coordinates lie in the radical of
the torus commutator pairing. -/
theorem mem_center_leviPreimage_iff (x : leviPreimage (singletons r) σ) :
    x ∈ Subgroup.center (leviPreimage (singletons r) σ) ↔ torusUnits σ x ∈ torusRadical H c := by
  rw [Subgroup.mem_center_iff, mem_torusRadical_iff]
  constructor
  · intro h s
    obtain ⟨y, rfl⟩ := torusUnits_surjective σ s
    exact (commute_leviPreimage_iff σ H c hσ x y).mp (h y).symm
  · intro h y
    exact ((commute_leviPreimage_iff σ H c hσ x y).mpr (h _)).symm

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hA hskew in
/-- Scalars whose entries are `e`-th powers, `e = n / gcd(n, r - 1 + 2rc)`, lie in the radical of
the torus commutator pairing. -/
theorem const_pow_mem_torusRadical (a : Fˣ) :
    (fun _ : Fin r => a ^ (n / n.gcd ((r : ℤ) - 1 + 2 * r * c).natAbs)) ∈ torusRadical H c := by
  have hdvd (m : ℤ) : (n : ℤ) ∣ ((n / n.gcd m.natAbs : ℕ) : ℤ) * m := by
    obtain ⟨m', hm'⟩ : ((n.gcd m.natAbs : ℕ) : ℤ) ∣ m :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    have he : n / n.gcd m.natAbs * n.gcd m.natAbs = n :=
      Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    refine ⟨m', ?_⟩
    calc ((n / n.gcd m.natAbs : ℕ) : ℤ) * m =
        ((n / n.gcd m.natAbs : ℕ) : ℤ) * ((n.gcd m.natAbs : ℕ) * m') := by rw [← hm']
      _ = ((n / n.gcd m.natAbs * n.gcd m.natAbs : ℕ) : ℤ) * m' := by push_cast; ring
      _ = n * m' := by rw [he]
  apply (mem_torusRadical_iff H c _).mpr
  intro s
  rw [torusCommutatorPairing_const_left H hskew]
  obtain ⟨k, hk⟩ := hdvd ((r : ℤ) - 1 + 2 * r * c)
  rw [map_pow, MonoidHom.pow_apply, ← zpow_natCast, ← zpow_mul, hk, zpow_mul, zpow_natCast, hA,
    one_zpow]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem torusSection_mem_kpTameInducingSubgroup {u : Fin r → Fˣ}
    (hu : ∀ i, u i ∈ FML.unitGroup F) : torusSection σ u ∈ kpTameInducingSubgroup σ c := by
  change torusUnits σ (torusSection σ u) ∈ kpTameDiagonalSubgroup n r c
  rw [torusUnits_torusSection]
  exact ⟨1, Subgroup.one_mem _, fun j => by rw [div_one]; exact Subgroup.mem_sup_left (hu j)⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hA hσ hskew in
/-- Every element of the tame inducing subgroup is a central element times the distinguished
lift of an integral diagonal matrix. -/
theorem exists_mem_center_mul_torusSection {x : leviPreimage (singletons r) σ}
    (hx : x ∈ kpTameInducingSubgroup σ c) :
    ∃ z ∈ Subgroup.center (leviPreimage (singletons r) σ), ∃ u : Fin r → Fˣ,
      (∀ i, u i ∈ FML.unitGroup F) ∧ x = z * torusSection σ u := by
  obtain ⟨δ, hδ, hj⟩ := hx
  obtain ⟨u₀, hu₀, a', ⟨a, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp hδ
  choose uj huj b' hb' hjb using fun j => Subgroup.mem_sup.mp (hj j)
  choose b hb using hb'
  let u : Fin r → Fˣ := fun j => u₀ * uj j
  refine ⟨x * (torusSection σ u)⁻¹, ?_, u, fun j => (FML.unitGroup F).mul_mem hu₀ (huj j),
    (inv_mul_cancel_right x _).symm⟩
  rw [mem_center_leviPreimage_iff σ H c hσ, map_mul, map_inv, torusUnits_torusSection]
  have ht : torusUnits σ x =
      (fun _ => a ^ (n / n.gcd ((r : ℤ) - 1 + 2 * r * c).natAbs)) * b ^ n * u := by
    funext j
    have h := hjb j
    rw [eq_div_iff_mul_eq'] at h
    rw [← h, ← hb j]
    simp only [u, Pi.mul_apply, Pi.pow_apply, powMonoidHom_apply]
    ac_rfl
  rw [ht, mul_inv_cancel_right]
  exact mul_mem (const_pow_mem_torusRadical H c hA hskew a) (pow_mem_torusRadical H c n hA b)

include hA hσ hskew in
/-- Kazhdan–Patterson §I.1: an unramified normalized genuine central character is trivial on the
part of the centre of the covered torus lying in the lifted integral subgroup. -/
theorem centralCharacter_eq_one_of_mem_range
    (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ v : Fˣ, v ^ n = a)
    (hD : IsKPNormalizedIntegralSplitData σ D hn)
    {ω : Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ}
    (hunr : IsKPUnramifiedCentralCharacter σ H c hA hσ ω)
    (hnorm : IsKPNormalizedCentralCharacter σ D ω)
    (z : Subgroup.center (leviPreimage (singletons r) σ))
    (hz : ((z : leviPreimage (singletons r) σ) : σ.Extension) ∈ D.lift.range) : ω z = 1 := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn Nat.cast_zero
  set t := torusUnits σ (z : leviPreimage (singletons r) σ) with ht_def
  have htU : ∀ i, t i ∈ FML.unitGroup F := torusUnits_mem_unitGroup_of_mem_range σ D hn hD hz
  have htR : t ∈ torusRadical H c := (mem_center_leviPreimage_iff σ H c hσ _).mp z.property
  set δ := diagonalDeterminant t ^ (2 * c + 1) with hδ_def
  have hcoord := (mem_torusRadical_iff_coordinate H hskew c t).mp htR
  choose w hw using fun i => (hrad _).mp (hcoord i)
  let v : Fin r → Fˣ := fun i => (w i)⁻¹
  have hvt (i : Fin r) : v i ^ n = t i / δ := by
    simp only [v, inv_pow, hw i, inv_div]
    rfl
  have htv : t = (fun _ => δ) * v ^ n := by
    funext i
    rw [Pi.mul_apply, Pi.pow_apply, hvt i, mul_div_cancel]
  have hδU : δ ∈ FML.unitGroup F := by
    apply Subgroup.zpow_mem
    rw [diagonalDeterminant_apply]
    exact Subgroup.prod_mem _ fun i _ => htU i
  have hvU (i : Fin r) : v i ∈ FML.unitGroup F := by
    apply mem_unitGroup_of_pow_mem hn0
    rw [hvt i]
    exact div_mem (htU i) hδU
  have hδR : (fun _ : Fin r => δ) ∈ torusRadical H c := by
    have h : (fun _ : Fin r => δ) = t * (v ^ n)⁻¹ := by rw [htv, mul_inv_cancel_right]
    rw [h]
    exact mul_mem htR (inv_mem (pow_mem_torusRadical H c n hA v))
  have hδC : sectionMap σ (diagonalUnits fun _ : Fin r => δ) ∈ Subgroup.center σ.Extension :=
    (scalarLift_mem_center_iff σ H c hσ n hn hA _ δ (diagonalUnits_const_eq_scalar δ)).mpr hδR
  let zδ : Subgroup.center (leviPreimage (singletons r) σ) :=
    ⟨torusSection σ (fun _ => δ), Subgroup.mem_center_iff.mpr fun g =>
      Subtype.ext (Subgroup.mem_center_iff.mp hδC (g : σ.Extension))⟩
  let zv := kpTorusPowerSection σ H c n hA hσ v
  have hδr : sectionMap σ (diagonalUnits fun _ : Fin r => δ) ∈ D.lift.range :=
    sectionMap_diagonalUnits_mem_range σ D hn hD fun _ => hδU
  have hvr : sectionMap σ (diagonalUnits (v ^ n)) ∈ D.lift.range :=
    sectionMap_diagonalUnits_mem_range σ D hn hD fun i => pow_mem (hvU i) n
  have hδ1 : ω zδ = 1 := hnorm zδ hδC hδr
  have hv1 : ω zv = 1 := hunr v hvU
  have hzeq : z * (zδ * zv)⁻¹ = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    refine eq_one_of_mem_range_of_projection_eq_one σ D ?_ ?_
    · exact D.lift.range.mul_mem hz (D.lift.range.inv_mem (D.lift.range.mul_mem hδr hvr))
    · have hu : torusUnits σ ((z * (zδ * zv)⁻¹ : Subgroup.center _) :
          leviPreimage (singletons r) σ) = 1 := by
        have hzδ : torusUnits σ (zδ : leviPreimage (singletons r) σ) = fun _ => δ :=
          torusUnits_torusSection σ _
        have hzv : torusUnits σ (zv : leviPreimage (singletons r) σ) = v ^ n :=
          (torusUnits_eq_iff σ _ _).mpr rfl
        rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul, map_mul, map_inv, map_mul,
          hzδ, hzv, ← ht_def, ← htv, mul_inv_cancel]
      have h := (torusUnits_eq_iff σ _ 1).mp hu
      rw [map_one] at h
      exact h
  rw [mul_inv_eq_one.mp hzeq, map_mul, hδ1, hv1, one_mul]

end Cover

section Canonical

open ValuativeRel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hσ in
/-- Kazhdan–Patterson §I.1 with Proposition 0.3.1: for the tame Hilbert symbol, the tame inducing
subgroup is a maximal commutative subgroup of the covered torus. -/
theorem isMaximalCommutative_kpTameInducingSubgroup [NeZero n] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (htame : (n : 𝓀[F]) ≠ 0) : IsMaximalCommutative (kpTameInducingSubgroup σ c) := by
  rw [kpTameInducingSubgroup_eq_comap]
  exact isMaximalCommutative_comap_torusUnits σ H c hσ
    (kp_tame_diagonal_maximal_isotropic hζ H hH htame r c)

include hσ in
/-- Kazhdan–Patterson §I.1, the canonical extension: an unramified normalized genuine central
character has exactly one extension to the tame inducing subgroup that is trivial on the part in
the lifted integral subgroup. -/
theorem existsUnique_isCanonicalTame
    (hmax : IsMaximalCommutative (kpTameInducingSubgroup σ c))
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ v : Fˣ, v ^ n = a)
    (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (ω : Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ)
    (hωε : ∀ a, ω ⟨leviCoefficientInclusion σ (singletons r) a,
      leviPreimageCoefficientInclusion_mem_center (singletons r) σ a⟩ = ε.val a)
    (hunr : IsKPUnramifiedCentralCharacter σ H c hA hσ ω)
    (hnorm : IsKPNormalizedCentralCharacter σ D ω) :
    ∃! P : KPPrincipalSeriesCharacter σ D ε, P.centralCharacter = ω ∧ P.IsCanonicalTame σ D c := by
  let Ω := kpTameInducingSubgroup σ c
  let ι : Subgroup.center (leviPreimage (singletons r) σ) →* Ω :=
    Subgroup.inclusion hmax.center_le
  let J : Subgroup Ω := D.lift.range.comap ((leviPreimage (singletons r) σ).subtype.comp Ω.subtype)
  have hι : ∀ z g, ι z * g = g * ι z := fun z g =>
    Subtype.ext (Subgroup.mem_center_iff.mp z.property (g : leviPreimage (singletons r) σ)).symm
  have hgen : ∀ g : Ω, ∃ z, ∃ k ∈ J, g = ι z * k := by
    intro g
    obtain ⟨z, hz, u, hu, hg⟩ :=
      exists_mem_center_mul_torusSection σ H c hA hσ hskew g.property
    exact ⟨⟨z, hz⟩, ⟨torusSection σ u, torusSection_mem_kpTameInducingSubgroup σ c hu⟩,
      sectionMap_diagonalUnits_mem_range σ D hn hD hu, Subtype.ext hg⟩
  have hω : ∀ z, ι z ∈ J → ω z = 1 := fun z hz =>
    centralCharacter_eq_one_of_mem_range σ D hn H c hA hσ hskew hrad hD hunr hnorm z hz
  obtain ⟨χ, ⟨hχι, hχJ⟩, huniq⟩ := exists_unique_extension_of_central_mul ι hι J hgen ω hω
  have hcont : letI := D.topology; Continuous χ := by
    let := D.topology
    have := D.isTopologicalGroup
    apply Weil.continuous_of_open_kernel
    refine Subgroup.isOpen_mono (H₁ := J) (fun k hk => hχJ k hk) ?_
    exact (hD.compact_open.2).preimage (continuous_subtype_val.comp continuous_subtype_val)
  refine ⟨⟨Ω, hmax, χ, hcont, fun a => (DFunLike.congr_fun hχι _).trans (hωε a)⟩,
    ⟨hχι, rfl, fun x hx => hχJ x hx⟩, ?_⟩
  rintro ⟨S, hS, χ', hc', hco'⟩ ⟨hcent, hsub, htriv⟩
  change S = Ω at hsub
  subst hsub
  have h : χ' = χ := huniq χ' ⟨hcent, htriv⟩
  subst h
  rfl

end Canonical

end Langlands.KazhdanPatterson
