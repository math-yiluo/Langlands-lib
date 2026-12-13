import Langlands.Group.GL.OneBlockShape
import Langlands.Covering.KazhdanPatterson.KPBlockJacquetPowerComparison
import Langlands.Covering.KazhdanPatterson.KPRankOneLiftNormalization
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure

/-! # Central indices for the tensor character formula -/

noncomputable section

namespace Langlands.KazhdanPatterson.TensorCharacter

open GeneralLinear (BlockShape scalar determinant)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection projection_surjective sectionMap)

attribute [local instance] trivialCoefficientAction


variable {F : Type} [Field F] {n r : ℕ}

private abbrev powers (F : Type) [Field F] (n : ℕ) := (powMonoidHom (α := Fˣ) n).range
private abbrev Classes (F : Type) [Field F] (n : ℕ) := Fˣ ⧸ powers F n
private abbrev q (F : Type) [Field F] (n : ℕ) := QuotientGroup.mk' (powers F n)

private theorem scalar_ker (hn : 0 < n) {ζ : Fˣ} (hζ : IsPrimitiveRoot ζ n)
    (s : ℕ) (c : ℤ) (x : Fˣ) :
    q F n (x ^ scalarCenterExponent n s c) = 1 ↔ x ∈ powers F (kpCenterDegree s n c) := by
  let d := kpCenterDegree s n c
  let m := scalarCenterExponent n s c
  have hd : d ∣ n := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _)
  have he : n = d * m := (Nat.mul_div_cancel' hd).symm
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => hn.ne' (by rw [he, h, mul_zero]))
  have hg : Int.gcd (n : ℤ) (m : ℤ) = m := by
    change Nat.gcd (Int.natAbs (n : ℤ)) (Int.natAbs (m : ℤ)) = m
    simp only [Int.natAbs_natCast]
    exact Nat.gcd_eq_right (dvd_of_mul_left_eq d he.symm)
  change (QuotientGroup.mk' (powers F n)) (x ^ m) = 1 ↔ ∃ z, z ^ d = x
  refine (QuotientGroup.eq_one_iff (x ^ m) (N := powers F n)).trans ?_
  change (∃ z, z ^ n = x ^ m) ↔ _
  rw [← zpow_natCast x m, exists_pow_eq_zpow_iff n hn hζ, hg,
    show n / m = d by rw [he, Nat.mul_div_cancel _ hm]]

private theorem trivial_of_blocks {Q : Type} [CommGroup Q] (B : BlockShape r) (c : ℤ) (t : Q)
    (h : ∀ i, t ^ B.size i = 1) (he : t ^ ((r : ℤ) - 1 + 2 * r * c) = 1) : t = 1 := by
  have hr : t ^ r = 1 := by
    rw [← B.sum_eq, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_eq_one fun i _ => h i
  rw [show (r : ℤ) - 1 + 2 * r * c = r * (1 + 2 * c) - 1 by ring,
    zpow_sub_one, zpow_mul, zpow_natCast, hr, one_zpow, one_mul, inv_eq_one] at he
  exact he

private theorem scalar_ker_blocks (hn : 0 < n) {ζ : Fˣ} (hζ : IsPrimitiveRoot ζ n)
    (B : BlockShape r) (c : ℤ) (x : Fˣ) :
    (∀ i, q F n ((x ^ scalarCenterExponent n r c) ^ B.size i) = 1) ↔
      x ∈ powers F (kpCenterDegree r n c) := by
  rw [← scalar_ker hn hζ]
  let a := x ^ scalarCenterExponent n r c
  change (∀ i, q F n (a ^ B.size i) = 1) ↔ q F n a = 1
  simp only [map_pow]
  refine ⟨fun h => ?_, fun h i => by rw [h, one_pow]⟩
  apply trivial_of_blocks B c _ h
  refine (map_zpow (q F n) a ((r : ℤ) - 1 + 2 * r * c)).symm.trans ?_
  apply (QuotientGroup.eq_one_iff _).mpr
  exact (exists_pow_eq_zpow_iff n hn hζ _ a).mpr ⟨x, rfl⟩


variable (B : BlockShape r)

private def classesMap (n : ℕ) : B.Levi F →* (Fin B.length → Classes F n) :=
  MonoidHom.pi fun i => (q F n).comp (determinant.comp (Pi.evalMonoidHom _ i))

private theorem classesMap_surjective (n : ℕ) : Function.Surjective (classesMap (F := F) B n) := by
  intro a
  choose x hx using fun i => QuotientGroup.mk'_surjective (powers F n) (a i)
  refine ⟨fun i => diagonalUnits (Pi.mulSingle (⟨0, B.positive i⟩ : Fin (B.size i)) (x i)), ?_⟩
  funext i
  change q F n (determinant (diagonalUnits _)) = a i
  rw [determinant_diagonalUnits, diagonalDeterminant_apply, Fintype.prod_pi_mulSingle']
  exact hx i

private theorem classesMap_ker (n : ℕ) :
    (classesMap (F := F) B n).ker = (blockPowerQuotientMap (F := F) B n).ker := by
  ext g
  rw [mem_blockPowerQuotientMap_ker_iff, MonoidHom.mem_ker, funext_iff]
  exact forall_congr' fun i => QuotientGroup.eq_one_iff _

set_option backward.isDefEq.respectTransparency.types false in
private theorem count_projection {X U : Type} [Group X] [Group U]
    (P : X →* B.Levi F) (hP : Function.Surjective P) (p : U →* (Fin B.length → Classes F n))
    (Z : Subgroup X) (hZ : Z.map ((classesMap (F := F) B n).comp P) = (MonoidHom.range (N := Fin B.length → Classes F n) p)) :
    (Z ⊔ (blockPowerQuotientMap (F := F) B n).ker.comap P).index * p.ker.index =
      Nat.card (Fin B.length → Classes F n) := by
  have hk : ((classesMap (F := F) B n).comp P).ker = (blockPowerQuotientMap (F := F) B n).ker.comap P := by
    rw [← classesMap_ker]
    rfl
  have hs : Function.Surjective ((classesMap (F := F) B n).comp P) := by
    intro a
    obtain ⟨g, rfl⟩ := classesMap_surjective B n a
    obtain ⟨x, rfl⟩ := hP g
    exact ⟨x, rfl⟩
  have he := (Z.map (N := Fin B.length → Classes F n) ((classesMap (F := F) B n).comp P)).index_mul_card
  rw [Subgroup.index_map, MonoidHom.range_eq_top_of_surjective (N := Fin B.length → Classes F n) ((classesMap (F := F) B n).comp P) hs, Subgroup.index_top,
    mul_one, hk, hZ] at he
  rw [Subgroup.index_ker (G := U) (G' := Fin B.length → Classes F n) p]
  exact he

variable [NeZero n] {ζ : Fˣ} (hζ : IsPrimitiveRoot ζ n)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

set_option quotPrecheck false
local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "κ" => fun i => K (B.size i)
local notation "N̂" => blockCoverPowerSubgroup B n κ H c
local notation "Ẑ" => Subgroup.pi Set.univ fun i => Subgroup.center ((G) (B.size i)).Extension
local notation "N₀" => coveredLeviPowerSubgroup B n ((G) r)
local notation "Z" => coveredLeviAmbientCenter B ((G) r)

variable (hz : ∀ s, 0 < s → ∀ x : ((K s).pointwiseMul (determinantTwist H c)).Extension,
    x ∈ Subgroup.center _ ↔ ∃ u : Fˣ, x.right = scalar (u ^ scalarCenterExponent n s c))

set_option maxHeartbeats 1000000 in
include hζ hz in
private theorem ambient_count (hr : 0 < r) :
    (Z ⊔ N₀).index * (powers F (kpCenterDegree r n c)).index =
      Nat.card (Fin B.length → Classes F n) := by
  let P := coveredLeviBlockProjection B ((G) r)
  let f := (classesMap (F := F) B n).comp P
  let p : Fˣ →* (Fin B.length → Classes F n) := MonoidHom.pi fun i =>
    (q F n).comp ((powMonoidHom (B.size i)).comp (powMonoidHom (scalarCenterExponent n r c)))
  have hp : p.ker = powers F (kpCenterDegree r n c) := by
    ext x
    rw [MonoidHom.mem_ker, funext_iff]
    exact scalar_ker_blocks (NeZero.pos n) hζ B c x
  rw [← hp]
  refine count_projection B P (coveredLeviBlockProjection_surjective ((G) r) B) p (Z) ?_
  have he (z : leviPreimage B ((G) r)) (u : Fˣ)
      (hu : z.val.right = scalar (u ^ scalarCenterExponent n r c)) : f z = p u := by
    have hb : P z = fun _ => scalar (u ^ scalarCenterExponent n r c) := by
      apply B.leviEmbedding_injective F
      exact (leviEmbedding_coveredLeviBlockProjection B ((G) r) z).trans
        (hu.trans (B.leviEmbedding_diagonalScalar F _).symm)
    funext i
    change q F n (determinant (P z i)) = q F n ((u ^ scalarCenterExponent n r c) ^ B.size i)
    rw [hb, determinant_scalar_eq_pow]
  apply le_antisymm
  · rintro _ ⟨z, hz', rfl⟩
    obtain ⟨u, hu⟩ := (hz r hr z.val).mp hz'
    exact ⟨u, (he z u hu).symm⟩
  · rintro _ ⟨u, rfl⟩
    let x := sectionMap ((G) r) (scalar (u ^ scalarCenterExponent n r c))
    have hx := (hz r hr x).mpr ⟨u, rfl⟩
    let z : leviPreimage B ((G) r) := ⟨x, center_le_leviPreimage B ((G) r) hx⟩
    exact ⟨z, hx, he z u rfl⟩

set_option maxHeartbeats 1000000 in
include hζ hz in
private theorem blocks_count :
    (Ẑ ⊔ N̂).index * (∏ i, (powers F (kpCenterDegree (B.size i) n c)).index) =
      Nat.card (Fin B.length → Classes F n) := by
  let P := blockCoverProjection B κ H c
  let f := (classesMap (F := F) B n).comp P
  let p : (Fin B.length → Fˣ) →* (Fin B.length → Classes F n) := MonoidHom.pi fun i =>
    (q F n).comp ((powMonoidHom (B.size i)).comp
      ((powMonoidHom (scalarCenterExponent n (B.size i) c)).comp (Pi.evalMonoidHom _ i)))
  have hp : p.ker = Subgroup.pi Set.univ (fun i => powers F (kpCenterDegree (B.size i) n c)) := by
    ext x
    rw [MonoidHom.mem_ker, funext_iff, Subgroup.mem_pi]
    simp only [Set.mem_univ, true_implies]
    refine forall_congr' fun i => ?_
    have h := scalar_ker_blocks (NeZero.pos n) hζ (CuspidalSupport.LeviAdmissibility.oneBlock (B.size i) (B.positive i)) c (x i)
    exact ⟨fun h₁ => h.mp fun _ => h₁, fun h₁ => h.mpr h₁ ⟨0, Nat.one_pos⟩⟩
  have hP : Function.Surjective P := fun g => ⟨fun i => sectionMap ((G) (B.size i)) (g i), rfl⟩
  rw [← Subgroup.index_pi, ← hp]
  refine count_projection B P hP p (Ẑ) ?_
  have he (z : ∀ i, ((G) (B.size i)).Extension) (u : Fin B.length → Fˣ)
      (hu : ∀ i, (z i).right = scalar (u i ^ scalarCenterExponent n (B.size i) c)) : f z = p u := by
    funext i
    change q F n (determinant (z i).right) = q F n ((u i ^ scalarCenterExponent n (B.size i) c) ^ B.size i)
    rw [hu, determinant_scalar_eq_pow]
  apply le_antisymm
  · rintro _ ⟨z, hz', rfl⟩
    choose u hu using fun i => (hz _ (B.positive i) (z i)).mp (hz' i (Set.mem_univ i))
    exact ⟨u, (he z u hu).symm⟩
  · rintro _ ⟨u, rfl⟩
    let z := fun i => sectionMap ((G) (B.size i)) (scalar (u i ^ scalarCenterExponent n (B.size i) c))
    exact ⟨z, fun i _ => (hz _ (B.positive i) _).mpr ⟨u i, rfl⟩, he z u fun _ => rfl⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]

private theorem degree (hroot : (primitiveRoots n F).Nonempty) (s : ℕ) (c : ℤ) :
    0 < kpLocalDegreeFactor F (kpCenterDegree s n c) ∧
    ((powers F (kpCenterDegree s n c)).index : ℝ) = kpLocalDegreeFactor F (kpCenterDegree s n c) ^ 2 := by
  let d := kpCenterDegree s n c
  have hd : d ∣ n := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _)
  have hd' := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  have : NeZero d := ⟨hd'.ne'⟩
  have hdF : (d : F) ≠ 0 := by exact_mod_cast hd'.ne'
  obtain ⟨z, hz⟩ := hroot
  have hcard := ((mem_primitiveRoots (NeZero.pos n)).mp hz).pow (NeZero.pos n)
    (Nat.div_mul_cancel hd).symm
  let A := LocalField.residueNormalizedAbsoluteValue F
  have ha := A.pos hdF
  have hi : ((powers F d).index : ℝ) = d * (d : ℝ) / A (d : F) := by
    simpa only [hcard.card_rootsOfUnity] using (kpLocalUnitPowerIndex F d hdF).2.2.2
  change 0 < (d : ℝ) * A (d : F) ^ (-(1 / 2 : ℝ)) ∧
    ((powers F d).index : ℝ) = ((d : ℝ) * A (d : F) ^ (-(1 / 2 : ℝ))) ^ 2
  rw [hi, Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow, mul_pow, inv_pow, Real.sq_sqrt ha.le,
    sq, div_eq_mul_inv]
  exact ⟨by positivity, rfl⟩

private theorem ratio {k d a : ℕ} (hk : 0 < k) (hs : k * k = d * a)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : (d : ℝ) * y ^ 2 = a * x ^ 2) :
    (k : ℝ) * (x / y) = d := by
  rw [← mul_div_assoc, div_eq_iff hy.ne']
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  have hs' : (k : ℝ) * k = d * (a : ℝ) := by exact_mod_cast hs
  rw [mul_pow, mul_pow, sq (k : ℝ), hs', mul_assoc, ← h, ← mul_assoc, ← sq]

set_option maxHeartbeats 1200000 in
/-- The two indices in the finite-copy comparison give the character multiplier. -/
theorem multiplier (hroot : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hG : ∀ (s : ℕ) (t v : Fin s → Fˣ),
      (K s).pointwiseMul (determinantTwist H c) (diagonalUnits t, diagonalUnits v) =
        torusPairing H c t v)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ v : Fˣ, v ^ n = a)
    (hr : 0 < r) {k : ℕ} (hk : 0 < k) (hs : k * k = (Z ⊔ N₀).index * (Ẑ ⊔ N̂).index) :
    (k : ℝ) * ((∏ i, kpLocalDegreeFactor F (kpCenterDegree (B.size i) n c)) /
      kpLocalDegreeFactor F (kpCenterDegree r n c)) = (Z ⊔ N₀).index := by
  obtain ⟨z, hz'⟩ := id hroot
  have hz₀ := (mem_primitiveRoots (NeZero.pos n)).mp hz'
  have hu : IsPrimitiveRoot (Units.mk0 z (hz₀.ne_zero (NeZero.ne n))) n :=
    IsPrimitiveRoot.coe_units_iff.mp hz₀
  have hc := fun s hs => cover_mem_center_iff_scalarCenterExponent ((G) s) H c (hG s) hs
    hskew n (NeZero.pos n) hn (fun a => Subtype.ext a.property) hrad hu
  have he := (ambient_count B hu K H c hc hr).trans (blocks_count B hu K H c hc).symm
  apply ratio hk hs (Finset.prod_pos fun i _ => (degree hroot (B.size i) c).1) (degree hroot r c).1
  have he' := congrArg (Nat.cast : ℕ → ℝ) he
  simp only [Nat.cast_mul, Nat.cast_prod, fun s => (degree hroot s c).2, Finset.prod_pow] at he'
  exact he'

end Langlands.KazhdanPatterson.TensorCharacter
