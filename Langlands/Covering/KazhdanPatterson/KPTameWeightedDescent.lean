import Langlands.Covering.KazhdanPatterson.KPLeviChamberComparison
import Langlands.Covering.KazhdanPatterson.KPIntegralJordanSupport
import Langlands.Covering.KazhdanPatterson.KPCoprimePowerUnitIdentity
import Langlands.Group.GL.ParabolicQuotient

/-! # Relative block translations in the tame unit orbital integrand -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Langlands.KazhdanPatterson.KPLeviClass

open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open GeneralLinearGroup (integralSubgroup)
open CharZeroLocalField (residueChar residueChar_prime)
open Filter _root_.Algebra
open scoped Classical _root_.Topology

variable {r n : ℕ} {c : ℤ} (B : BlockShape (r+1))
  {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
local notation "I" => Fin B.length
local notation "G" => GeneralLinear (r+1) F
local notation "K" => integralSubgroup (Fin (r+1)) (FML.ringOfIntegers F)
local notation "ι" => B.leviEmbedding F
local notation "p" => residueChar F

/-- Right invariance by the integral subgroup and vanishing on every proper
Levi obtained by grouping the given blocks into two nonempty parts. -/
def IsOrbitalWeight (w : G → ℂ) : Prop :=
  (∀ z k : G, k ∈ K → w (z * k) = w z) ∧
  ∀ (z : G) (S : Set I), S.Nonempty → Sᶜ.Nonempty →
    (∀ i j : I, ∀ a b, z (B.index i a) (B.index j b) ≠ 0 → (i ∈ S ↔ j ∈ S)) → w z = 0

private theorem primary_part {x s : B.Levi F} {u : G} (hx : KPPrimaryLevi B x)
    (h : IsTopologicalJordanDecomposition p (ι x) (ι s) u) : KPPrimaryLevi B s := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  obtain ⟨m, hm, hpm, hs⟩ := h.2.2.1
  have ht := h.tendsto_part (residueChar_prime F).pos hm hpm hs
  let A := F[(ι x).val]
  have hc : IsClosed (A : Set (Matrix (Fin (r+1)) (Fin (r+1)) F)) :=
    A.toSubmodule.closed_of_finiteDimensional
  have hmem : (ι s).val ∈ F[(ι x).val] := by
    apply hc.mem_of_tendsto ((Units.continuous_val.tendsto _).comp ht)
    refine Eventually.of_forall fun j => ?_
    change ((ι x) ^ (p ^ (m.totient * j))).val ∈ F[(ι x).val]
    rw [Units.val_pow_eq_pow_val]
    exact pow_mem (self_mem_adjoin_singleton F _) _
  rw [adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨P, hP⟩ := hmem
  intro i
  apply (hx i).of_mem
  rw [adjoin_singleton_eq_range_aeval]
  exact ⟨P, levi_aeval_block B (x := x) (y := s) («p» := P) hP i⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem integral_translate [NeZero n] {x : B.Levi F} (hx : ι x ∈ K)
    (a : I → rootsOfUnity n F) : ι (translate B x a) ∈ K := by
  unfold translate
  rw [map_mul]
  refine (K).mul_mem ?_ hx
  let d := fun i : Fin (r+1) => (a (B.coordinateBlock i)).val
  have hd : diagonalUnits d = B.blockScalar F (fun i => (a i).val) := by
    apply Units.ext
    rw [B.coe_blockScalar]
    rfl
  change B.blockScalar F _ ∈ K
  rw [← hd, diagonalUnits_mem_integralSubgroup_iff]
  intro i
  apply mem_unitGroup_of_pow_mem (NeZero.ne n)
  rw [show d i ^ n = 1 from (mem_rootsOfUnity ..).mp (a (B.coordinateBlock i)).property]
  exact Subgroup.one_mem _

private theorem jordan_translate {x s : B.Levi F} {u : G}
    (h : IsTopologicalJordanDecomposition p (ι x) (ι s) u)
    (hn : n.Coprime p) [NeZero n] (a : I → rootsOfUnity n F) :
    IsTopologicalJordanDecomposition p (ι (translate B x a)) (ι (translate B s a)) u := by
  let t := B.blockScalarLevi F (fun i => (a i).val)
  have ht (y : B.Levi F) : Commute (ι t) (ι y) :=
    (show Commute t y from (Subgroup.mem_center_iff.mp (B.blockScalarLevi_mem_center F _) y).symm).map ι
  have hu : Commute (ι t) u := by
    rw [show u = (ι s)⁻¹ * ι x by rw [h.1, inv_mul_cancel_left]]
    exact (ht s).inv_right.mul_right (ht x)
  obtain ⟨m, hm, hpm, hs⟩ := h.2.2.1
  refine ⟨?_, ?_, ⟨n * m, Nat.mul_pos (NeZero.pos n) hm, hn.symm.mul_right hpm, ?_⟩, h.2.2.2⟩
  · rw [translate, translate, map_mul, map_mul, h.1, mul_assoc]
  · rw [translate, map_mul]
    exact hu.mul_left h.2.1
  · rw [pow_mul, ← map_pow, translate_pow, map_pow, pow_right_comm, hs, one_pow]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem commute_aligned {s : B.Levi F} (ha : IsAligned B n s) {z : G}
    (hz : Commute z ((ι s) ^ n)) : Commute z (ι s) :=
  Units.ext (commute_of_mem_adjoin_singleton_of_commute ha
    (show Commute z.val ((ι s) ^ n).val from congrArg Units.val hz.eq)).eq

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem conj_pow' (z u : G) (m : ℕ) : (z⁻¹ * u * z) ^ m = z⁻¹ * u ^ m * z := by
  simpa only [MulAut.conj_apply, inv_inv] using (map_pow (MulAut.conj z⁻¹) u m).symm

/-- At an aligned torsion part the integral supports of a matrix and its
power agree on all conjugates. -/
theorem integral_pow_iff_of_aligned {g s u : G} (hg : g ∈ K)
    (h : IsTopologicalJordanDecomposition p g s u) (hn : n.Coprime p)
    (ha : ∀ z : G, Commute z (s ^ n) → Commute z s) (y : G) :
    y⁻¹ * g ^ n * y ∈ K ↔ y⁻¹ * g * y ∈ K := by
  rw [kpIntegralJordanSupport _ _ _ _ ((K).pow_mem hg n) (h.pow n),
    kpIntegralJordanSupport _ _ _ _ hg h]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, hu, hk⟩
    refine ⟨z, ha z hz, ?_, hk⟩
    let J : OpenSubgroup G := ⟨K, GeneralLinearGroup.isOpen_integralSubgroup _ _
      (Valuation.isOpen_integer (v := ValuativeRel.valuation F))⟩
    have hc : Continuous (fun t : G => z⁻¹ * t * z) := by fun_prop
    have ht := (hc.tendsto 1).comp h.2.2.2
    simp only [Function.comp_def, mul_one, inv_mul_cancel] at ht
    have ht' : Tendsto (fun j : ℕ => (z⁻¹ * u * z) ^ (p ^ j)) atTop (𝓝 1) := by
      simpa only [conj_pow'] using ht
    exact (pow_mem_openSubgroup_iff_of_tendsto_coprime J hn ht').mp (by
      rw [conj_pow']; exact hu)
  · rintro ⟨z, hz, hu, hk⟩
    exact ⟨z, hz.pow_right _, by rw [← conj_pow']; exact (K).pow_mem hu _, hk⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem ratio_of_commute {s : B.Levi F} {a b : I → rootsOfUnity n F}
    (ha : IsAligned B n (translate B s a)) {z : G} (hz : Commute z (ι (translate B s b)))
    {i j : I} {l m} (hne : z (B.index i l) (B.index j m) ≠ 0) : b i / a i = b j / a j := by
  have hza : Commute z (ι (translate B s a)) := by
    apply commute_aligned B ha
    rw [← map_pow, translate_pow, ← translate_pow B s b, map_pow]
    exact hz.pow_right n
  have hc := (hz.mul_right hza.inv_right).symm
  rw [← div_eq_mul_inv, ← map_div, translate, translate, mul_div_mul_right_eq_div, ← map_div] at hc
  let d := fun k : I => (b k).val / (a k).val
  change Commute (B.blockScalar F d) z at hc
  have he := congrArg (fun y : G => y (B.index i l) (B.index j m)) hc.eq
  rw [B.blockScalar_mul_apply, B.mul_blockScalar_apply, mul_comm] at he
  exact Subtype.ext (Units.ext (mul_left_cancel₀ hne he))

variable [NeZero n]

theorem IsOrbitalWeight.zero_of_unaligned {x s : B.Levi F} {u : G}
    (hx : ι x ∈ K) (h : IsTopologicalJordanDecomposition p (ι x) (ι s) u)
    (hn : n.Coprime p) {i : I} {a b : relativeRoots B i n F}
    (ha : IsAligned B n (translate B s a.val)) (hb : b ≠ a)
    {w : G → ℂ} (hw : IsOrbitalWeight B w) (y : G)
    (hy : y⁻¹ * ι (translate B x b.val) * y ∈ K) : w y = 0 := by
  obtain ⟨z, hz, -, k, hk, rfl⟩ :=
    (kpIntegralJordanSupport _ _ _ _ (integral_translate B hx b.val)
      (jordan_translate B h hn b.val)).mp hy
  rw [hw.1 z k hk]
  let S := {j : I | b.val j / a.val j = 1}
  refine hw.2 z S ⟨i, by simp [S, a.property, b.property]⟩ ?_ ?_
  · by_contra he
    apply hb
    exact Subtype.ext (funext fun j => div_eq_one.mp (show j ∈ S from
      by_contra fun hj => he ⟨j, hj⟩))
  · intro j l v t hne
    change b.val j / a.val j = 1 ↔ b.val l / a.val l = 1
    rw [ratio_of_commute B ha hz hne]

variable [CharZero F]

/-- The topological torsion part can be aligned simultaneously across the
blocks by one tuple of roots of unity modulo diagonal translation. -/
theorem exists_tame_aligned (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n (r+1) c) {x : B.Levi F}
    (hx : KPPrimaryLevi B x) (hK : ι x ∈ K) (i : I) :
    ∃ (s : B.Levi F) (u : G) (a : relativeRoots B i n F),
      IsTopologicalJordanDecomposition p (ι x) (ι s) u ∧ IsAligned B n (translate B s a.val) := by
  obtain ⟨t, -, u, -, h⟩ := exists_integral_topologicalJordanDecomposition _ hK
  have ht := ((h.mem_subgroup_iff (residueChar_prime F).pos (B.leviSubgroup F)
    (B.isClosed_leviSubgroup F)).mp ⟨x, rfl⟩).1
  obtain ⟨s, rfl⟩ := ht
  obtain ⟨a, ha⟩ := (primary_part B hx h).exists_aligned_relative B hζ h1 i
  exact ⟨s, u, a, h, ha⟩

open NormalizedTwoCocycle.Extension (projection sectionMap)
open private kpCoveredIntegralUnitFunction_star_eq from
  Langlands.Covering.KazhdanPatterson.KPCoprimePowerUnitIdentity
attribute [local instance] trivialCoefficientAction

variable (hnF : (n : F) ≠ 0) (κ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F)
local notation "τ" => CentralTwoCocycle.pointwiseMul κ (determinantTwist (r := r+1) H c)
variable (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist (r := r+1) H c))))
  (ε : rootsOfUnity n F →* ℂˣ)

omit [CharZero F] in
theorem covered_unit_of_aligned (hD : D.base.toSubgroup = K) (ho : Odd n)
    {x s : B.Levi F} {u : G} (hx : ι x ∈ K)
    (h : IsTopologicalJordanDecomposition p (ι x) (ι s) u) (hn : n.Coprime p)
    {a : I → rootsOfUnity n F} (ha : IsAligned B n (translate B s a)) (y : G) :
    kpCoveredIntegralUnitFunction τ D ε
      ((sectionMap τ y)⁻¹ * kpTwistedStarMap hnF κ H c (ι x) * sectionMap τ y) =
    kpIntegralUnitFunction (y⁻¹ * ι (translate B x a) * y) := by
  have hd (g : G) : g ∈ D.base ↔ g ∈ K := by
    change g ∈ D.base.toSubgroup ↔ _
    rw [hD]
  have ht := integral_translate B hx a
  have he : kpTwistedStarMap hnF κ H c (ι x) = kpTwistedStarMap hnF κ H c (ι (translate B x a)) := by
    refine (kpTwistedStarMap_eq_split_pow_of_odd hnF ho κ H c D ⟨_, (hd _).mpr hx⟩).trans ?_
    refine Eq.trans ?_ (kpTwistedStarMap_eq_split_pow_of_odd hnF ho κ H c D ⟨_, (hd _).mpr ht⟩).symm
    apply congrArg D.lift
    apply Subtype.ext
    change (ι x) ^ n = (ι (translate B x a)) ^ n
    rw [← map_pow, ← map_pow, translate_pow]
  rw [he, ← kpTwistedStarMap_conj]
  apply kpCoveredIntegralUnitFunction_star_eq hnF κ H c D hD ε
  · rw [hd, hd, conj_pow']
    exact integral_pow_iff_of_aligned ht (jordan_translate B h hn a) hn
      (fun _ hz => commute_aligned B ha hz) y
  · exact fun hk => kpTwistedStarMap_eq_split_pow_of_odd hnF ho κ H c D ⟨_, hk⟩

/-- The translate is independent of the argument and the weight. -/
theorem exists_weighted_translate (hD : D.base.toSubgroup = K) (ho : Odd n)
    (hn : n.Coprime p) (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n (r+1) c) {x : B.Levi F}
    (hx : KPPrimaryLevi B x) (hK : ι x ∈ K) (i : I) :
    ∃ a : relativeRoots B i n F, ∀ w : G → ℂ, IsOrbitalWeight B w →
      ∀ (b : relativeRoots B i n F) (y : G),
        kpIntegralUnitFunction (y⁻¹ * ι (translate B x b.val) * y) * w y =
          if b = a then kpCoveredIntegralUnitFunction τ D ε
            ((sectionMap τ y)⁻¹ * kpTwistedStarMap hnF κ H c (ι x) * sectionMap τ y) * w y else 0 := by
  obtain ⟨s, u, a, h, ha⟩ := exists_tame_aligned B hζ h1 hx hK i
  refine ⟨a, ?_⟩
  intro w hw b y
  split
  · subst b
    rw [covered_unit_of_aligned B hnF κ H D ε hD ho hK h hn ha]
  · rename_i hb
    unfold kpIntegralUnitFunction
    split
    · rename_i hy
      rw [hw.zero_of_unaligned B hK h hn ha hb y hy, mul_zero]
    · exact zero_mul _

end Langlands.KazhdanPatterson.KPLeviClass
