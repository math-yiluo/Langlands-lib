import Langlands.BruhatTits.SpecialCompact.GeneralLinearBlockIwahoriStatement
import Langlands.Group.GL.BlockIwahoriBasis

/-! # The general congruence factorization in block matrix coordinates -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.BruhatTits.SpecialCompact.CongruenceGL

namespace Langlands.BruhatTits.SpecialCompact

private theorem mem_oppositeUnipotentSubgroup_of_weight {F : Type u} [Field F] {N : ℕ}
    (B : Langlands.GeneralLinear.BlockShape N) {g : Langlands.GeneralLinear N F}
    (hg : g ∈ blockUnipotentSubgroup F (-blockShapeWeight B)) :
    g ∈ B.oppositeUnipotentSubgroup F := by
  have h := (mem_blockUnipotentSubgroup F (-blockShapeWeight B)).mp hg
  rw [B.mem_oppositeUnipotentSubgroup_iff, B.mem_oppositeParabolic_iff]
  refine ⟨?_, ?_⟩
  · intro i j a b hij
    have hw := (blockShapeWeight_lt_iff B b a).2 hij
    rw [h _ _ (by simpa only [Pi.neg_apply, neg_le_neg_iff] using hw.le), Matrix.one_apply]
    exact ite_eq_right (by
      intro heq
      have he := congrArg (blockShapeWeight B) heq
      exact hw.ne he.symm)
  · intro i a b
    have hw := (blockShapeWeight_eq_iff B a b).2 (rfl : i = i)
    rw [h _ _ (by simpa only [Pi.neg_apply, neg_le_neg_iff] using hw.symm.le), Matrix.one_apply]
    simp only [(B.index i).injective.eq_iff]

private theorem pointMatrix_id (F : Type u) [Field F] (N : ℕ)
    (x : rationalPoints (groupScheme (Fin N) (CommRingCat.of F))) :
    pointMatrix (𝟙 (groupScheme (Fin N) (CommRingCat.of F))) x =
      rationalPointsEquiv N (CommRingCat.of F) x := by
  change rationalPointsEquiv N _ (x ≫ 𝟙 _) = _
  rw [Category.comp_id]

private theorem mem_identityLinearCongruence_iff
    (F : Type u) [Field F] [ValuativeRel F] (n a : ℕ)
    (x : rationalPoints (groupScheme (Fin (n + 1)) (CommRingCat.of F))) :
    x ∈ linearCongruence (𝟙 (groupScheme (Fin (n + 1)) (CommRingCat.of F)))
      (ValuativeRel.valuation F).integer.subtype
      (IsLocalRing.maximalIdeal (ValuativeRel.valuation F).integer ^ a) ↔
    rationalPointsEquiv (n + 1) (CommRingCat.of F) x ∈
      Conductor.principalLevelSubgroup F n a := by
  rw [mem_linearCongruence, pointMatrix_id]
  rfl

set_option maxHeartbeats 2000000 in
private theorem principalBlockComparison : GeneralLinearPrincipalBlockComparisonStatement.{u} := by
  intro F _ _ n B a ha
  dsimp only
  intro g hg
  let R := (ValuativeRel.valuation F).integer
  let I := IsLocalRing.maximalIdeal R ^ a
  let G := groupScheme (Fin (n + 1)) (CommRingCat.of F)
  let ρ : G ⟶ G := 𝟙 G
  let χ := blockShapeCocharacter B (CommRingCat.of F)
  let : IsClosedImmersion ρ.hom.hom.left := by
    change IsClosedImmersion (𝟙 G.X.left)
    infer_instance
  have hχ : χ ≫ ρ = diagonalCocharacter (Fin (n + 1))
      (CommRingCat.of F) (blockShapeWeight B) := Category.comp_id _
  change g ∈ linearCongruence ρ R.subtype I at hg
  obtain ⟨l, hl, m, hm, v, hv, heq⟩ :=
    exists_linearCongruence_triple ρ R.subtype I hχ (Ideal.pow_le_self ha.ne') hg
  refine ⟨l, m, v, hl, hm, hv, heq, ⟨(mem_identityLinearCongruence_iff F n a l).mp hl.1, ?_⟩,
    ⟨(mem_identityLinearCongruence_iff F n a m).mp hm.1, ?_⟩,
    ⟨(mem_identityLinearCongruence_iff F n a v).mp hv.1, ?_⟩⟩
  · have h := pointMatrix_mem_opposite_unipotent hχ hl.2
    change pointMatrix (𝟙 G) l ∈ _ at h
    rw [pointMatrix_id] at h
    exact mem_oppositeUnipotentSubgroup_of_weight B h
  · have h := pointMatrix_mem_centralizer hχ hm.2
    change pointMatrix (𝟙 G) m ∈ _ at h
    rwa [pointMatrix_id, blockLeviSubgroup_blockShapeWeight] at h
  · have h := pointMatrix_mem_unipotent hχ hv.2
    change pointMatrix (𝟙 G) v ∈ _ at h
    rwa [pointMatrix_id, blockUnipotentSubgroup_blockShapeWeight] at h

private theorem principalBlockFactorization_from_linearCongruence
    (F : Type u) [Field F] [ValuativeRel F] (n : ℕ)
    (B : Langlands.GeneralLinear.BlockShape (n + 1)) (a : ℕ) (ha : 0 < a) :
    Function.Bijective (B.iwahoriProduct F (Langlands.Conductor.principalLevelSubgroup F n a)) := by
  refine ⟨B.iwahoriProduct_injective F _, ?_⟩
  intro g
  let e := rationalPointsEquiv (n + 1) (CommRingCat.of F)
  have hg := (mem_identityLinearCongruence_iff F n a (e.symm g.val)).2
    (by
      change e (e.symm g.val) ∈ _
      simpa only [MulEquiv.apply_symm_apply] using g.property)
  obtain ⟨l, m, v, -, -, -, heq, hl, hm, hv⟩ :=
    principalBlockComparison F n B a ha (e.symm g.val) hg
  refine ⟨(⟨e l, hl⟩, ⟨e m, hm⟩, ⟨e v, hv⟩), ?_⟩
  apply Subtype.ext
  have := congrArg e heq
  simpa only [B.iwahoriProduct_val, map_mul, MulEquiv.apply_symm_apply] using this.symm

private def EntriesCongruent {F : Type u} [Field F] {N : ℕ}
    (O : Subring F) (I : Ideal O) (g : Langlands.GeneralLinear N F) : Prop :=
  ∀ x y, ∃ z : O, z ∈ I ∧ (z : F) = g x y - (1 : Matrix (Fin N) (Fin N) F) x y

private theorem entriesCongruent_blockScalar_conj {F : Type u} [Field F] {N : ℕ}
    (B : Langlands.GeneralLinear.BlockShape N) (O : Subring F) (I : Ideal O)
    (a : Fin B.length → Fˣ) (g : Langlands.GeneralLinear N F)
    (hratio : ∀ i j (x : Fin (B.size i)) (y : Fin (B.size j)), i ≠ j →
      g (B.index i x) (B.index j y) ≠ 0 → ((a i * (a j)⁻¹ : Fˣ) : F) ∈ O)
    (hg : EntriesCongruent O I g) :
    EntriesCongruent O I (B.blockScalar F a * g * (B.blockScalar F a)⁻¹) := by
  intro x y
  obtain ⟨⟨i, r⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨j, s⟩, rfl⟩ := B.indexEquiv.surjective y
  change ∃ z : O, z ∈ I ∧ (z : F) =
    (B.blockScalar F a * g * (B.blockScalar F a)⁻¹) (B.index i r) (B.index j s) -
      (1 : Matrix (Fin N) (Fin N) F) (B.index i r) (B.index j s)
  rw [B.blockScalar_conj_apply F a g i j r s]
  by_cases hij : i = j
  · subst j
    simpa only [mul_inv_cancel, Units.val_one, one_mul] using hg (B.index i r) (B.index i s)
  have hne : B.index i r ≠ B.index j s := fun h =>
    hij (congrArg Sigma.fst (B.indexEquiv.injective h))
  simp only [Matrix.one_apply, ite_eq_right hne, sub_zero]
  by_cases hzero : g (B.index i r) (B.index j s) = 0
  · exact ⟨0, I.zero_mem, by simp only [hzero, mul_zero, ZeroMemClass.coe_zero]⟩
  obtain ⟨z, hz, he⟩ := hg (B.index i r) (B.index j s)
  have he' : (z : F) = g (B.index i r) (B.index j s) := by
    simpa only [Matrix.one_apply, ite_eq_right hne, sub_zero] using he
  let t : O := ⟨((a i * (a j)⁻¹ : Fˣ) : F), hratio i j r s hij hzero⟩
  exact ⟨t * z, I.mul_mem_left t hz, by rw [Subring.coe_mul, he']⟩

private theorem blockScalar_conj_mem_principalCongruence {F : Type u} [Field F] {n : ℕ}
    (B : Langlands.GeneralLinear.BlockShape (n + 1)) (O : Subring F) (I : Ideal O)
    (a : Fin B.length → Fˣ) (H : Subgroup (Langlands.GeneralLinear (n + 1) F))
    (hratio : ∀ g ∈ H, ∀ i j (x : Fin (B.size i)) (y : Fin (B.size j)), i ≠ j →
      g (B.index i x) (B.index j y) ≠ 0 → ((a i * (a j)⁻¹ : Fˣ) : F) ∈ O)
    {g : Langlands.GeneralLinear (n + 1) F} (hg : g ∈ H)
    (hK : g ∈ Langlands.Conductor.principalCongruenceSubgroup O n I) :
    B.blockScalar F a * g * (B.blockScalar F a)⁻¹ ∈
      Langlands.Conductor.principalCongruenceSubgroup O n I := by
  rw [Langlands.Conductor.mem_principalCongruenceSubgroup_iff] at hK ⊢
  refine ⟨entriesCongruent_blockScalar_conj B O I a g (hratio g hg) hK.1, ?_⟩
  simpa only [EntriesCongruent, mul_inv_rev, inv_inv, mul_assoc] using
    entriesCongruent_blockScalar_conj B O I a g⁻¹ (hratio _ (H.inv_mem hg)) hK.2

private theorem blockIwahoriBasis_from_linearCongruence
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {N : ℕ} (B : Langlands.GeneralLinear.BlockShape N) (T : F.TopologicalData) :
    B.BlockIwahoriBasisStatement T := by
  cases N with
  | zero => exact B.blockIwahoriBasis T
  | succ n =>
    let := T.topology
    let := T.valuativeRel
    let := T.localField
    intro U hU
    obtain ⟨a, ha, hKU⟩ :=
      Langlands.Conductor.exists_pos_principalLevelOpenSubgroup_subset F.Carrier n hU
    refine ⟨Langlands.Conductor.principalLevelOpenSubgroup F.Carrier n a,
      Langlands.Conductor.isCompact_principalLevelOpenSubgroup F.Carrier n a, hKU, ?_⟩
    constructor
    · exact principalBlockFactorization_from_linearCongruence F.Carrier n B a ha
    · intro s hs
      have hratio (i j : Fin B.length) (hij : i < j) :
          ((s i * (s j)⁻¹ : F.Carrierˣ) : F.Carrier) ∈ T.Integers :=
        (T.normalizedAbs_le_one_iff_mem_integers _).mp (hs i j hij)
      constructor
      · intro g hg
        refine ⟨?_, B.blockScalar_conj_mem_unipotentSubgroup _ s hg.2⟩
        apply blockScalar_conj_mem_principalCongruence B T.Integers _
          s (B.unipotentSubgroup F.Carrier) ?_ hg.2 hg.1
        intro x hx i j r t hne hnonzero
        apply hratio i j
        refine (lt_or_gt_of_ne hne).resolve_right fun hji => hnonzero ?_
        exact (B.mem_parabolic_iff _ _).mp ((B.mem_unipotentSubgroup_iff _ _).mp hx).1 i j r t hji
      · intro g hg
        refine ⟨?_, B.blockScalar_inv_conj_mem_oppositeUnipotentSubgroup _ s hg.2⟩
        rw [← map_inv, ← inv_inv (B.blockScalar F.Carrier s), ← map_inv]
        apply blockScalar_conj_mem_principalCongruence B T.Integers _
          s⁻¹ (B.oppositeUnipotentSubgroup F.Carrier) ?_ hg.2 hg.1
        intro x hx i j r t hne hnonzero
        have hji := (lt_or_gt_of_ne hne).resolve_left fun hij =>
          hnonzero ((B.mem_oppositeParabolic_iff _ _).mp
            ((B.mem_oppositeUnipotentSubgroup_iff _ _).mp hx).1 i j r t hij)
        simpa only [Pi.inv_apply, inv_inv, mul_comm] using hratio j i hji

/-- The factor comparison at a principal level and the concrete cofinal basis. -/
theorem generalLinearBlockIwahoriRecovery : GeneralLinearBlockIwahoriRecoveryStatement.{u} :=
  ⟨principalBlockComparison, fun _ _ _ _ B T => blockIwahoriBasis_from_linearCongruence B T⟩

end Langlands.BruhatTits.SpecialCompact
