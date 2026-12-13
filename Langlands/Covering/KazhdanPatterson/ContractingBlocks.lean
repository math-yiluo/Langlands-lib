import Langlands.Covering.KazhdanPatterson.ContractingTrace
import Langlands.Covering.KazhdanPatterson.KPCoverIwahoriContraction
import Langlands.BaseChange.GeneralLinearActualModulus
import Langlands.Representation.NormalizedIntertwining.UnnormalizedIwahori

/-! # Contracting translates of a fixed block tuple -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Jacquet Jacquet.ContractingTrace JacquetLanglands Filter
open scoped NNReal

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r : ℕ} {B : BlockShape r}
  {G : Type} [Group G] [TopologicalSpace G] {N M O : Subgroup G}

/-- A projection identifying both radicals topologically and mapping the middle
subgroup into the block diagonal subgroup. -/
structure BlockProjection (F : Type) [Field F] [TopologicalSpace F] (B : BlockShape r)
    (N M O : Subgroup G) where
  q : G →* GeneralLinear r F
  cont : Continuous q
  middle : ∀ x ∈ M, q x ∈ B.leviSubgroup F
  upper : N ≃ₜ* B.unipotentSubgroup F
  lower : O ≃ₜ* B.oppositeUnipotentSubgroup F
  up : ∀ x : N, (upper x).val = q x.val
  low : ∀ x : O, (lower x).val = q x.val

namespace BlockProjection

variable (P : BlockProjection F B N M O)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
include P in
private theorem unique : UniqueFactors N M O := by
  intro l hl m hm u hu l' hl' m' hm' u' hu' he
  let L : Subgroup (GeneralLinear r F) := ⊤
  let t (a : O) (b : M) (c : N) : B.iwahoriLower F L × B.iwahoriLevi F L × B.iwahoriUpper F L :=
    (⟨(P.lower a).val, trivial, (P.lower a).property⟩,
     ⟨P.q b.val, trivial, P.middle _ b.property⟩,
     ⟨(P.upper c).val, trivial, (P.upper c).property⟩)
  have ht : t ⟨l, hl⟩ ⟨m, hm⟩ ⟨u, hu⟩ = t ⟨l', hl'⟩ ⟨m', hm'⟩ ⟨u', hu'⟩ :=
    B.iwahoriProduct_injective F L (Subtype.ext (by
      simpa only [BlockShape.iwahoriProduct_val, t, P.up, P.low, map_mul] using congrArg P.q he))
  have hl0 : l = l' := congrArg Subtype.val (P.lower.injective (a₁ := ⟨l, hl⟩)
    (a₂ := ⟨l', hl'⟩) (Subtype.ext (congrArg (fun x => x.1.val) ht)))
  have hu0 : u = u' := congrArg Subtype.val (P.upper.injective (a₁ := ⟨u, hu⟩)
    (a₂ := ⟨u', hu'⟩) (Subtype.ext (congrArg (fun x => x.2.2.val) ht)))
  refine ⟨hl0, ?_, hu0⟩
  rw [hl0, hu0] at he
  exact mul_left_cancel (mul_right_cancel he)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem small {H : Subgroup G} {D : Subgroup (GeneralLinear r F)}
    (e : H ≃ₜ* D) (he : ∀ x : H, (e x).val = P.q x.val) (K : OpenSubgroup G) :
    ∃ V ∈ nhds (1 : GeneralLinear r F), ∀ x ∈ H, P.q x ∈ V → x ∈ K := by
  have hc : Continuous fun x : D => (e.symm x).val := continuous_subtype_val.comp e.symm.continuous
  have hpre : (fun x : D => (e.symm x).val) ⁻¹' (K : Set G) ∈ nhds (1 : D) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using K.mem_nhds_one)
  rw [nhds_subtype_eq_comap] at hpre
  obtain ⟨V, hV, hVK⟩ := Filter.mem_comap.mp hpre
  refine ⟨V, hV, fun x hx hv => ?_⟩
  have Hx : (e.symm (e ⟨x, hx⟩)).val ∈ K := hVK (show (e ⟨x, hx⟩).val ∈ V by rw [he]; exact hv)
  rwa [e.symm_apply_apply] at Hx

private theorem strict {a : Fin B.length → Fˣ}
    (ha : StrictMono fun i => LocalField.residueNormalizedAbsoluteValue F (a i : F)) :
    AllField.GeneralLinear.BlockShape.IsStrictlyContracting B (LocalFieldData.ofInstances F) a := by
  intro i j hij
  rw [AllField.GeneralLinear.BlockShape.blockScalarRatio_apply,
    LocalFieldData.normalizedAbsUnits_coe, BaseChange.GeneralLinearActual.normalizedAbs_ofInstances,
    Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, ← div_eq_mul_inv]
  exact (div_lt_one ((LocalField.residueNormalizedAbsoluteValue F).pos (a j).ne_zero)).mpr (ha hij)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem central (a : Fin B.length → Fˣ) (m : GeneralLinear r F)
    (hm : m ∈ B.leviSubgroup F) : m * B.blockScalar F a = B.blockScalar F a * m := by
  obtain ⟨b, rfl⟩ := hm
  exact ((congrArg (B.leviEmbedding F) (B.blockScalarLevi_commute F a b)).trans
    (map_mul _ _ _)).symm.trans (map_mul _ _ _)


set_option maxHeartbeats 800000 in
private theorem positive (hN : M ≤ Subgroup.normalizer N) (hO : M ≤ Subgroup.normalizer O)
    (hNc : IsClosed (N : Set G)) (hOc : IsClosed (O : Set G))
    {t : G} (ht : t ∈ M) (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (a : Fin B.length → Fˣ)
    (ha : StrictMono fun i => LocalField.residueNormalizedAbsoluteValue F (a i : F))
    (x : B.Levi F) :
    ∀ᶠ j : ℕ in atTop, ∀ m : M,
      P.q m.val = B.leviEmbedding F (B.blockScalarLevi F a ^ j * x) →
      Positive K N O (t⁻¹ * m.val) := by
  let T := LocalFieldData.ofInstances F
  let d := (P.q t)⁻¹ * B.leviEmbedding F x
  have hd : d ∈ B.leviSubgroup F := (B.leviSubgroup F).mul_mem
    ((B.leviSubgroup F).inv_mem (P.middle _ ht)) ⟨x, rfl⟩
  let A := fun u => d * P.q u * d⁻¹
  let C := fun l => d⁻¹ * P.q l * d
  have hA : Continuous A := (continuous_const.mul P.cont).mul continuous_const
  have hC : Continuous C := (continuous_const.mul P.cont).mul continuous_const
  have hAU : A '' ((K : Set G) ∩ N) ⊆ B.unipotentSubgroup F := by
    rintro _ ⟨u, hu, rfl⟩
    apply (Subgroup.mem_normalizer_iff.mp (B.leviSubgroup_le_normalizer_unipotentSubgroup F hd) _).mp
    rw [← P.up ⟨u, hu.2⟩]
    exact (P.upper _).property
  have hCO : C '' ((K : Set G) ∩ O) ⊆ B.oppositeUnipotentSubgroup F := by
    rintro _ ⟨l, hl, rfl⟩
    apply (Subgroup.mem_normalizer_iff''.mp
      (B.leviSubgroup_le_normalizer_oppositeUnipotentSubgroup F hd) _).mp
    rw [← P.low ⟨l, hl.2⟩]
    exact (P.lower _).property
  obtain ⟨U, hU, hUK⟩ := P.small P.upper P.up K
  obtain ⟨V, hV, hVK⟩ := P.small P.lower P.low K
  obtain ⟨δ, hδ, -, hcontract⟩ := AllField.GeneralLinear.BlockShape.uniformCompactBlockContraction
    B T _ _ ((hK.inter_right hNc).image hA) hAU ((hK.inter_right hOc).image hC) hCO
      _ (inter_mem hU hV)
  obtain ⟨k, hk⟩ := AllField.GeneralLinear.BlockShape.strictPowersEventuallyDeep B T a (strict ha) δ hδ
  refine eventually_atTop.mpr ⟨k, fun j hj m hm => ?_⟩
  have hcon := hcontract (a ^ j) (hk j hj)
  let z := B.blockScalar F (a ^ j)
  have hz : z = B.leviEmbedding F (B.blockScalarLevi F a ^ j) := by
    rw [← map_pow]; rfl
  have he : P.q (t⁻¹ * m.val) = z * d := by
    rw [map_mul, map_inv, hm, map_mul, ← hz, ← mul_assoc,
      central _ _ ((B.leviSubgroup F).inv_mem (P.middle _ ht)), mul_assoc]
  have hy := M.mul_mem (M.inv_mem ht) m.property
  constructor
  · intro u hu
    apply hUK _ ((Subgroup.mem_normalizer_iff.mp (hN hy) u).mp hu.2)
    rw [map_mul, map_mul, map_inv, he,
      show z * d * P.q u * (z * d)⁻¹ = z * (d * P.q u * d⁻¹) * z⁻¹ by group]
    exact (hcon.1 _ ⟨u, ⟨hu.1, hu.2⟩, rfl⟩).1
  · intro l hl
    apply hVK _ ((Subgroup.mem_normalizer_iff''.mp (hO hy) l).mp hl.2)
    rw [map_mul, map_mul, map_inv, he, ← central (a ^ j) d hd,
      show (d * z)⁻¹ * P.q l * (d * z) = z⁻¹ * (d⁻¹ * P.q l * d) * z by group]
    exact (hcon.2 _ ⟨l, ⟨hl.1, hl.2⟩, rfl⟩).2

variable [NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G]

/-- The bound on the scalar exponent works simultaneously for every lift and
all ambient character values at that lift. -/
theorem eventually_character (hN : M ≤ Subgroup.normalizer N) (hO : M ≤ Subgroup.normalizer O)
    (hNc : IsClosed (N : Set G)) (hOc : IsClosed (O : Set G)) (hMc : IsClosed (M : Set G))
    {t : G} (ht : ∀ m ∈ M, m * t = t * m) (hb : HasOppositeIwahoriContractionBasis N M O t)
    (a : Fin B.length → Fˣ)
    (ha : StrictMono fun i => LocalField.residueNormalizedAbsoluteValue F (a i : F))
    (x : B.Levi F) {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (hρ : IsAdmissible ρ) (hJ : IsAdmissible (action ρ N M hN)) :
    letI := hMc.locallyCompactSpace
    ∀ᶠ j : ℕ in atTop, ∀ m : M,
      P.q m.val = B.leviEmbedding F (B.blockScalarLevi F a ^ j * x) →
      ∀ c : ℂ, HasCharacterValue ρ hρ m.val c → HasCharacterValue (action ρ N M hN) hJ m c := by
  obtain ⟨K, hK, -, h, ho⟩ := hb Set.univ isOpen_univ (Set.mem_univ _)
  filter_upwards [P.positive hN hO hNc hOc h.mem_levi K hK a ha x] with j hj
  intro m hm c hc
  exact ContractingTrace.character P.unique hN hO ht hb h ho hMc hρ hJ m (hj m hm) hc

open LocalField ValuativeRel ClassFieldTheory.Local in
/-- Strictly increasing normalized absolute values give a central contracting
block scalar with an opposite Iwahori basis. -/
theorem linear_basis (hB : 0 < B.length) (a : Fin B.length → Fˣ)
    (ha : StrictMono fun i => residueNormalizedAbsoluteValue F (a i : F)) :
    (∀ m ∈ B.leviSubgroup F, m * B.blockScalar F a = B.blockScalar F a * m) ∧
    HasOppositeIwahoriContractionBasis (B.unipotentSubgroup F) (B.leviSubgroup F)
      (B.oppositeUnipotentSubgroup F) (B.blockScalar F a) := by
  refine ⟨central a, ?_⟩
  cases r with
  | zero => exact (lt_irrefl _ (hB.trans_le B.length_le)).elim
  | succ k =>
    apply hasOppositeIwahoriContractionBasis_blockScalar B a
    intro i j hij
    have hq : (1 : ℝ≥0) < (residueCardinality F : ℝ≥0) := by
      exact_mod_cast residueCardinality_gt_one F
    have he := ha hij
    change (WithZeroMulInt.toNNReal hq.ne_zero (discreteLocalValuation F (a i : F)) : ℝ) <
      (WithZeroMulInt.toNNReal hq.ne_zero (discreteLocalValuation F (a j : F)) : ℝ) at he
    rw [NNReal.coe_lt_coe, (WithZeroMulInt.toNNReal_strictMono hq).lt_iff_lt] at he
    exact (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).strictMono.lt_iff_lt.mp he

end BlockProjection
end Langlands.KazhdanPatterson
