import Langlands.AllField.Group.GL.BlockIwahoriBasis
import Langlands.Covering.KazhdanPatterson.OppositeCoverParabolic
import Langlands.Covering.KazhdanPatterson.CoverBorelGeometry

/-! # Contracting block scalars on a locally split cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Set _root_.Topology
open scoped Topology

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape r)

/-- The canonical lift of the opposite block radical into the cover. -/
def kpOppositeRadicalSection : B.oppositeUnipotentSubgroup F →* σ.Extension :=
  (oppositeBlockUnipotentSplitting B n hn (projection_surjective σ)
    σ.ker_projection_le_center (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default.val

@[simp]
theorem projection_kpOppositeRadicalSection (x : B.oppositeUnipotentSubgroup F) :
    projection σ (kpOppositeRadicalSection σ hn B x) = x.val :=
  (oppositeBlockUnipotentSplitting B n hn (projection_surjective σ)
    σ.ker_projection_le_center (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default.property x

theorem continuous_kpOppositeRadicalSection :
    @Continuous (B.oppositeUnipotentSubgroup F) σ.Extension _ D.topology
      (kpOppositeRadicalSection σ hn B) :=
  continuous_oppositeBlockUnipotentSplitting B n hn (projection_surjective σ)
    σ.ker_projection_le_center (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) D

/-- Conjugation of the canonical lift by a lifted block Levi element. -/
theorem conjugate_kpOppositeRadicalSection (A : leviPreimage B σ)
    (x : B.oppositeUnipotentSubgroup F) :
    A.val * kpOppositeRadicalSection σ hn B x * A.val⁻¹ =
      kpOppositeRadicalSection σ hn B ⟨projection σ A.val * x.val * (projection σ A.val)⁻¹,
        Subgroup.le_normalizer_iff.mp (B.leviSubgroup_le_normalizer_oppositeUnipotentSubgroup F)
          _ A.property _ x.property⟩ := by
  let : T2Space F := LocalFieldTopology.t2Space F
  have hpow : Function.Surjective (fun x : B.oppositeUnipotentSubgroup F => x ^ n) := by
    rw [← funext (oppositeBlockPowerHomeomorph_apply B n hn)]
    exact (oppositeBlockPowerHomeomorph B n hn).surjective
  exact (oppositeBlockParabolicTriple B).conjugate_radicalLift (projection σ)
    (kpOppositeRadicalSection σ hn B) (projection_kpOppositeRadicalSection σ hn B)
    n hpow σ.ker_projection_le_center (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) A x

/-- Every open identity neighborhood in the cover contains a compact open subgroup `K`
whose right translate by a nonnegative power of a lifted weakly contracting block scalar
lies in `(P ∩ K) A^m K`. Here `P` is the covered standard parabolic. -/
theorem exists_kpBlockContracting_compactOpenSubgroup
    (a : Fin B.length → Fˣ)
    (ha : AllField.GeneralLinear.BlockShape.IsWeaklyContracting B (LocalFieldData.ofInstances F) a)
    (A : σ.Extension) (hA : projection σ A = B.blockScalar F a) :
    letI := D.topology
    ∀ O : Set σ.Extension, IsOpen O → (1 : σ.Extension) ∈ O →
      ∃ (K : OpenSubgroup σ.Extension), IsCompact (K : Set σ.Extension) ∧
        (K : Set σ.Extension) ⊆ O ∧
        ∀ (m : ℕ) (k : K), ∃ q : (kpParabolicTriple σ D hn B).P, ∃ k' : K,
          (q : σ.Extension) ∈ K ∧ (k : σ.Extension) * A ^ m = q.val * A ^ m * k' := by
  let := D.topology
  let T := LocalFieldData.ofInstances F
  intro O hO h1
  let s := kpOppositeRadicalSection σ hn B
  have hliftOpen := D.isOpenEmbedding_lift
  obtain ⟨U, hU, hUD⟩ := isOpen_induced_iff.mp (hO.preimage hliftOpen.continuous)
  have h1U : (1 : GeneralLinear r F) ∈ U := by
    have ho : (1 : D.base) ∈ D.lift ⁻¹' O := by simpa only [mem_preimage, map_one] using h1
    rw [← hUD] at ho
    exact ho
  obtain ⟨W, hW, hWs⟩ := isOpen_induced_iff.mp
    (hliftOpen.isOpen_range.preimage (continuous_kpOppositeRadicalSection σ D hn B))
  have hWs' : Subtype.val ⁻¹' W = s ⁻¹' (D.lift.range : Set σ.Extension) := hWs
  have h1W : (1 : GeneralLinear r F) ∈ W := by
    have hs : (1 : B.oppositeUnipotentSubgroup F) ∈ s ⁻¹' D.lift.range := by
      change s 1 ∈ D.lift.range
      rw [map_one]
      exact D.lift.range.one_mem
    rw [← hWs'] at hs
    exact hs
  have hN : U ∩ W ∩ (D.base : Set (GeneralLinear r F)) ∈ 𝓝 (1 : GeneralLinear r F) :=
    ((hU.inter hW).inter D.base.isOpen).mem_nhds ⟨⟨h1U, h1W⟩, D.base.one_mem⟩
  obtain ⟨L, hLc, hLN, hL⟩ :=
    AllField.GeneralLinear.BlockShape.exists_compactOpenSubgroup_hasBlockIwahoriFactorization B T hN
  let j : L →* D.base := Subgroup.inclusion fun x hx => (hLN hx).2
  let l := D.lift.comp j
  have hproj (x : L) : projection σ (l x) = x.val := D.projects (j x)
  let E : Set D.base := Subtype.val ⁻¹' (L : Set (GeneralLinear r F))
  have he : (l.range : Set σ.Extension) = D.lift '' E := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨j y, y.property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y.val, hy⟩, rfl⟩
  let K : OpenSubgroup σ.Extension :=
    ⟨l.range, by
      change IsOpen (l.range : Set σ.Extension)
      rw [he]
      exact hliftOpen.isOpenMap E (L.isOpen.preimage continuous_subtype_val)⟩
  let eL (x : L) : K := ⟨l x, ⟨x, rfl⟩⟩
  have hc : IsCompact (K : Set σ.Extension) := by
    change IsCompact (l.range : Set σ.Extension)
    rw [he]
    have hec : IsCompact E := D.base.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage hLc
    exact hec.image hliftOpen.continuous
  have hKO : (K : Set σ.Extension) ⊆ O := by
    rintro x ⟨y, rfl⟩
    change j y ∈ D.lift ⁻¹' O
    rw [← hUD]
    exact (hLN y.property).1.1
  have hsection (x : B.oppositeUnipotentSubgroup F) (hx : x.val ∈ L) :
      s x = l ⟨x.val, hx⟩ := by
    have hrange : s x ∈ D.lift.range := by
      change x ∈ s ⁻¹' D.lift.range
      rw [← hWs']
      exact (hLN hx).1.2
    obtain ⟨y, hy⟩ := hrange
    have hy' : y.val = x.val := by
      rw [← D.projects y, hy]
      exact projection_kpOppositeRadicalSection σ hn B x
    rw [← hy]
    exact congrArg D.lift (Subtype.ext hy')
  refine ⟨K, hc, hKO, ?_⟩
  intro m k
  obtain ⟨x, hx⟩ := k.property
  obtain ⟨⟨v, t, u⟩, hvtu⟩ := hL.1.2 x⁻¹
  let v₀ : L := ⟨v.val, v.property.1⟩
  let t₀ : L := ⟨t.val, t.property.1⟩
  let u₀ : L := ⟨u.val, u.property.1⟩
  have hxinv : x⁻¹ = v₀ * t₀ * u₀ := by
    apply Subtype.ext
    exact (congrArg Subtype.val hvtu).symm
  have hk : k.val = l u₀⁻¹ * l t₀⁻¹ * l v₀⁻¹ := by
    rw [← hx, ← map_mul, ← map_mul]
    congr 1
    rw [← inv_inv x, hxinv, mul_inv_rev, mul_inv_rev, mul_assoc]
  have ham : AllField.GeneralLinear.BlockShape.IsWeaklyContracting B T (a ^ m) := by
    induction m with
    | zero => simpa only [pow_zero] using AllField.GeneralLinear.BlockShape.isWeaklyContracting_one B T
    | succ k ih =>
      rw [pow_succ]
      exact AllField.GeneralLinear.BlockShape.IsWeaklyContracting.mul B T ih ha
  have hpAm : projection σ (A ^ m) = B.blockScalar F (a ^ m) := by
    rw [map_pow, hA, map_pow]
  have hpAinv : projection σ ((A ^ m)⁻¹) ∈ B.leviSubgroup F := by
    rw [map_inv, hpAm]
    exact (B.leviSubgroup F).inv_mem (B.blockScalar_mem_leviSubgroup F _)
  let v₁ : B.oppositeUnipotentSubgroup F := ⟨v.val⁻¹,
    (B.oppositeUnipotentSubgroup F).inv_mem v.property.2⟩
  have hconj := (hL.2 (a ^ m) ham).2 v₁.val
    ((B.iwahoriLower F L.toSubgroup).inv_mem v.property)
  let v₂ : B.oppositeUnipotentSubgroup F :=
    ⟨(B.blockScalar F (a ^ m))⁻¹ * v₁.val * B.blockScalar F (a ^ m), hconj.2⟩
  have hvK : (A ^ m)⁻¹ * l v₀⁻¹ * A ^ m ∈ K := by
    have hvs : s v₁ = l v₀⁻¹ := hsection v₁ (L.inv_mem v.property.1)
    rw [← hvs]
    have h := conjugate_kpOppositeRadicalSection σ hn B ⟨(A ^ m)⁻¹, hpAinv⟩ v₁
    have h' : (A ^ m)⁻¹ * s v₁ * A ^ m = s v₂ := by
      change (A ^ m)⁻¹ * s v₁ * ((A ^ m)⁻¹)⁻¹ = _ at h
      rw [inv_inv] at h
      rw [h]
      congr 1
      apply Subtype.ext
      simp only [map_inv, inv_inv, hpAm, v₂]
    rw [h', hsection v₂ hconj.1]
    exact ⟨⟨v₂.val, hconj.1⟩, rfl⟩
  have hq : l u₀⁻¹ * l t₀⁻¹ ∈ (kpParabolicTriple σ D hn B).P := by
    change projection σ (l u₀⁻¹ * l t₀⁻¹) ∈ B.parabolic F
    rw [map_mul, hproj, hproj]
    exact (B.parabolic F).mul_mem
      (B.unipotentSubgroup_le_parabolic F ((B.unipotentSubgroup F).inv_mem u.property.2))
      (B.leviSubgroup_le_parabolic F ((B.leviSubgroup F).inv_mem t.property.2))
  refine ⟨⟨_, hq⟩, ⟨_, hvK⟩, K.mul_mem (eL u₀⁻¹).property (eL t₀⁻¹).property, ?_⟩
  change k.val * A ^ m = l u₀⁻¹ * l t₀⁻¹ * A ^ m * ((A ^ m)⁻¹ * l v₀⁻¹ * A ^ m)
  rw [hk]
  group

end Langlands.KazhdanPatterson
