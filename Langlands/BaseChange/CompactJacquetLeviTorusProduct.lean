import Langlands.BaseChange.CompactJacquetSlopeWeylFibers
import Langlands.BaseChange.KappaOrbitalDescent
import Langlands.BaseChange.LeviClassSystem
import Langlands.BaseChange.ParabolicCosetIndex
import Langlands.TraceFormula.PiOrbitalProductFormula

/-! # The factors of a maximal torus contained in a block Levi -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear JacquetLanglands Set

universe u

variable {F : Type u} [Field F] {n : ℕ} (B : BlockShape n) (m : B.Levi F)
  (hm : IsRegularSemisimple (B.leviEmbedding F m))

/-- The rational maximal torus in each block is the centralizer of the corresponding block of
the ambient regular semisimple element. -/
def blockCentralizerTorus (i : Fin B.length) : WeylTorus F (B.size i) :=
  ⟨glCentralizer (m i), m i, isRegularSemisimple_block B hm i, rfl⟩

namespace WeylTorus

variable (T : WeylTorus F n) (hT : glCentralizer (B.leviEmbedding F m) = T.val)

include hT

theorem leviEmbedding_mem_iff (x : B.Levi F) :
    B.leviEmbedding F x ∈ T.val ↔ ∀ i, x i ∈ (blockCentralizerTorus B m hm i).val := by
  simp only [← hT, blockCentralizerTorus, glCentralizer_eq_centralizer,
    Subgroup.mem_centralizer_singleton_iff]
  rw [← map_mul, ← map_mul, (B.leviEmbedding_injective F).eq_iff]
  exact funext_iff

theorem leviEmbedding_mem_normalizer_iff (x : B.Levi F) :
    B.leviEmbedding F x ∈ Subgroup.normalizer (T.val : Set (GeneralLinear n F)) ↔
      ∀ i, x i ∈ Subgroup.normalizer ((blockCentralizerTorus B m hm i).val : Set _) := by
  classical
  let C (i : Fin B.length) := (blockCentralizerTorus B m hm i).val
  have hL : T.val ≤ B.leviSubgroup F :=
    hT ▸ glCentralizer_le_leviSubgroup_of_isRegularSemisimple B m hm
  have htest (y : B.Levi F) :
      B.leviEmbedding F y ∈ T.val ↔ ∀ i, y i ∈ C i :=
    T.leviEmbedding_mem_iff B m hm hT y
  constructor
  · intro hx i
    rw [Subgroup.mem_normalizer_iff]
    intro a
    let y : B.Levi F := Pi.mulSingle i a
    have h := (Subgroup.mem_normalizer_iff.mp hx) (B.leviEmbedding F y)
    rw [← map_inv, ← map_mul, ← map_mul, htest, htest] at h
    constructor
    · intro ha
      have hsingle : ∀ j, y j ∈ C j := by
        intro j
        by_cases hij : j = i
        · subst j
          simpa [y] using ha
        · simp [y, Pi.mulSingle_eq_of_ne hij]
      simpa [y] using h.mp hsingle i
    · intro ha
      have hsingle : ∀ j, (x * y * x⁻¹) j ∈ C j := by
        intro j
        by_cases hij : j = i
        · subst j
          simpa [y] using ha
        · simp [y, Pi.mulSingle_eq_of_ne hij]
      simpa [y] using h.mpr hsingle i
  · intro hx
    rw [Subgroup.mem_normalizer_iff]
    let L := B.leviSubgroup F
    have hxL : B.leviEmbedding F x ∈ L := ⟨x, rfl⟩
    intro z
    by_cases hzL : z ∈ L
    · obtain ⟨y, rfl⟩ := hzL
      rw [← map_inv, ← map_mul, ← map_mul, htest, htest]
      exact forall_congr' fun i => (Subgroup.mem_normalizer_iff.mp (hx i)) (y i)
    · have hnot : B.leviEmbedding F x * z * (B.leviEmbedding F x)⁻¹ ∉ T.val := by
        intro h
        have h' := L.mul_mem (L.mul_mem (L.inv_mem hxL) (hL h)) hxL
        apply hzL
        simpa [mul_assoc] using h'
      exact iff_of_false (fun h => hzL (hL h)) hnot

set_option maxHeartbeats 1200000 in
/-- The Weyl order in the Levi is the product of the rational Weyl orders of its blocks. -/
theorem natCard_leviRationalWeylGroup_eq_prod :
    Nat.card (T.LeviRationalWeylGroup B) =
      ∏ i, Nat.card (blockCentralizerTorus B m hm i).RationalWeylGroup := by
  let C (i : Fin B.length) := (blockCentralizerTorus B m hm i).val
  let N := Subgroup.normalizer (T.val : Set (GeneralLinear n F))
  let D (i : Fin B.length) := Subgroup.normalizer (C i : Set (GeneralLinear (B.size i) F))
  change T.val.relIndex (N ⊓ B.leviSubgroup F) = ∏ i, (C i).relIndex (D i)
  have hN (x : B.Levi F) : B.leviEmbedding F x ∈ N ↔ ∀ i, x i ∈ D i :=
    T.leviEmbedding_mem_normalizer_iff B m hm hT x
  have hC (x : B.Levi F) : B.leviEmbedding F x ∈ T.val ↔ ∀ i, x i ∈ C i :=
    T.leviEmbedding_mem_iff B m hm hT x
  exact ParabolicCosetIndex.relIndex_leviSubgroup_eq_prod (R := F) B N T.val D C hN hC

variable [TopologicalSpace F] [IsTopologicalRing F]

/-- The torus in the ambient group is the topological product of the block centralizer tori. -/
def leviTorusProductEquiv : T.val ≃ₜ* ∀ i, (blockCentralizerTorus B m hm i).val := by
  let T₀ : WeylTorus F n := ⟨glCentralizer (B.leviEmbedding F m), _, hm, rfl⟩
  have he : T = T₀ := Subtype.ext hT.symm
  subst T
  exact (leviCentralizerEquiv B m
      (glCentralizer_le_leviSubgroup_of_isRegularSemisimple B m hm)).symm.trans
    (TraceFormula.piSubgroupEquiv (fun i => (blockCentralizerTorus B m hm i).val)
      (TraceFormula.twistedCentralizer (MonoidHom.id (B.Levi F)) m) fun x => by
      rw [TraceFormula.mem_twistedCentralizer_pi]
      simp only [TraceFormula.twistedCentralizer_id, blockCentralizerTorus])

@[simp] theorem leviTorusProductEquiv_symm_val
    (y : ∀ i, (blockCentralizerTorus B m hm i).val) :
    ((T.leviTorusProductEquiv B m hm hT).symm y).val =
      B.leviEmbedding F (fun i => (y i).val) := by
  let T₀ : WeylTorus F n := ⟨glCentralizer (B.leviEmbedding F m), _, hm, rfl⟩
  have he : T = T₀ := Subtype.ext hT.symm
  subst T
  rfl

end WeylTorus

/-- The blockwise torus coordinates identify the ambient torus with the product and compute the
Levi Weyl order. -/
def CompactJacquetLeviTorusProductStatement : Prop :=
  ∀ (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    (n : ℕ) (B : BlockShape n) (m : B.Levi F)
    (hm : IsRegularSemisimple (B.leviEmbedding F m))
    (T : WeylTorus F n), glCentralizer (B.leviEmbedding F m) = T.val →
      (∃ e : T.val ≃ₜ* ∀ i, (blockCentralizerTorus B m hm i).val,
        ∀ y, (e.symm y).val = B.leviEmbedding F (fun i => (y i).val)) ∧
      Nat.card (T.LeviRationalWeylGroup B) =
        ∏ i, Nat.card (blockCentralizerTorus B m hm i).RationalWeylGroup

theorem compactJacquetLeviTorusProduct : CompactJacquetLeviTorusProductStatement.{u} := by
  intro F _ _ _ n B m hm T hT
  exact ⟨⟨T.leviTorusProductEquiv B m hm hT, T.leviTorusProductEquiv_symm_val B m hm hT⟩,
    T.natCard_leviRationalWeylGroup_eq_prod B m hm hT⟩

end Langlands.BaseChange
