import Langlands.BaseChange.CompactJacquetSlopeChambers
import Langlands.BaseChange.LeviClassSystem
import Langlands.Representation.Geometric.BlockWeylCutProof
import Langlands.Representation.Geometric.WeylUniquenessProof
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Group

/-! # Conjugacy between ordered slope chamber representatives -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear Geometric Jacquet JacquetLanglands LocalField _root_.Polynomial ValuativeRel

universe u v

variable {F : Type u} [Field F] {E : Type v} [Field E] {n : ℕ}

/-- In a splitting field for the characteristic polynomial of a regular element
of a block Levi, one can diagonalize by an element of that Levi. -/
theorem exists_blockDiagonalization_of_splits (B : BlockShape n) (φ : F →+* E)
    (m : B.Levi F) (hm : IsRegularSemisimple (B.leviEmbedding F m))
    (hs : ((B.leviEmbedding F m).val.charpoly.map φ).Splits) :
    ∃ (s : B.Levi E) (d : Fin n → Eˣ),
      (B.leviEmbedding E s)⁻¹ * Matrix.GeneralLinearGroup.map φ (B.leviEmbedding F m) *
        B.leviEmbedding E s = Iwasawa.diagonalUnits d := by
  have h (i : Fin B.length) : ∃ (s : GeneralLinear (B.size i) E) (d : Fin (B.size i) → Eˣ),
      s⁻¹ * Matrix.GeneralLinearGroup.map φ (m i) * s = Iwasawa.diagonalUnits d := by
    let M := Matrix.GeneralLinearGroup.map φ (m i)
    have hmap : M.val.charpoly = (m i).val.charpoly.map φ := Matrix.charpoly_map _ _
    have hsplit : M.val.charpoly.Splits := by
      rw [hmap]
      exact hs.of_dvd ((Matrix.charpoly_monic _).map φ).ne_zero
        (Polynomial.map_dvd _ (charpoly_dvd_of_leviEmbedding B m i))
    have hsep : M.val.charpoly.Separable := hmap.symm ▸
      (isRegularSemisimple_block B hm i).map
    obtain ⟨s, d, hs, _⟩ := exists_conj_diagonal_of_splits M M.val.charpoly
      (Matrix.charpoly_monic _).ne_zero hsplit (nodup_roots hsep) (Matrix.aeval_self_charpoly _)
    exact ⟨s, d, hs⟩
  choose s d hs using h
  refine ⟨s, (fun x => d (B.indexEquiv.symm x).1 (B.indexEquiv.symm x).2), ?_⟩
  rw [map_leviEmbedding, ← map_inv, ← map_mul, ← map_mul, ← leviEmbedding_diagonalUnits B d]
  exact congrArg (B.leviEmbedding E) (funext hs)

private theorem roots_diagonalUnits (d : Fin n → Eˣ) :
    (Iwasawa.diagonalUnits d).val.charpoly.roots =
      (↑(List.ofFn fun i => (d i : E)) : Multiset E) := by
  rw [Iwasawa.diagonalUnits_val, Matrix.charpoly_diagonal]
  simpa only [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn,
    Function.comp_def] using
    roots_multiset_prod_X_sub_C (↑(List.ofFn fun i => (d i : E)) : Multiset E)

variable [ValuativeRel E]

private theorem block_eq_iff_valuation_eq (B : BlockShape n) {d : Fin n → Eˣ}
    (heq : ∀ i j, B.coordinateBlock i = B.coordinateBlock j →
      valuation E (d i : E) = valuation E (d j : E))
    (hlt : ∀ i j, B.coordinateBlock i < B.coordinateBlock j →
      valuation E (d i : E) < valuation E (d j : E)) (i j : Fin n) :
    B.coordinateBlock i = B.coordinateBlock j ↔ valuation E (d i : E) = valuation E (d j : E) := by
  refine ⟨heq i j, fun h => ?_⟩
  by_contra hij
  rcases lt_or_gt_of_ne hij with hij | hij
  · exact (hlt i j hij).ne h
  · exact (hlt j i hij).ne h.symm

private theorem monotone_diagonal_valuation (B : BlockShape n) {d : Fin n → Eˣ}
    (heq : ∀ i j, B.coordinateBlock i = B.coordinateBlock j →
      valuation E (d i : E) = valuation E (d j : E))
    (hlt : ∀ i j, B.coordinateBlock i < B.coordinateBlock j →
      valuation E (d i : E) < valuation E (d j : E)) :
    Monotone (fun i => valuation E (d i : E)) := by
  intro i j hij
  rcases lt_or_eq_of_le (blockIndex_monotone B hij) with h | h
  · exact (hlt i j h).le
  · exact (heq i j h).le

private theorem diagonal_valuation_eq_of_charpoly_eq (d e : Fin n → Eˣ)
    (hd : Monotone (fun i => valuation E (d i : E)))
    (he : Monotone (fun i => valuation E (e i : E)))
    (hc : (Iwasawa.diagonalUnits d).val.charpoly = (Iwasawa.diagonalUnits e).val.charpoly) :
    (fun i => valuation E (d i : E)) = fun i => valuation E (e i : E) := by
  have hr := congrArg (fun p : E[X] => p.roots.map (valuation E)) hc
  simp only [roots_diagonalUnits, Multiset.map_coe, List.map_ofFn, Multiset.coe_eq_coe] at hr
  exact List.ofFn_injective (hr.eq_of_pairwise' hd.sortedLE_ofFn.pairwise he.sortedLE_ofFn.pairwise)

private theorem eq_of_same_blocks (B C : BlockShape n)
    (h : ∀ i j, B.coordinateBlock i = B.coordinateBlock j ↔
      C.coordinateBlock i = C.coordinateBlock j) : B = C := by
  have hW : blockWeyl B = blockWeyl C := by
    ext w
    change (∀ i, B.coordinateBlock (w i) = B.coordinateBlock i) ↔
      (∀ i, C.coordinateBlock (w i) = C.coordinateBlock i)
    exact forall_congr' fun i => h (w i) i
  apply BlockShape.cuts_injective
  exact le_antisymm ((blockWeyl_le_iff_cuts_subset B C).mp (le_of_eq hW.symm))
    ((blockWeyl_le_iff_cuts_subset C B).mp (le_of_eq hW))

variable [ValuativeRel F]

private theorem slopeChamber_conj_of_diagonalizations (B C : BlockShape n)
    (φ : F →+* E) (hφ : ∀ a b, vle (φ a) (φ b) ↔ vle a b)
    (m : B.Levi F) (m' : C.Levi F)
    (hm : m ∈ compactJacquetSlopeChamber B) (hm' : m' ∈ compactJacquetSlopeChamber C)
    (p : GeneralLinear n F) (hp : p⁻¹ * B.leviEmbedding F m * p = C.leviEmbedding F m')
    (s : B.Levi E) (t : C.Levi E) (d e : Fin n → Eˣ)
    (hd : (B.leviEmbedding E s)⁻¹ * Matrix.GeneralLinearGroup.map φ (B.leviEmbedding F m) *
      B.leviEmbedding E s = Iwasawa.diagonalUnits d)
    (he : (C.leviEmbedding E t)⁻¹ * Matrix.GeneralLinearGroup.map φ (C.leviEmbedding F m') *
      C.leviEmbedding E t = Iwasawa.diagonalUnits e) :
    B = C ∧ p ∈ B.leviSubgroup F := by
  obtain ⟨hd₁, hd₂⟩ := (mem_compactJacquetSlopeChamber_iff_diagonal B φ hφ m s d hd).mp hm
  obtain ⟨he₁, he₂⟩ := (mem_compactJacquetSlopeChamber_iff_diagonal C φ hφ m' t e he).mp hm'
  let ψ := Matrix.GeneralLinearGroup.map (n := Fin n) φ
  have hp' : (ψ p)⁻¹ * ψ (B.leviEmbedding F m) * ψ p = ψ (C.leviEmbedding F m') := by
    simpa only [map_mul, map_inv, ψ] using congrArg ψ hp
  have hco : (Iwasawa.diagonalUnits d).val.charpoly = (Iwasawa.diagonalUnits e).val.charpoly := by
    rw [← hd, charpoly_conj, ← he, charpoly_conj, ← hp', charpoly_conj]
  have hv := diagonal_valuation_eq_of_charpoly_eq d e
    (monotone_diagonal_valuation B hd₁ hd₂) (monotone_diagonal_valuation C he₁ he₂) hco
  have hBC : B = C := eq_of_same_blocks B C fun i j => by
    rw [block_eq_iff_valuation_eq B hd₁ hd₂ i j, block_eq_iff_valuation_eq C he₁ he₂ i j,
      congrFun hv i, congrFun hv j]
  subst C
  refine ⟨rfl, ?_⟩
  let q := (B.leviEmbedding E s)⁻¹ * ψ p * B.leviEmbedding E t
  have hq : Iwasawa.diagonalUnits d * q = q * Iwasawa.diagonalUnits e := by
    rw [← hd, ← he, ← hp']
    dsimp only [q, ψ]
    group
  have hmem : q ∈ B.leviSubgroup E := by
    apply B.mem_leviSubgroup_of_apply_eq_zero
    intro i j hij
    have hval : valuation E (d i : E) ≠ valuation E (e j : E) := by
      rw [← congrFun hv j]
      exact fun heq => hij ((block_eq_iff_valuation_eq B hd₁ hd₂ i j).mpr heq)
    have hne : (d i : E) ≠ (e j : E) := fun heq => hval (congrArg (valuation E) heq)
    have hentry := congrArg (fun g : GeneralLinear n E => g.val i j) hq
    simp only [Units.val_mul, Iwasawa.diagonalUnits_val, Matrix.diagonal_mul,
      Matrix.mul_diagonal] at hentry
    have hzero : ((d i : E) - (e j : E)) * q.val i j = 0 := by
      rw [sub_mul, hentry, mul_comm (e j : E), sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)
  apply (B.map_mem_leviSubgroup_iff φ.injective p).mp
  have hleft : B.leviEmbedding E s ∈ B.leviSubgroup E := ⟨s, rfl⟩
  have hright : B.leviEmbedding E t ∈ B.leviSubgroup E := ⟨t, rfl⟩
  have hx := (B.leviSubgroup E).mul_mem
    ((B.leviSubgroup E).mul_mem hleft hmem) ((B.leviSubgroup E).inv_mem hright)
  convert hx using 1
  dsimp only [q, ψ]
  group

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- A regular semisimple conjugacy class determines the ordered block shape of
its slope chamber. A conjugator between chamber representatives belongs to that
block Levi. -/
def CompactJacquetSlopeConjugacyStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (B C : BlockShape n)
    (m : B.Levi F) (m' : C.Levi F) (p : GeneralLinear n F),
    IsRegularSemisimple (B.leviEmbedding F m) →
    m ∈ compactJacquetSlopeChamber B → m' ∈ compactJacquetSlopeChamber C →
    p⁻¹ * B.leviEmbedding F m * p = C.leviEmbedding F m' →
    B = C ∧ p ∈ B.leviSubgroup F

theorem compactJacquetSlopeConjugacy : CompactJacquetSlopeConjugacyStatement.{u} := by
  intro F _ _ _ _ n B C m m' p hm hs hs' hp
  let χ := (B.leviEmbedding F m).val.charpoly
  let E := SplittingField χ
  let _ : NontriviallyNormedField F := LocalGalois.localNormedField F
  let _ : ValuativeRel E := FiniteExtension.valuativeRel F E
  let φ := algebraMap F E
  have hsplit : (χ.map φ).Splits := SplittingField.splits χ
  have hχ' : (C.leviEmbedding F m').val.charpoly = χ := by rw [← hp, charpoly_conj]
  have hm' : IsRegularSemisimple (C.leviEmbedding F m') :=
    hp ▸ isRegularSemisimple_conj hm p
  obtain ⟨s, d, hd⟩ := exists_blockDiagonalization_of_splits B φ m hm hsplit
  obtain ⟨t, e, he⟩ := exists_blockDiagonalization_of_splits C φ m' hm' (hχ'.symm ▸ hsplit)
  exact slopeChamber_conj_of_diagonalizations B C φ (FiniteExtension.algebraMap_vle_iff F E)
    m m' hs hs' p hp s t d e hd he

end Langlands.BaseChange
