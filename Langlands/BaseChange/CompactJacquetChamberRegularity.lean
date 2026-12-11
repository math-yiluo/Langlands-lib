import Langlands.BaseChange.CompactJacquetSlopeConjugacy
import Langlands.BaseChange.CompactJacquetLeviSlopeChart

/-! # Regularity on the ordered slope chamber -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear Jacquet JacquetLanglands LocalField _root_.Polynomial ValuativeRel

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (B : BlockShape n)

/-- In the slope chamber, ambient regularity is equivalent to regularity of each block. -/
def CompactJacquetChamberRegularityStatement
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n : ℕ} (B : BlockShape n) : Prop :=
  ∀ m : B.Levi F, m ∈ compactJacquetSlopeChamber B →
    (IsRegularSemisimple (B.leviEmbedding F m) ↔ ∀ i, IsRegularSemisimple (m i))

theorem compactJacquetChamberRegularity : CompactJacquetChamberRegularityStatement (F := F) B := by
  intro m hm
  refine ⟨isRegularSemisimple_block B, ?_⟩
  intro hreg
  let g := B.leviEmbedding F m
  let E := SplittingField g.val.charpoly
  let _ : NontriviallyNormedField F := LocalGalois.localNormedField F
  let _ : ValuativeRel E := FiniteExtension.valuativeRel F E
  let φ := algebraMap F E
  have hsplit : (g.val.charpoly.map φ).Splits := SplittingField.splits _
  have h (i : Fin B.length) : ∃ (s : GeneralLinear (B.size i) E) (d : Fin (B.size i) → Eˣ),
      s⁻¹ * Matrix.GeneralLinearGroup.map φ (m i) * s = Iwasawa.diagonalUnits d ∧
      Function.Injective (fun j => (d j : E)) := by
    let M := Matrix.GeneralLinearGroup.map φ (m i)
    have hmap : M.val.charpoly = (m i).val.charpoly.map φ := Matrix.charpoly_map _ _
    have hs : M.val.charpoly.Splits := by
      rw [hmap]
      exact hsplit.of_dvd ((Matrix.charpoly_monic _).map φ).ne_zero
        (Polynomial.map_dvd _ (charpoly_dvd_of_leviEmbedding B m i))
    have hsep : M.val.charpoly.Separable := hmap.symm ▸ (hreg i).map
    obtain ⟨s, d, hd, _⟩ := exists_conj_diagonal_of_splits M M.val.charpoly
      (Matrix.charpoly_monic _).ne_zero hs (nodup_roots hsep) (Matrix.aeval_self_charpoly _)
    have hc := charpoly_conj s M
    rw [hd, Iwasawa.diagonalUnits_val, Matrix.charpoly_diagonal] at hc
    exact ⟨s, d, hd, separable_prod_X_sub_C_iff.mp (hc.symm ▸ hsep)⟩
  choose s d hs hinj using h
  let a : Fin n → Eˣ := fun x => d (B.indexEquiv.symm x).1 (B.indexEquiv.symm x).2
  have ha : (B.leviEmbedding E s)⁻¹ * Matrix.GeneralLinearGroup.map φ g *
      B.leviEmbedding E s = Iwasawa.diagonalUnits a := by
    change (B.leviEmbedding E s)⁻¹ *
      Matrix.GeneralLinearGroup.map φ (B.leviEmbedding F m) * B.leviEmbedding E s = _
    rw [map_leviEmbedding, ← map_inv, ← map_mul, ← map_mul, ← leviEmbedding_diagonalUnits B d]
    exact congrArg (B.leviEmbedding E) (funext hs)
  have hord := (mem_compactJacquetSlopeChamber_iff_diagonal B φ
    (FiniteExtension.algebraMap_vle_iff F E) m s a ha).mp hm
  have hinj' : Function.Injective (fun x => (a x : E)) := by
    intro x y heq
    have hblock : B.coordinateBlock x = B.coordinateBlock y := by
      rcases lt_trichotomy (B.coordinateBlock x) (B.coordinateBlock y) with hlt | he | hlt
      · exact False.elim ((hord.2 x y hlt).ne (congrArg (valuation E) heq))
      · exact he
      · exact False.elim ((hord.2 y x hlt).ne (congrArg (valuation E) heq.symm))
    obtain ⟨⟨i, j⟩, rfl⟩ := B.indexEquiv.surjective x
    obtain ⟨⟨k, l⟩, rfl⟩ := B.indexEquiv.surjective y
    simp only [B.coordinateBlock_indexEquiv] at hblock
    subst k
    have hj : B.indexEquiv.symm (B.indexEquiv ⟨i, j⟩) = ⟨i, j⟩ :=
      B.indexEquiv.symm_apply_apply _
    have hl : B.indexEquiv.symm (B.indexEquiv ⟨i, l⟩) = ⟨i, l⟩ :=
      B.indexEquiv.symm_apply_apply _
    let entry : (Σ b : Fin B.length, Fin (B.size b)) → E := fun p => d p.1 p.2
    have hentry : entry ⟨i, j⟩ = entry ⟨i, l⟩ :=
      (congrArg entry hj).symm.trans (heq.trans (congrArg entry hl))
    exact congrArg (fun t => B.indexEquiv ⟨i, t⟩) (hinj i hentry)
  have hc := charpoly_conj (B.leviEmbedding E s) (Matrix.GeneralLinearGroup.map φ g)
  rw [ha, Iwasawa.diagonalUnits_val, Matrix.charpoly_diagonal] at hc
  change g.val.charpoly.Separable
  rw [← Polynomial.separable_map φ, ← Matrix.charpoly_map]
  exact hc ▸ separable_prod_X_sub_C_iff.mpr hinj'

end Langlands.BaseChange
