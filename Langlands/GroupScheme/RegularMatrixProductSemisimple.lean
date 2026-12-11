import Langlands.BaseChange.RegularSemisimpleOrbit
import Langlands.GroupScheme.RegularMatrixProductCentralizer

/-! # Split centralizers of regular points in products of general linear groups -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- An ambient isomorphism transports a represented point centralizer by postcomposition. -/
theorem isRepresentedBy_pointCentralizer_comp_iso {S : Scheme.{u}}
    {G G' H : GroupScheme S} {z : 𝟙_ (Over S) ⟶ G.X} {j : H ⟶ G}
    (hj : (G.pointCentralizer z).IsRepresentedBy j) (e : G ≅ G') :
    (G'.pointCentralizer (z ≫ e.hom.hom.hom)).IsRepresentedBy (j ≫ e.hom) := by
  refine ⟨(hj.comp_iso e).1, ?_⟩
  ext T y
  let eT : (T ⟶ G.X) ≃* (T ⟶ G'.X) := ((yonedaGrp.mapIso e).app (op T)).groupIsoToMulEquiv
  obtain ⟨x, rfl⟩ := eT.surjective y
  change x ≫ e.hom.hom.hom ∈ (SubgroupFunctor.range (j ≫ e.hom)).carrier T ↔
    x ≫ e.hom.hom.hom ∈ (G'.pointCentralizer (z ≫ e.hom.hom.hom)).carrier T
  have hx : (x ≫ e.hom.hom.hom) ≫ e.inv.hom.hom = x := by
    rw [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id]
  rw [MaximalTorusParameterExistence.mem_range_comp_iso_iff, hx, hj.2,
    mem_pointCentralizer, mem_pointCentralizer, ← Category.assoc]
  change x * (toUnit T ≫ z) = (toUnit T ≫ z) * x ↔
    eT x * eT (toUnit T ≫ z) = eT (toUnit T ≫ z) * eT x
  rw [← map_mul, ← map_mul, eT.injective.eq_iff]

namespace GeneralLinearProduct

private theorem exists_distinct_diagonal_conjugate {k : Type u} [Field k] [IsAlgClosed k]
    {n : ℕ} (x : Matrix (Fin n) (Fin n) k) (hx : x.charpoly.Separable) :
    ∃ (g : Matrix.GeneralLinearGroup (Fin n) k) (d : Fin n → k),
      Function.Injective d ∧
      (↑(g⁻¹) : Matrix (Fin n) (Fin n) k) * x * (↑g : Matrix (Fin n) (Fin n) k) =
        Matrix.diagonal d := by
  let roots := x.charpoly.roots.toList
  have hs := IsAlgClosed.splits x.charpoly
  have hn : roots.length = n := by
    rw [Multiset.length_toList, ← hs.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  let d (i : Fin n) : k := roots.get (Fin.cast hn.symm i)
  have hlist : List.ofFn d = roots :=
    (List.ofFn_congr hn roots.get).symm.trans (List.ofFn_get _)
  have hnodup : roots.Nodup := by
    rw [← Multiset.coe_nodup, Multiset.coe_toList]
    exact Polynomial.nodup_roots hx
  have hd : Function.Injective d :=
    (List.nodup_iff_injective_get.mp hnodup).comp (Fin.cast_injective _)
  have hp : (Matrix.diagonal d).charpoly = x.charpoly := by
    rw [Matrix.charpoly_diagonal, ← List.prod_ofFn]
    change (List.ofFn ((fun t => Polynomial.X - Polynomial.C t) ∘ d)).prod = _
    rw [← List.map_ofFn, hlist, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    exact (hs.eq_prod_roots_of_monic x.charpoly_monic).symm
  obtain ⟨g, hg⟩ := Langlands.BaseChange.exists_matrix_conj_of_charpoly_eq_of_separable
    x (Matrix.diagonal d) hx hp
  exact ⟨g⁻¹, d, hd, by simpa only [inv_inv] using hg⟩

/-- Separable matrix coordinates over an algebraically closed field give a split torus
centralizer in the product. -/
def RegularMatrixProductCentralizerStatement {k : Type u} [Field k] [IsAlgClosed k]
    {n : ℕ} {I : Type u} [Finite I]
    (z : rationalPoints (groupScheme n I (CommRingCat.of k))) : Prop :=
  let R := CommRingCat.of k
  let terminal := 𝟙_ (Over (Spec R))
  let coordinates := pointsEquiv n I R terminal z
  ∀ (e : Γ(terminal.left, ⊤) ≃+* k),
    (∀ i, (((coordinates.1 i : Matrix (Fin n) (Fin n) Γ(terminal.left, ⊤)).map e).charpoly).Separable) →
    ∀ {H : GroupScheme (Spec R)} {j : H ⟶ groupScheme n I R},
      ((groupScheme n I R).pointCentralizer z).IsRepresentedBy j → IsSplitTorus H

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} {I : Type u} [Finite I]

local notation "R" => CommRingCat.of k
local notation "S" => Spec R
local notation "T₀" => 𝟙_ (Over S)
local notation "G" => groupScheme n I R
local notation "coords" => pointsEquiv n I R T₀

/-- Conjugate each matrix factor to a diagonal matrix with distinct entries and use the
all-test diagonal centralizer calculation. -/
theorem regularMatrixProductCentralizer (z : T₀ ⟶ (G).X) :
    RegularMatrixProductCentralizerStatement z := by
  intro e hz H j hj
  choose basis eigen heigen hconj using
    fun i => exists_distinct_diagonal_conjugate _ (hz i)
  let lift : Matrix.GeneralLinearGroup (Fin n) k →*
      Matrix.GeneralLinearGroup (Fin n) Γ((T₀).left, ⊤) :=
    Matrix.GeneralLinearGroup.map e.symm.toRingHom
  let normalize := Matrix.GeneralLinearGroup.map (n := Fin n) e.toRingHom
  have hnormalize (x : Matrix.GeneralLinearGroup (Fin n) k) : normalize (lift x) = x := by
    apply Units.ext
    ext a b
    exact e.apply_symm_apply ((x : Matrix (Fin n) (Fin n) k) a b)
  let g := (coords).symm (fun i => lift (basis i)⁻¹, 1)
  let iso := (G).innerIso g
  let w := z ≫ iso.hom.hom.hom
  have hconstant : (G).constantPoint g T₀ = g := by
    change toUnit T₀ ≫ g = g
    rw [toUnit_unique (toUnit T₀) (𝟙 T₀), Category.id_comp]
  have hg (i : I) : normalize ((coords g).1 i) = (basis i)⁻¹ := by
    dsimp only [g]
    rw [MulEquiv.apply_symm_apply]
    exact hnormalize _
  have hw (i : I) : (((coords w).1 i : Matrix (Fin n) (Fin n) Γ((T₀).left, ⊤)).map e) =
      Matrix.diagonal (eigen i) := by
    change (↑(normalize ((coords (z ≫ iso.hom.hom.hom)).1 i)) :
      Matrix (Fin n) (Fin n) k) = _
    rw [show z ≫ iso.hom.hom.hom = g * z * g⁻¹ from
      ((G).comp_innerIso_hom g T₀ z).trans (by rw [hconstant]), map_mul, map_mul, map_inv]
    change (↑(normalize (((coords g).1 i * (coords z).1 i) * ((coords g).1 i)⁻¹)) :
      Matrix (Fin n) (Fin n) k) = _
    rw [map_mul, map_mul, map_inv, hg, inv_inv]
    exact hconj i
  have hdiag (i : I) : GeneralLinear.IsDiagonalGL ((coords w).1 i) := by
    intro a b hab
    apply e.injective
    exact (congrArg (fun M => M a b) (hw i)).trans
      ((Matrix.diagonal_apply_ne _ hab).trans (map_zero e).symm)
  have hd (i : I) (a b : Fin n) (hab : a ≠ b) : IsUnit
      (((coords w).1 i : Matrix (Fin n) (Fin n) Γ((T₀).left, ⊤)) a a -
       ((coords w).1 i : Matrix (Fin n) (Fin n) Γ((T₀).left, ⊤)) b b) := by
    have hentry (s : Fin n) :
        e (((coords w).1 i : Matrix (Fin n) (Fin n) Γ((T₀).left, ⊤)) s s) = eigen i s :=
      (congrArg (fun M => M s s) (hw i)).trans (Matrix.diagonal_apply_eq _ _)
    apply IsUnit.of_map e
    rw [map_sub, hentry, hentry]
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hab (heigen i h)))
  exact regularDiagonalProductCentralizer w hdiag hd (isRepresentedBy_pointCentralizer_comp_iso hj iso)

end GeneralLinearProduct

end Langlands.GroupScheme
