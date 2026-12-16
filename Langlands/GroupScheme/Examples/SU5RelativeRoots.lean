import Langlands.GroupScheme.Examples.SU5SplitTorus
import Langlands.GroupScheme.Rational.CrossTorusRootTransport
import Langlands.GroupScheme.Rational.RootSubgroupBaseChange

/-! # Weights, roots and root subgroups for the split torus in SU₅ -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.SU5

open HermitianMatrix SpecialLinear

variable (k L : Type u) [Field k] [Field L] [Algebra k L]
local notation "β" => algebraBaseMap k L

/-- Identification of character lattices via pullback and the coordinate torus isomorphism. -/
def extend : characterLattice (torus k) ≃+ characterLattice (torus L) :=
  (characterLattice.baseChangeEquiv β (torus k) (isSplitTorus_splitTorus _)).trans
    (characterLattice.congr (splitTorus.commBaseChangeIso β (ULift.{u} (Fin 2))))

@[simp] theorem extend_coord (i : Fin 2) : extend k L (coord k i) = coord L i := by
  change (splitTorus.commBaseChangeIso β (ULift.{u} (Fin 2))).inv ≫
    characterLattice.baseChange β (torus k) (coord k i) = _
  rw [Iso.inv_comp_eq, characterLattice.baseChange_apply]
  exact (splitTorus.commBaseChangeIso_hom_proj _ _ _).symm

@[simp] theorem extend_weight (x : Idx) : extend k L (weight k x) = weight L x := by
  rcases x with i | i | i <;> simp [weight]

theorem extend_diff (x y : Idx) : weight L x - weight L y = extend k L (weight k x - weight k y) := by
  rw [map_sub, extend_weight, extend_weight]

theorem mem_restricted_roots (χ : characterLattice (torus k)) :
    χ ∈ roots (CommGroupScheme.groupHom (diagonalMap k) ≫ diagonalTorus middle (CommRingCat.of k)) ↔
      χ ≠ 0 ∧ ∃ x y : Idx, weight k x - weight k y = χ := by
  rw [mem_roots_comp_iff (isSplitTorus_splitTorus _) (isSplitTorus_splitTorus _)]
  constructor
  · rintro ⟨hn, ψ, hψ, rfl⟩
    obtain ⟨x, y, hxy⟩ := exists_coord_of_mem_roots hψ
    have h : ψ = rootChar middle k x y :=
      (GeneralLinear.characterCoordEquiv _ k).injective
        (hxy.trans (characterCoordEquiv_rootChar x y).symm)
    exact ⟨hn, x, y, by rw [h, restrict_rootChar]⟩
  · rintro ⟨hn, x, y, rfl⟩
    have hxy : x ≠ y := by rintro rfl; exact hn (sub_self _)
    exact ⟨hn, rootChar middle k x y, rootChar_mem_roots hxy, restrict_rootChar k x y⟩

variable [Algebra.IsQuadraticExtension k L] [Algebra.IsSeparable k L]

local instance baseChangeAffine (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange β).obj G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom β)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The full relative root set consists of the nonzero differences among the five weights. -/
theorem mem_relativeRoots (χ : characterLattice (torus k)) :
    χ ∈ relativeRoots (inclusion k L) ↔ χ ≠ 0 ∧ ∃ x y : Idx, weight k x - weight k y = χ := by
  have := (reductive k L).smooth
  have := (reductive k L).isAffineHom
  rw [relativeRoots_eq_roots, ← mem_roots_baseChange_iff (K := L) (group k L) (torus k)
      (isSplitTorus_splitTorus _) (inclusion k L) χ,
    ← roots_mem_of_transport_iff (splitTorus.commBaseChangeIso β (ULift.{u} (Fin 2)))
      (GroupModel.splittingIso k L (form k L)) (inclusion_splittingIso k L),
    mem_restricted_roots]
  change (extend k L χ ≠ 0 ∧ ∃ x y, weight L x - weight L y = extend k L χ) ↔ _
  simp only [ne_eq, (extend k L).map_eq_zero_iff, extend_diff k L, (extend k L).injective.eq_iff]

open RelativeRoot

private def pointsIso {B : Scheme.{u}} {G H : GroupScheme B} (e : G ≅ H) (T : Over B) :
    (T ⟶ H.X) ≃* (T ⟶ G.X) where
  toFun x := x ≫ e.inv.hom.hom
  invFun x := x ≫ e.hom.hom.hom
  left_inv x := by
    dsimp only
    rw [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  right_inv x := by
    dsimp only
    rw [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id]
  map_mul' x y := MonObj.mul_comp _ _ _

/-- Read split matrices over `L` as points of the unitary group over `k`. -/
def unsplit (T : Over (Spec (CommRingCat.of L))) :
    (T ⟶ (SpecialLinear.groupScheme Idx (CommRingCat.of L)).X) ≃*
      ((Over.map β).obj T ⟶ (group k L).X) :=
  (pointsIso (GroupModel.splittingIso k L (form k L)) T).trans
    (GroupScheme.baseChangePointsEquiv β (group k L) T)

theorem unsplit_mem_subgroup {T : Over (Spec (CommRingCat.of L))} {x y : Idx}
    {g : T ⟶ (SpecialLinear.groupScheme Idx (CommRingCat.of L)).X}
    (hg : g ∈ (subgroup (diagonalTorus middle (CommRingCat.of L)) (rootChar middle L x y)).carrier T) :
    unsplit k L T g ∈ (subgroup (inclusion k L) (weight k x - weight k y)).carrier ((Over.map β).obj T) := by
  have ht := mem_subgroup_precomp_torus_hom _ _ (diagonalMap L) hg
  rw [restrict_rootChar, extend_diff k L] at ht
  let e := splitTorus.commBaseChangeIso β (ULift.{u} (Fin 2))
  let f := GroupModel.splittingIso k L (form k L)
  have hs := inverse_transport_square e f (inclusion_splittingIso k L)
  have h := comp_mem_subgroup_of_transport e.symm f.inv hs _ ht
  have hc (χ : characterLattice (torus k)) :
      characterLattice.congr e.symm (extend k L χ) = characterLattice.baseChange β (torus k) χ := by
    change e.hom ≫ e.inv ≫ _ = _
    rw [Iso.hom_inv_id_assoc]
    rfl
  rw [hc, subgroup_baseChange, SubgroupFunctor.mem_baseChange] at h
  exact h

end Langlands.GroupScheme.SU5
