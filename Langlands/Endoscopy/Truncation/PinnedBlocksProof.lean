import Langlands.Endoscopy.Truncation.PinnedBlocks
import Langlands.Representation.Classification.ParabolicConeSubgroupProof

/-! # The split pinned involution and its action on standard block subgroups -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.Endoscopy.Truncation

open GroupScheme GroupScheme.GeneralLinear TwistedAubert Aubert.ActualCutComplex

universe u v

variable {n : ℕ}

section Matrices

variable {A : Type u} [CommRing A]

/-- Inverse transpose, simultaneous reversal of the two indices, and conjugation
by the alternating diagonal. -/
def pinnedMatrix (n : ℕ) (A : Type u) [CommRing A] : GL (Fin n) A ≃* GL (Fin n) A :=
  ((matrixContragredient (Fin n) A).trans (Langlands.GeneralLinear.reindex Fin.revPerm)).trans
    (MulAut.conj (diagonalUnits A (fun i : Fin n => (i.val : ℤ)) (-1)))

theorem pinnedMatrix_entry (g : GL (Fin n) A) (i j : Fin n) :
    (pinnedMatrix n A g).val i j = (-1) ^ i.val * (g⁻¹).val j.rev i.rev * (-1) ^ j.val := by
  simp only [pinnedMatrix, MulEquiv.trans_apply, MulAut.conj_apply, ← map_inv, inv_neg_one,
    Units.val_mul, coe_diagonalUnits, Matrix.mul_diagonal, Matrix.diagonal_mul,
    zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  rfl

theorem pinnedMatrix_map {B : Type v} [CommRing B] (f : A →+* B) (g : GL (Fin n) A) :
    pinnedMatrix n B (Matrix.GeneralLinearGroup.map f g) =
      Matrix.GeneralLinearGroup.map f (pinnedMatrix n A g) := by
  apply Units.ext
  ext i j
  rw [pinnedMatrix_entry, ← map_inv, Matrix.GeneralLinearGroup.map_apply,
    Matrix.GeneralLinearGroup.map_apply, pinnedMatrix_entry]
  simp only [map_mul, map_pow, map_neg, map_one]

theorem pinnedMatrix_involutive (g : GL (Fin n) A) :
    pinnedMatrix n A (pinnedMatrix n A g) = g := by
  have sign (k : Fin n) : (-1 : A) ^ k.val * (-1) ^ k.rev.val = (-1) ^ (n - 1) := by
    rw [← pow_add, Fin.val_rev, show k.val + (n - (k.val + 1)) = n - 1 by omega]
  apply Units.ext
  ext i j
  rw [pinnedMatrix_entry, ← map_inv, pinnedMatrix_entry, inv_inv, Fin.rev_rev, Fin.rev_rev]
  calc
    _ = g.val i j * (((-1 : A) ^ i.val * (-1) ^ i.rev.val) *
        ((-1) ^ j.val * (-1) ^ j.rev.val)) := by ac_rfl
    _ = g.val i j := by rw [sign, sign, ← pow_add, ← two_mul, pow_mul]; simp

end Matrices

section Schemes

variable (R : CommRingCat.{u}) (n : ℕ)

private def pinnedPoints (T : Over (Spec R)) :
    (T ⟶ (groupScheme (Fin n) R).X) ≃* (T ⟶ (groupScheme (Fin n) R).X) :=
  (pointsEquiv (Fin n) R T).trans
    ((pinnedMatrix n Γ(T.left, ⊤)).trans (pointsEquiv (Fin n) R T).symm)

private theorem pointsEquiv_pinnedPoints (T : Over (Spec R))
    (x : T ⟶ (groupScheme (Fin n) R).X) :
    pointsEquiv (Fin n) R T (pinnedPoints R n T x) =
      pinnedMatrix n Γ(T.left, ⊤) (pointsEquiv (Fin n) R T x) :=
  (pointsEquiv (Fin n) R T).apply_symm_apply _

private theorem pinnedPoints_naturality {T T' : Over (Spec R)} (a : T' ⟶ T)
    (x : T ⟶ (groupScheme (Fin n) R).X) :
    pinnedPoints R n T' (a ≫ x) = a ≫ pinnedPoints R n T x := by
  apply (pointsEquiv (Fin n) R T').injective
  rw [pointsEquiv_pinnedPoints, pointsEquiv_naturality, pointsEquiv_naturality,
    pointsEquiv_pinnedPoints, pinnedMatrix_map]

/-- The split pinned automorphism of the general linear group scheme. -/
def pinnedIso : groupScheme (Fin n) R ≅ groupScheme (Fin n) R :=
  isoOfPoints (pinnedPoints R n) (pinnedPoints_naturality R n)

theorem pointsEquiv_pinnedIso (T : Over (Spec R)) (x : T ⟶ (groupScheme (Fin n) R).X) :
    pointsEquiv (Fin n) R T (x ≫ (pinnedIso R n).hom.hom.hom) =
      pinnedMatrix n Γ(T.left, ⊤) (pointsEquiv (Fin n) R T x) := by
  rw [pinnedIso, comp_isoOfPoints_hom _ (pinnedPoints_naturality R n), pointsEquiv_pinnedPoints]

theorem affinePointsEquiv_pinnedIso (S : CommAlgCat.{u} R)
    (x : (algSpec R).obj (op S) ⟶ (groupScheme (Fin n) R).X) :
    affinePointsEquiv (Fin n) R S (x ≫ (pinnedIso R n).hom.hom.hom) =
      pinnedMatrix n S (affinePointsEquiv (Fin n) R S x) := by
  apply (ConcreteCategory.bijective_of_isIso
    ((functor (Fin n) R).map (Corepresented.affineSectionsIso S).inv)).1
  change Matrix.GeneralLinearGroup.map _ _ = Matrix.GeneralLinearGroup.map _ _
  rw [← pointsEquiv_eq_affinePointsEquiv, ← pinnedMatrix_map, ← pointsEquiv_eq_affinePointsEquiv]
  exact pointsEquiv_pinnedIso R n _ x

theorem isPinned_pinnedIso : IsPinned (pinnedIso R n) where
  square := by
    apply hom_ext_points
    intro T x
    apply (pointsEquiv (Fin n) R T).injective
    rw [Grp.comp_hom_hom, ← Category.assoc, pointsEquiv_pinnedIso, pointsEquiv_pinnedIso,
      pinnedMatrix_involutive, Grp.id_hom_hom, Category.comp_id]
  entry T x i j := by rw [pointsEquiv_pinnedIso, pinnedMatrix_entry]
  affine S x i j := by rw [affinePointsEquiv_pinnedIso, pinnedMatrix_entry]

end Schemes

section Blocks

open Geometric Aubert
open Langlands.GeneralLinear (BlockShape)

private theorem reflect_twice (s : Cuts n) : reflect (reflect s) = s := by
  have h : (roots n).toEmbedding.trans (roots n).toEmbedding = Function.Embedding.refl _ := by
    ext i : 1
    exact Fin.rev_rev i
  rw [reflect, reflect, Finset.map_map, h, Finset.map_refl]

/-- Reversing a cut exchanges its two sides, so it preserves the test of
whether two reversed indices lie in the same block. -/
private theorem sameBlock_rev (s : Cuts n) (i j : Fin n) :
    blockIndex (shape (reflect s)) i.rev = blockIndex (shape (reflect s)) j.rev ↔
      blockIndex (shape s) i = blockIndex (shape s) j := by
  rw [blockIndex_eq_iff_cut_sides, blockIndex_eq_iff_cut_sides]
  simp only [shape, BlockShape.cuts_cutEquiv_symm, reflect, Finset.forall_mem_map]
  refine forall_congr' fun a => forall_congr' fun _ => ?_
  change (i.rev.val ≤ a.rev.val ↔ j.rev.val ≤ a.rev.val) ↔ (i.val ≤ a.val ↔ j.val ≤ a.val)
  simp only [Fin.val_rev]
  omega

private theorem blockOrder_rev (s : Cuts n) {i j : Fin n}
    (h : blockIndex (shape s) i < blockIndex (shape s) j) :
    blockIndex (shape (reflect s)) j.rev < blockIndex (shape (reflect s)) i.rev := by
  have hij : i < j := lt_of_not_ge fun hji => h.not_ge (blockIndex_monotone _ hji)
  exact lt_of_le_of_ne (blockIndex_monotone _ (Fin.rev_le_rev.mpr hij.le))
    (mt (sameBlock_rev s j i).mp h.ne')

variable {R : CommRingCat.{u}} {e : groupScheme (Fin n) R ≅ groupScheme (Fin n) R}

/-- For two involutions, transport in one direction implies equality of the
inverse images. -/
private theorem IsPinned.comap_reflect (he : IsPinned e)
    (H : Cuts n → SubgroupFunctor (groupScheme (Fin n) R))
    (h : ∀ (s : Cuts n) (T : Over (Spec R)) (x : T ⟶ (groupScheme (Fin n) R).X),
      x ∈ (H (reflect s)).carrier T → x ≫ e.hom.hom.hom ∈ (H s).carrier T)
    (s : Cuts n) : (H (reflect s)).comap e.hom = H s := by
  refine SubgroupFunctor.ext fun T => Subgroup.ext fun x => ?_
  rw [SubgroupFunctor.mem_comap]
  constructor
  · intro hx
    have hh := h s T _ hx
    rwa [Category.assoc, ← Grp.comp_hom_hom, he.square, Grp.id_hom_hom, Category.comp_id] at hh
  · intro hx
    exact h (reflect s) T x (by rwa [reflect_twice])

/-- The signed formula and the square identity determine the inverse images
of the three standard block subgroups on all test schemes. -/
theorem IsPinned.reversesBlocks (he : IsPinned e) : ReversesBlocks e where
  parabolic := by
    apply he.comap_reflect (fun s => blockShapeParabolic (shape s) R)
    intro s T x hx
    change pointsEquiv (Fin n) R T x ∈ (shape (reflect s)).parabolic Γ(T.left, ⊤) at hx
    have hi := ((shape (reflect s)).parabolic Γ(T.left, ⊤)).inv_mem hx
    apply (mem_parabolic_iff_blockIndex _ (shape s) (pointsEquiv (Fin n) R T _)).mpr
    intro i j h
    rw [he.entry, (mem_parabolic_iff_blockIndex _ _ _).mp hi _ _ (blockOrder_rev s h),
      mul_zero, zero_mul]
  levi := by
    apply he.comap_reflect (fun s => blockShapeLevi (shape s) R)
    intro s T x hx
    change pointsEquiv (Fin n) R T x ∈ (shape (reflect s)).leviSubgroup Γ(T.left, ⊤) at hx
    have hi := ((shape (reflect s)).leviSubgroup Γ(T.left, ⊤)).inv_mem hx
    apply (mem_leviSubgroup_iff_blockIndex (shape s) _ (pointsEquiv (Fin n) R T _)).mpr
    intro i j h
    have hne := mt (sameBlock_rev s j i).mp (Ne.symm h)
    rw [he.entry, (mem_leviSubgroup_iff_blockIndex _ _ _).mp hi _ _ hne, mul_zero, zero_mul]
  radical := by
    apply he.comap_reflect (fun s => blockShapeUnipotent (shape s) R)
    intro s T x hx
    change pointsEquiv (Fin n) R T x ∈ (shape (reflect s)).unipotentSubgroup Γ(T.left, ⊤) at hx
    have hi := ((shape (reflect s)).unipotentSubgroup Γ(T.left, ⊤)).inv_mem hx
    apply (mem_unipotentSubgroup_iff_blockIndex (shape s) (pointsEquiv (Fin n) R T _)).mpr
    intro i j h
    have hr : blockIndex (shape (reflect s)) i.rev ≤ blockIndex (shape (reflect s)) j.rev := by
      rcases h.lt_or_eq with hlt | heq
      · exact (blockOrder_rev s hlt).le
      · exact ((sameBlock_rev s i j).mpr heq.symm).le
    rw [he.entry, (mem_unipotentSubgroup_iff_blockIndex _ _).mp hi _ _ hr]
    by_cases hij : i = j
    · subst j
      simp [← pow_add, ← two_mul, pow_mul]
    · have hji : j.rev ≠ i.rev := fun eq => hij (Fin.rev_injective eq).symm
      simp [hij, hji]

end Blocks

theorem pinnedBlocks : PinnedBlocksStatement.{u} := by
  intro R n
  exact ⟨pinnedIso R n, isPinned_pinnedIso R n, (isPinned_pinnedIso R n).reversesBlocks⟩

end Langlands.Endoscopy.Truncation
