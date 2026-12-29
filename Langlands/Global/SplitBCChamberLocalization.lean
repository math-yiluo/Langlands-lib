import Langlands.Global.SplitBCSameLeviIntertwining
import Langlands.Endoscopy.Classical.SplitBCChamberParabolic

/-!
# Global chamber parabolics localize to the p-adic chamber parabolics

For the cuts `c`, a chamber weight `e` of the global split group `splitBC K b n` (module
`Langlands.Global.SplitBCSameLeviIntertwining`) and a chamber label of the local matrix model
(module `Langlands.Endoscopy.Classical.SplitBCChamberParabolic`) differ by a sign: `e` is a
chamber weight exactly when `-e` is a chamber label. At a finite place `v`, for a `p`-adic field
`F` identified with the completion `K_v`, the topological group isomorphism
`finitePointsHomeomorph` carries the local label parabolic and label unipotent subgroups of
`-e` onto the `K_v`-points of the corresponding block intersections of weight `e`.
The chamber parabolics of the local matrix model with Levi component the standard Levi subgroup
are collected in the set `localChamberParabolics F c`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.ClassicalMatrixModel

open _root_.Langlands.Global _root_.Langlands.GroupScheme _root_.Langlands.GroupScheme.GeneralLinear
  _root_.Langlands.Endoscopy

variable {K : Type u} [Field K] {b : SplitBC.Family} {n : ℕ} {c : EvenOrthogonal.Cuts n}

/-- The antidiagonal entries of the Gram matrix are nonzero. -/
theorem gram_apply_rev_ne_zero (x : SplitBC.Index b n) : SplitBC.gram b n K x x.rev ≠ 0 := by
  simp only [SplitBC.gram, Matrix.of_apply, ite_true]
  split_ifs <;> simp

/-- The Gram matrix vanishes off the antidiagonal. -/
theorem gram_apply_ne_zero_iff (x y : SplitBC.Index b n) :
    SplitBC.gram b n K x y ≠ 0 ↔ y = x.rev := by
  constructor
  · intro h
    by_contra hy
    simp only [SplitBC.gram, Matrix.of_apply, hy, ite_false, ne_eq, not_true_eq_false] at h
  · rintro rfl
    exact gram_apply_rev_ne_zero x

/-- A self-dual label has sum zero. -/
theorem sum_eq_zero_of_isSelfDual {lab : SplitBC.Index b n → ℤ} (h : SelfDualBlocks.IsSelfDual lab) :
    ∑ x, lab x = 0 := by
  have hrev : ∑ x : SplitBC.Index b n, lab x.rev = ∑ x, lab x :=
    Fintype.sum_equiv Fin.revPerm _ _ fun x => rfl
  have h' : ∀ x, lab x.rev = -lab x := h
  simp only [h', Finset.sum_neg_distrib] at hrev
  omega

/-- The weights `e` are chamber weights for the cuts `c` exactly when `-e` is a chamber label
of the local matrix models. -/
theorem isChamberWeight_iff_isChamberLabel_neg (e : SplitBC.Index b n → ℤ) :
    IsChamberWeight K b n c e ↔ SplitBC.IsChamberLabel c (fun x => -e x) := by
  have hlev : (∀ x y, e x = e y ↔ cutWeight b n c x = cutWeight b n c y) ↔
      ∀ x y, -e x = -e y ↔ SplitBC.cutLabel b c x = SplitBC.cutLabel b c y := by
    simp only [cutWeight, neg_inj]
  constructor
  · rintro ⟨hf, hl⟩
    refine ⟨fun x => ?_, hlev.1 hl⟩
    have := hf.1 x x.rev (gram_apply_rev_ne_zero x)
    show -e x.rev = - -e x
    omega
  · rintro ⟨hs, hl⟩
    refine ⟨⟨fun x y hxy => ?_, fun _ => ?_⟩, hlev.2 hl⟩
    · rw [(gram_apply_ne_zero_iff x y).1 hxy]
      have := hs x
      simp only at this
      omega
    · have := sum_eq_zero_of_isSelfDual hs
      simp only [Finset.sum_neg_distrib, neg_eq_zero] at this
      exact this

/-- A global chamber weight `e` gives the local chamber label `-e`. -/
theorem IsChamberWeight.isChamberLabel_neg {e : SplitBC.Index b n → ℤ}
    (he : IsChamberWeight K b n c e) : SplitBC.IsChamberLabel c (fun x => -e x) :=
  (isChamberWeight_iff_isChamberLabel_neg e).1 he

/-- A local chamber label `lab` gives the global chamber weight `-lab`. -/
theorem isChamberWeight_neg_of_isChamberLabel {lab : SplitBC.Index b n → ℤ}
    (h : SplitBC.IsChamberLabel c lab) : IsChamberWeight K b n c (fun x => -lab x) :=
  (isChamberWeight_iff_isChamberLabel_neg _).2 (by simpa only [neg_neg] using h)

section Finite

open scoped Langlands.PadicField.CanonicalLocalField

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

/-- The chamber parabolic subgroups of the matrix model over `F` with Levi component the
standard Levi subgroup of the cuts `c`: those of the chamber labels for `c`. -/
def localChamberParabolics (c : EvenOrthogonal.Cuts n) :
    Set (GenericIntertwining.LeviParabolic (SplitBC.standardParabolic (b := b) F c).M) :=
  {Q | ∃ lab h, Q = SplitBC.chamberParabolic F c lab h}

/-- The chamber parabolic of the label `-e` of a global chamber weight `e` is a local chamber
parabolic. -/
theorem chamberParabolic_neg_mem_localChamberParabolics {e : SplitBC.Index b n → ℤ}
    (he : IsChamberWeight K b n c e) :
    SplitBC.chamberParabolic F c (fun x => -e x) he.isChamberLabel_neg ∈
      localChamberParabolics (b := b) F c :=
  ⟨_, _, rfl⟩

/-- The standard parabolic subgroup is a local chamber parabolic. -/
theorem toLevi_mem_localChamberParabolics :
    (SplitBC.standardParabolic (b := b) F c).toLevi ∈ localChamberParabolics (b := b) F c :=
  ⟨_, _, (SplitBC.chamberParabolic_cutLabel F c).symm⟩

variable [NumberField K] (v : FinitePlace K) (eF : F.Carrier ≃+* placeCompletion K (.inr v))
  (heF : Continuous eF) (heF' : Continuous eF.symm) (e : SplitBC.Index b n → ℤ)

/-- At a finite place, the `K_v`-points of the intersection with the GL block parabolic of weights
`e` correspond to the label parabolic subgroup of `-e` of the local matrix model. -/
theorem finitePointsHomeomorph_mem_chamberParabolic_iff (g : SplitBC.points b n F.Carrier) :
    finitePointsHomeomorph v F eF heF heF' g ∈ ((chamberParabolic K b n e).affinePointsTarget
        (chamberParabolicHom K b n e) (placeCompletion K (.inr v))).range ↔
      g ∈ SplitBC.labelParabolic F (fun x => -e x) := by
  rw [FormIsometry.mem_range_parabolicHom_iff, finitePointsHomeomorph,
    affinePointsEquiv_pointsHomeomorph, map_eq_glRingEquiv,
    glRingEquiv_mem_blockParabolicSubgroup_iff]
  change _ ↔ (g : GeneralLinear (SplitBC.size b n) F.Carrier) ∈
    blockParabolicSubgroup F.Carrier (fun x => - -e x)
  simp only [neg_neg]

/-- At a finite place, the `K_v`-points of the intersection with the GL block unipotent subgroup of
weights `e` correspond to the label unipotent subgroup of `-e` of the local matrix model. -/
theorem finitePointsHomeomorph_mem_chamberUnipotent_iff (g : SplitBC.points b n F.Carrier) :
    finitePointsHomeomorph v F eF heF heF' g ∈ ((chamberUnipotent K b n e).affinePointsTarget
        (chamberUnipotentHom K b n e ≫ chamberParabolicHom K b n e)
        (placeCompletion K (.inr v))).range ↔
      g ∈ SplitBC.labelUnipotent F (fun x => -e x) := by
  rw [FormIsometry.mem_range_unipotent_iff, finitePointsHomeomorph,
    affinePointsEquiv_pointsHomeomorph, map_eq_glRingEquiv,
    glRingEquiv_mem_blockUnipotentSubgroup_iff]
  change _ ↔ (g : GeneralLinear (SplitBC.size b n) F.Carrier) ∈
    blockUnipotentSubgroup F.Carrier (fun x => - -e x)
  simp only [neg_neg]

variable {e}

/-- For a global chamber weight `e`, the `K_v`-points of its block parabolic correspond to the
parabolic subgroup of the local chamber parabolic of the label `-e`. -/
theorem finitePointsHomeomorph_mem_chamberParabolic_iff_mem_P (he : IsChamberWeight K b n c e)
    (g : SplitBC.points b n F.Carrier) :
    finitePointsHomeomorph v F eF heF heF' g ∈ ((chamberParabolic K b n e).affinePointsTarget
        (chamberParabolicHom K b n e) (placeCompletion K (.inr v))).range ↔
      g ∈ (SplitBC.chamberParabolic F c (fun x => -e x) he.isChamberLabel_neg).P :=
  finitePointsHomeomorph_mem_chamberParabolic_iff F v eF heF heF' e g

/-- For a global chamber weight `e`, the `K_v`-points of the unipotent radical of its block
parabolic correspond to the unipotent radical of the local chamber parabolic of the label
`-e`. -/
theorem finitePointsHomeomorph_mem_chamberUnipotent_iff_mem_N (he : IsChamberWeight K b n c e)
    (g : SplitBC.points b n F.Carrier) :
    finitePointsHomeomorph v F eF heF heF' g ∈ ((chamberUnipotent K b n e).affinePointsTarget
        (chamberUnipotentHom K b n e ≫ chamberParabolicHom K b n e)
        (placeCompletion K (.inr v))).range ↔
      g ∈ (SplitBC.chamberParabolic F c (fun x => -e x) he.isChamberLabel_neg).N :=
  finitePointsHomeomorph_mem_chamberUnipotent_iff F v eF heF heF' e g

end Finite

end Langlands.Global.ClassicalMatrixModel
