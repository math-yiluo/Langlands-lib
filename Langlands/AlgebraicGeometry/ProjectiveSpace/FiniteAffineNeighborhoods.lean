import Langlands.AlgebraicGeometry.ProjectiveSpace.CoordinateCoverProof
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Order.Preorder.Finite

/-! # Affine neighborhoods of finite sets in projective space -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped BigOperators

universe u

namespace Langlands.AlgebraicGeometry

variable (R : Type u) [CommRing R] (n : ℕ)

local notation "𝒜" => projectiveSpaceGrading R n
local notation "𝒫" => ProjectiveSpectrum 𝒜
local notation "C" => ProjectiveCoordinateRing R n

private theorem exists_coordinate_not_mem (x : 𝒫) :
    ∃ i : Fin (n + 1), (MvPolynomial.X i : C) ∉ x.asHomogeneousIdeal := by
  have hx : x ∈ ⨆ i : Fin (n + 1), projectiveSpaceCoordinateOpen R n i := by
    rw [iSup_projectiveSpaceCoordinateOpen]
    trivial
  exact TopologicalSpace.Opens.mem_iSup.mp hx

private theorem exists_homogeneous_separator (x y : 𝒫) (hyx : ¬ y ≤ x) :
    ∃ (d : ℕ) (f : C), f ∈ 𝒜 d ∧ f ∈ y.asHomogeneousIdeal ∧ f ∉ x.asHomogeneousIdeal := by
  obtain ⟨f, hy, hx⟩ := IsConcreteLE.not_le_iff_exists.mp
    (show ¬ y.asHomogeneousIdeal ≤ x.asHomogeneousIdeal from hyx)
  let g (i : ℕ) : C := DirectSum.decompose 𝒜 f i
  have hnot : ¬ ∀ i, g i ∈ x.asHomogeneousIdeal :=
    fun hall => hx ((x.asHomogeneousIdeal.isHomogeneous.mem_iff 𝒜).mpr hall)
  obtain ⟨i, hi⟩ := not_forall.mp hnot
  exact ⟨i, g i, (DirectSum.decompose 𝒜 f i).property,
    (y.asHomogeneousIdeal.isHomogeneous.mem_iff 𝒜).mp hy i, hi⟩

private theorem exists_homogeneous_separator_finset (F : Finset 𝒫) (x : 𝒫)
    (hF : ∀ y ∈ F, ¬ y ≤ x) :
    ∃ (d : ℕ) (f : C), 0 < d ∧ f ∈ 𝒜 d ∧
      (∀ y ∈ F, f ∈ y.asHomogeneousIdeal) ∧ f ∉ x.asHomogeneousIdeal := by
  classical
  obtain ⟨i, hi⟩ := exists_coordinate_not_mem R n x
  choose d f hf hmem hnot using fun y : F =>
    exists_homogeneous_separator R n x y (hF y y.property)
  let D := ∑ y : F, d y
  let v : C := ∏ y : F, f y
  have hv : v ∈ 𝒜 D := SetLike.prod_mem_graded 𝒜 d f (fun y _ => hf y)
  have hv_mem (y : 𝒫) (hy : y ∈ F) : v ∈ y.asHomogeneousIdeal := by
    change (∏ z : F, f z) ∈ y.asHomogeneousIdeal.toIdeal
    exact Ideal.IsPrime.prod_mem_iff.mpr ⟨⟨y, hy⟩, Finset.mem_univ _, hmem ⟨y, hy⟩⟩
  have hv_not : v ∉ x.asHomogeneousIdeal := by
    change (∏ z : F, f z) ∉ x.asHomogeneousIdeal.toIdeal
    intro hvx
    obtain ⟨y, _, hy⟩ := Ideal.IsPrime.prod_mem_iff.mp hvx
    exact hnot y hy
  refine ⟨D + 1, v * MvPolynomial.X i, Nat.succ_pos _, ?_, ?_, ?_⟩
  · exact SetLike.mul_mem_graded hv (projectiveSpace_X_mem R n i)
  · intro y hy
    exact y.asHomogeneousIdeal.toIdeal.mul_mem_right _ (hv_mem y hy)
  · intro hx
    exact (x.isPrime.mem_or_mem hx).elim hv_not hi

private theorem exists_homogeneous_avoiding_antichain (F : Finset 𝒫)
    (hF : ∀ x ∈ F, ∀ y ∈ F, y ≠ x → ¬ y ≤ x) :
    ∃ (d : ℕ) (f : C), 0 < d ∧ f ∈ 𝒜 d ∧ ∀ x ∈ F, f ∉ x.asHomogeneousIdeal := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, MvPolynomial.X 0, Nat.one_pos, projectiveSpace_X_mem R n 0, by simp⟩
  | @insert x F hx ih =>
    obtain ⟨a, f, ha, hf, hnot⟩ := ih
      (fun z hz y hy hne => hF z (Finset.mem_insert_of_mem hz) y (Finset.mem_insert_of_mem hy) hne)
    by_cases hfx : f ∈ x.asHomogeneousIdeal
    · obtain ⟨b, g, hb, hg, hgF, hgx⟩ := exists_homogeneous_separator_finset R n F x
        (fun y hy => hF x (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy)
          (fun he => hx (he ▸ hy)))
      refine ⟨a * b, f ^ b + g ^ a, Nat.mul_pos ha hb, ?_, ?_⟩
      · refine Submodule.add_mem _ ?_ ?_
        · simpa only [smul_eq_mul, mul_comm b a] using SetLike.pow_mem_graded b hf
        · simpa only [smul_eq_mul] using SetLike.pow_mem_graded a hg
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyF
        · change f ^ b + g ^ a ∉ y.asHomogeneousIdeal.toIdeal
          rw [y.asHomogeneousIdeal.toIdeal.add_mem_iff_right
            ((y.isPrime.pow_mem_iff_mem b hb).mpr hfx), y.isPrime.pow_mem_iff_mem a ha]
          exact hgx
        · change f ^ b + g ^ a ∉ y.asHomogeneousIdeal.toIdeal
          rw [y.asHomogeneousIdeal.toIdeal.add_mem_iff_left
            ((y.isPrime.pow_mem_iff_mem a ha).mpr (hgF y hyF)), y.isPrime.pow_mem_iff_mem b hb]
          exact hnot y hyF
    · exact ⟨a, f, ha, hf, fun y hy => (Finset.mem_insert.mp hy).elim
        (fun he => he.symm ▸ hfx) (hnot y)⟩

/-- Every finite set of points of projective space over an affine base lies in
a single affine standard open. -/
theorem exists_affineOpen_projectiveSpace (F : Finset (ProjectiveSpace R n)) :
    ∃ U : (ProjectiveSpace R n).Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U := by
  classical
  change Finset 𝒫 at F
  let M := F.filter (fun x => Maximal (· ∈ F) x)
  have hM : ∀ x ∈ M, ∀ y ∈ M, y ≠ x → ¬ y ≤ x := by
    intro x hx y hy hne hyx
    have hxF := (Finset.mem_filter.mp hx).1
    have hymax := (Finset.mem_filter.mp hy).2
    exact hne (le_antisymm hyx (hymax.le_of_ge hxF hyx))
  obtain ⟨d, f, hd, hf, hnot⟩ := exists_homogeneous_avoiding_antichain R n M hM
  refine ⟨Proj.basicOpen 𝒜 f, Proj.isAffineOpen_basicOpen 𝒜 f hf hd, ?_⟩
  intro x hx
  obtain ⟨y, hxy, hy⟩ := F.exists_le_maximal hx
  exact fun h => hnot y (Finset.mem_filter.mpr ⟨hy.prop, hy⟩) (hxy h)

/-- Over an affine base, the inverse image of a projective standard affine
open gives one affine neighborhood of any finite set in a projective scheme. -/
theorem IsHProjective.exists_affineOpen_finset {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} (hf : IsHProjective f) (F : Finset X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U := by
  classical
  obtain ⟨m, i, hi, _⟩ := hf
  obtain ⟨U, hU, hF⟩ := exists_affineOpen_projectiveSpace R m (F.image i)
  let := hi
  exact ⟨i ⁻¹ᵁ U, hU.preimage i, fun x hx => hF (i x) (Finset.mem_image_of_mem i hx)⟩

/-- Every finite set in a single fiber is contained in an affine open of the source. -/
def HasFiberwiseAffineNeighborhoods {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∀ (F : Finset X) (t : S), (∀ x ∈ F, f x = t) →
    ∃ W : X.Opens, IsAffineOpen W ∧ ∀ x ∈ F, x ∈ W

/-- Local H-projectivity over the affine opens of the base gives a common affine
neighborhood of any finite subset of a fiber. -/
theorem hasFiberwiseAffineNeighborhoods_of_locally_hProjective {X S : Scheme.{u}}
    (f : X ⟶ S)
    (h : ∀ U : S.affineOpens, IsHProjective (R := Γ(U.1.toScheme, ⊤))
      (pullback.snd f U.1.ι ≫ U.1.toScheme.isoSpec.hom)) :
    HasFiberwiseAffineNeighborhoods f := by
  classical
  intro F t hF
  obtain ⟨U, hU, ht, _⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⊤ : S.Opens)) (x := t) (by trivial)
  let U' : S.affineOpens := ⟨U, hU⟩
  let i := pullback.fst f U.ι
  have hmem (x : F) : (x : X) ∈ i.opensRange := by
    change (x : X) ∈ (pullback.fst f U.ι).opensRange
    rw [Scheme.Hom.opensRange_pullbackFst, Scheme.Opens.opensRange_ι]
    change f (x : X) ∈ U
    rwa [hF x x.property]
  choose lift hlift using fun x : F => Scheme.Hom.mem_opensRange.mp (hmem x)
  let G : Finset ↥(pullback f U.ι) := Finset.univ.image lift
  obtain ⟨W, hW, hG⟩ := IsHProjective.exists_affineOpen_finset _ (h U') G
  let : IsAffine W.toScheme := hW
  refine ⟨(W.ι ≫ i).opensRange, isAffineOpen_opensRange _, ?_⟩
  intro x hx
  have hxW := hG (lift ⟨x, hx⟩) (Finset.mem_image_of_mem lift (Finset.mem_univ _))
  exact Scheme.Hom.mem_opensRange.mpr ⟨⟨lift ⟨x, hx⟩, hxW⟩, hlift ⟨x, hx⟩⟩

#print axioms exists_coordinate_not_mem
#print axioms exists_homogeneous_separator
#print axioms exists_homogeneous_separator_finset
#print axioms exists_homogeneous_avoiding_antichain
#print axioms exists_affineOpen_projectiveSpace
#print axioms IsHProjective.exists_affineOpen_finset
#print axioms hasFiberwiseAffineNeighborhoods_of_locally_hProjective

end Langlands.AlgebraicGeometry
