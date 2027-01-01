import Langlands.GroupScheme.Rational.BruhatOrderStatement
import Langlands.GroupScheme.Rational.BruhatCellAffineSpaceProof
import Langlands.GroupScheme.Rational.BruhatCellDimensionProof
import Langlands.GroupScheme.Rational.BruhatCellProof
import Langlands.GroupScheme.Rational.FiniteFieldDynamicSylow
import Langlands.GroupScheme.Rational.FppfQuotientAction
import Langlands.GroupScheme.Rational.RationalBruhatProof
import Langlands.GroupScheme.Rational.ReductiveWeylFaithfulness
import Langlands.GroupScheme.Rational.SplitSeriesPointCount
import Mathlib.GroupTheory.DoubleCoset

/-! # Counting the rational Bruhat decomposition -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General.RationalPointFamily

namespace Langlands.GroupScheme

open DoubleCoset

private theorem card_of_partition {M W : Type*} [Finite M] [Fintype W] (D : W → Set M)
    (cover : ∀ g, ∃ w, g ∈ D w)
    (unique : ∀ w v, ¬ Disjoint (D w) (D v) → w = v) :
    Nat.card M = ∑ w, Nat.card (D w) := by
  let f : (Σ w, D w) → M := fun x => x.2
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨w, x, hx⟩ ⟨v, y, hy⟩ (h : x = y)
      subst y
      obtain rfl := unique w v (Set.not_disjoint_iff.mpr ⟨x, hx, hy⟩)
      rfl
    · intro g
      obtain ⟨w, hw⟩ := cover g
      exact ⟨⟨w, g, hw⟩, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm.trans Nat.card_sigma

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  {T : CommGroupScheme (Spec (CommRingCat.of k))}

private theorem card_by_double_cosets (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
    [Finite (rationalPoints G)] [Fintype (relativeWeylGroup i)]
    (h : HasRationalBruhatDecomposition i ν)
    (n : relativeWeylGroup i → normalizerPoints i)
    (hn : ∀ w, (QuotientGroup.mk (n w) : relativeWeylGroup i) = w⁻¹) :
    let P := RationalPoint.parabolic (CommGroupScheme.groupHom ν ≫ i)
    Nat.card (rationalPoints G) = ∑ w, Nat.card (doubleCoset (n w).val P P) := by
  let P := RationalPoint.parabolic (CommGroupScheme.groupHom ν ≫ i)
  have heq (x y : normalizerPoints i) :
      y.val ∈ doubleCoset x.val P P ↔
        (QuotientGroup.mk x : relativeWeylGroup i) = QuotientGroup.mk y :=
    mem_doubleCoset.trans (h.2 x y)
  refine card_of_partition (fun w => doubleCoset (n w).val P P) ?_ ?_
  · intro g
    obtain ⟨x, hx, hg⟩ := h.1 g
    let w : relativeWeylGroup i := QuotientGroup.mk (⟨x, hx⟩ : normalizerPoints i)
    have hx' : x ∈ doubleCoset (n w⁻¹).val P P :=
      (heq _ ⟨x, hx⟩).mpr ((hn w⁻¹).trans (inv_inv w))
    refine ⟨w⁻¹, ?_⟩
    rw [← doubleCoset_eq_of_mem hx']
    exact mem_doubleCoset.mpr hg
  · intro w v hne
    have hwv := (heq (n w) (n v)).mp (mem_doubleCoset_of_not_disjoint hne)
    rw [hn, hn] at hwv
    exact inv_injective hwv

private theorem card_image_product (A B : GroupScheme (Spec (CommRingCat.of k)))
    (f : A.X ⊗ B.X ⟶ G.X) (hf : IsImmersion f.left) (D : Set (rationalPoints G))
    (hD : ∀ g, (∃ x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A.X ⊗ B.X,
      x ≫ f = g) ↔ g ∈ D) :
    Nat.card D = Nat.card (rationalPoints A) * Nat.card (rationalPoints B) := by
  let X := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  let e : (rationalPoints A × rationalPoints B) ≃ (X ⟶ A.X ⊗ B.X) :=
    { toFun := fun y => lift y.1 y.2
      invFun := fun x => (x ≫ fst _ _, x ≫ snd _ _)
      left_inv := by intro y; simp
      right_inv := fun x => lift_comp_fst_snd x }
  let F : (X ⟶ A.X ⊗ B.X) → D := fun x => ⟨x ≫ f, (hD _).mp ⟨x, rfl⟩⟩
  have : Mono f := Over.mono_of_mono_left _
  have hF : Function.Bijective F := by
    constructor
    · intro x y h
      exact (cancel_mono f).mp (congrArg Subtype.val h)
    · rintro ⟨g, hg⟩
      obtain ⟨x, hx⟩ := (hD g).mpr hg
      exact ⟨x, Subtype.ext hx⟩
  exact (Nat.card_congr (e.trans (Equiv.ofBijective F hF))).symm.trans (Nat.card_prod _ _)

private theorem card_cell [IsAffineHom G.X.hom] [IsAffine G.X.left]
    (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (hi : IsMaximalSplitTorus i)
    (ν : cocharacterLattice T) (hν : IsGenericCocharacter i ν) (n : normalizerPoints i) :
    let χ := CommGroupScheme.groupHom ν ≫ i
    let χminus := CommGroupScheme.groupHom (Gm.powerHom (Spec (CommRingCat.of k)) (-1)) ≫ χ
    let P := RationalPoint.parabolic χ
    let C := BruhatCell.factor (Dynamic.Affine.unipotentHom χ)
      (Dynamic.Affine.unipotentHom χminus) n.val
    Nat.card (doubleCoset n.val P P) = Nat.card P * Nat.card (rationalPoints C) := by
  intro χ χminus P C
  let p := Dynamic.Affine.parabolicHom χ
  let u := Dynamic.Affine.unipotentHom χ
  let v := Dynamic.Affine.unipotentHom χminus
  have hp := Dynamic.Affine.isRepresentedBy_parabolicHom χ
  have h := rationalBruhatCell k G hG T i hi ν hν _ _ _ p u v hp
    (Dynamic.Affine.isRepresentedBy_unipotentHom χ)
    (Dynamic.Affine.isClosedSubgroup_unipotentHom χ)
    (Dynamic.Affine.isRepresentedBy_unipotentHom χminus) n
  let X := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  let e : rationalPoints (Dynamic.Affine.parabolicScheme χ) ≃* P := hp.pointsEquiv X
  rw [mul_comm, ← Nat.card_congr e.toEquiv]
  apply card_image_product C _ (BruhatCell.parametrization u v p n.val) h.1
  intro g
  rw [h.2, mem_doubleCoset]
  constructor
  · rintro ⟨a, b, hg⟩
    exact ⟨_, (e a).2, _, (e b).2, hg⟩
  · rintro ⟨a, ha, b, hb, hg⟩
    obtain ⟨a', ha'⟩ := e.surjective ⟨a, ha⟩
    obtain ⟨b', hb'⟩ := e.surjective ⟨b, hb⟩
    refine ⟨a', b', ?_⟩
    change g = (e a').val * n.val * (e b').val
    rw [ha', hb']
    exact hg

private theorem card_factor [Finite k] [IsAffineHom G.X.hom] [IsAffine G.X.left]
    (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (hi : IsMaximalSplitTorus i)
    [Mono i.hom.hom.left] (ν : cocharacterLattice T) (hν : IsGenericCocharacter i ν)
    (n : normalizerPoints i) :
    let χ := CommGroupScheme.groupHom ν ≫ i
    let χminus := CommGroupScheme.groupHom (Gm.powerHom (Spec (CommRingCat.of k)) (-1)) ≫ χ
    let C := BruhatCell.factor (Dynamic.Affine.unipotentHom χ)
      (Dynamic.Affine.unipotentHom χminus) n.val
    Nat.card (rationalPoints C) =
      Nat.card k ^ weightedInversionNumber i ν (QuotientGroup.mk n⁻¹) := by
  intro χ χminus C
  have hu := Dynamic.Affine.isClosedSubgroup_unipotentHom χ
  have hv := Dynamic.Affine.isClosedSubgroup_unipotentHom χminus
  let : IsAffineHom C.X.hom :=
    (isClosedSubgroup_subgroupIntersectionHom (hv.comp_iso (G.innerIso n.val)) hu).isAffineHom
  obtain ⟨d, hd, hdim, -⟩ := rationalBruhatCellAffineSpace k G hG T i hi ν hν n
  have hdim' : SmoothOfRelativeDimension
      (weightedInversionNumber i ν (QuotientGroup.mk n⁻¹)) C.X.hom := by
    have h := rationalBruhatCellDimension k G hG T i hi ν hν n
    simpa only [weightedInversionNumber, positiveRelativeRoots, Set.mem_ofPred_eq,
      and_assoc, schemeWeylCharacterAction_mk] using h
  let : Nonempty C.X.left := ⟨(1 : rationalPoints C).left (IsLocalRing.closedPoint k)⟩
  have he := RelativeRoot.relativeDimension_eq C.X.hom hdim hdim'
  exact (RelativeRoot.HasSplitSeries.card_rationalPoints d C hd).trans
    (congrArg (Nat.card k ^ ·) he)

/-- Each rational Bruhat cell contributes the order of the parabolic
times a power of the field size given by its weighted inversion number. -/
theorem bruhatOrder : BruhatOrderStatement.{u} := by
  intro k _ _ G hG T i hi ν
  let := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let := hi.isSplitSubtorus.mono
  let := hG.smooth
  let := finite_rationalPoints_of_finite_field G
  let := hG.finite_relativeWeylGroup i hi
  let := Fintype.ofFinite (relativeWeylGroup i)
  intro hν
  have hn : ∀ w : relativeWeylGroup i, ∃ n : normalizerPoints i,
      (QuotientGroup.mk n : relativeWeylGroup i) = w⁻¹ :=
    fun w => QuotientGroup.mk_surjective w⁻¹
  choose n hn using hn
  rw [card_by_double_cosets i ν (rationalBruhat k G hG T i hi ν hν) n hn,
    finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : (QuotientGroup.mk (n w)⁻¹ : relativeWeylGroup i) = w :=
    (congrArg Inv.inv (hn w)).trans (inv_inv w)
  rw [card_cell hG i hi ν hν (n w), card_factor hG i hi ν hν (n w), hw]

end Langlands.GroupScheme
