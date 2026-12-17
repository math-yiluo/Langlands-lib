import Langlands.Ngo.Counting.GeometricCount
import Langlands.AlgebraicGeometry.PointTopology.FiniteFieldProof
import Langlands.AlgebraicGeometry.PointTopology.AffineWeilRestrictionRepresentability
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.Etale.Field

/-! # A rational model for a geometric translation -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting.TranslationModel

open Langlands.GroupScheme GaloisPoint Langlands.AlgebraicGeometry.PointTopology

universe u

variable {k : Type u} [Field k] [Finite k] {X P : Over (Spec (.of k))}

local notation "K" => AlgebraicClosure k
local notation "T" => ringTest k (AlgebraicClosure k)

lemma rationalize [LocallyOfFiniteType X.hom] (x : T ⟶ X) :
    ∃ n : ℕ, ∃ y : ringTest k (FiniteField.galoisExtension k (n+1)) ⟶ X,
      ringTestMap k (FiniteField.galoisExtension.liftAlgebraicClosure k (n+1)) ≫ y = x := by
  obtain ⟨n,hn,h⟩ := ((finiteFieldPoint k X).2.1 x).2
  obtain _ | n := n
  · omega
  let σ := (geometricFrobeniusField k).hom
  have he (m : ℕ) : ((pointFrobenius k X : _ → _)^[m] x).left =
      (End.of σ ^ m).asHom ≫ x.left := by
    induction m with
    | zero => exact (Category.id_comp _).symm
    | succ m ih =>
      erw [Function.iterate_succ_apply', pow_succ]
      exact (congrArg (σ ≫ ·) ih).trans (Category.assoc _ _ _).symm
  change (pointFrobenius k X : _ → _)^[n+1] x = x at h
  have h' := he (n+1)
  rw [h] at h'
  let z : frobeniusFixedPoints (Iso.refl X) (n+1) := ⟨x.left, Over.w x, by
    erw [Iso.pow_refl, Iso.refl_hom, Over.id_left, Category.comp_id, Iso.pow_hom_eq_pow]
    exact h'⟩
  obtain ⟨y,hy⟩ := (fieldPointsEquivFrobeniusFixedPointsRefl n).surjective z
  exact ⟨n, Over.homMk y.1 y.2, Over.OverMorphism.ext (congrArg Subtype.val hy)⟩

variable {E : Type u} [Field E] [Algebra k E] [Finite E]

lemma finite_points [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] :
    Finite (ringTest k E ⟶ X) := by
  have := X.hom.finite_fieldPoints E
  exact Finite.of_equiv (X.hom.fieldPoints E) (ringPointEquiv k X E).symm

omit [Finite k] in
lemma finite_parameter : IsFinite (ringTest k E).hom := by
  exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

lemma etale_parameter : Etale (ringTest k E).hom := by
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr
    (⟨Algebra.FormallyEtale.of_isSeparable k E, Algebra.FinitePresentation.of_finiteType.mp
      inferInstance⟩ : Algebra.Etale k E))

lemma parameter_iso : IsIso (overFrobenius (ringTest k E)) := by
  let := Fintype.ofFinite k
  let F := FiniteField.frobeniusAlgEquivOfAlgebraic k E
  have h : overFrobenius (ringTest k E) = ringTestMap k F.toAlgHom := by
    ext1
    have he := isFrobenius_overFrobenius_left (ringTest k E) (R := .of E) (𝟙 _)
      (CommRingCat.ofHom F.toAlgHom.toRingHom) (fun a ↦ by rw [Nat.card_eq_fintype_card]; rfl)
    erw [Category.id_comp, Category.comp_id] at he
    exact he
  rw [h]
  exact ⟨ringTestMap k F.symm.toAlgHom, by
    rw [← ringTestMap_comp, show F.toAlgHom.comp F.symm.toAlgHom = AlgHom.id k E from
      AlgHom.ext F.apply_symm_apply, ringTestMap_id], by
    rw [← ringTestMap_comp, show F.symm.toAlgHom.comp F.toAlgHom = AlgHom.id k E from
      AlgHom.ext F.symm_apply_apply, ringTestMap_id]⟩

lemma transitive (x y : T ⟶ ringTest k E) :
    ∃ n, x ≫ frobeniusIterate (overFrobenius (ringTest k E)) n = y := by
  let := Fintype.ofFinite k
  let i := affineRingPointEquiv k E K x
  let j := affineRingPointEquiv k E K y
  obtain ⟨n,hn⟩ := FiniteField.exists_apply_eq_pow_card_pow_of_comp_eq (algebraMap k E)
    («ι» := i.toRingHom) (ι' := j.toRingHom) (by ext c; exact (i.commutes c).trans (j.commutes c).symm)
  refine ⟨n, Over.OverMorphism.ext ?_⟩
  erw [Over.comp_left, isFrobenius_frobeniusIterate_overFrobenius_left _ n x.left
    (powCardPowRingHom k (AlgebraicClosure k) n) (powCardPowRingHom_apply n)]
  have hi : ringTestMap k i = x := ringTestMap_affineRingPointEquiv k x
  have hj : ringTestMap k j = y := ringTestMap_affineRingPointEquiv k y
  erw [← hi, ← hj, ringTestMap_left, ringTestMap_left, ← Spec.map_comp]
  congr 1
  ext a
  change (powCardPowRingHom k (AlgebraicClosure k) n).hom (i a) = j a
  rw [powCardPowRingHom_apply, Nat.card_eq_fintype_card]
  exact (hn a).symm

variable {G : GroupScheme (Spec (.of k))} (a : SchemeAction G X)

omit [Finite k] in
def skew (q : P ⟶ G.X) (v : P ⟶ P) : X ⨯ P ⟶ X ⨯ P :=
  prod.lift (a.act (prod.snd ≫ q) prod.fst) (prod.snd ≫ v)

omit [Finite k] in
lemma skew_comp (q r : P ⟶ G.X) (v w : P ⟶ P) :
    skew a q v ≫ skew a r w = skew a ((v ≫ r) * q) (v ≫ w) := by
  apply prod.hom_ext
  · simp only [skew, Category.assoc, prod.lift_fst, a.naturality, prod.lift_snd_assoc,
      MonObj.comp_mul, a.act_mul]
  · simp [skew]

omit [Finite k] in
lemma skew_one : skew a (1 : P ⟶ G.X) (𝟙 P) = 𝟙 _ := by
  apply prod.hom_ext <;> simp [skew, MonObj.comp_one]

variable [IsIso (overFrobenius P)] (q : P ⟶ G.X)

/-- Translate using the current parameter and shift it by inverse Frobenius. -/
def shift : X ⨯ P ≅ X ⨯ P where
  hom := skew a q (inv (overFrobenius P))
  inv := skew a ((overFrobenius P ≫ q)⁻¹) (overFrobenius P)
  hom_inv_id := by simp [skew_comp, GrpObj.comp_inv, skew_one]
  inv_hom_id := by simp [skew_comp, skew_one]

lemma pow_skew (n : ℕ) : ∃ s : (P ⟶ G.X) × (P ⟶ P),
    ((shift a q).pow n).hom = skew a s.1 s.2 := by
  induction n with
  | zero => exact ⟨(1, 𝟙 _), (skew_one a).symm⟩
  | succ n ih =>
    obtain ⟨s,h⟩ := ih
    rw [Iso.pow_succ, Iso.trans_hom, h]
    exact ⟨((s.2 ≫ q) * s.1, s.2 ≫ inv (overFrobenius P)),
      skew_comp a s.1 q s.2 (inv (overFrobenius P))⟩

lemma shift_periodic [Finite (P ⟶ G.X)] [Finite (P ⟶ P)] :
    ∃ m > 0, (shift a q).pow m = Iso.refl _ := by
  choose s hs using pow_skew a q
  obtain ⟨i,j,hne,hij⟩ := Finite.exists_ne_map_eq_of_infinite s
  have h : ((shift a q).pow i).hom = ((shift a q).pow j).hom := by
    rw [hs, hs, hij]
  clear hij
  wlog hlt : i < j generalizing i j
  · exact this j i hne.symm h.symm (by omega)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hlt.le
  refine ⟨m, by omega, Iso.ext ?_⟩
  apply (cancel_mono ((shift a q).pow i).hom).mp
  rw [Iso.refl_hom, Category.id_comp, Iso.pow_hom_eq_pow, Iso.pow_hom_eq_pow]
  rw [Iso.pow_hom_eq_pow, Iso.pow_hom_eq_pow, pow_add] at h
  exact h.symm

lemma shift_inv_snd : (shift a q).inv ≫ prod.snd = prod.snd ≫ overFrobenius P := by
  simp [shift, skew]

lemma shift_snd : (shift a q).hom ≫ prod.snd = prod.snd ≫ inv (overFrobenius P) := by
  simp [shift, skew]

lemma shift_fst : (shift a q).hom ≫ prod.fst = a.act (prod.snd ≫ q) prod.fst := by
  simp [shift, skew]

end Langlands.Ngo.Counting.TranslationModel
