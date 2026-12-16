import Langlands.AnthropicFLT.Definitions.Def_AlgebraicGeometry_ProjSpace
import Mathlib.RingTheory.Grassmannian
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Invariant direct summands without a constant rank hypothesis -/

noncomputable section

open Matrix CategoryTheory AlgebraicGeometry

universe u

namespace Langlands.Grassmannian.InvariantSummand

variable {I : Type} [Fintype I]

section Linear

variable {A B : Type u} [CommRing A] [CommRing B]

/-- Extend a submodule by taking the span of the coefficientwise images. -/
def extend (f : A →+* B) (U : Submodule A (I → A)) : Submodule B (I → B) :=
  Submodule.span B ((fun x => f ∘ x) '' (U : Set (I → A)))

/-- Column module of a square matrix. -/
abbrev cols (E : Matrix I I A) : Submodule A (I → A) := LinearMap.range E.mulVecLin

lemma extend_cols (f : A →+* B) (E : Matrix I I A) :
    extend f (cols E) = cols (E.map f) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨f ∘ x, funext fun i => (f.map_mulVec E x i).symm⟩
  · rw [cols, Matrix.range_mulVecLin]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨E.col i, by
      rw [cols, Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨i, rfl⟩, rfl⟩

lemma mem_cols {E : Matrix I I A} (h : E * E = E) {x : I → A} :
    x ∈ cols E ↔ E *ᵥ x = x := by
  constructor
  · rintro ⟨v, rfl⟩
    simp only [mulVecLin_apply, mulVec_mulVec, h]
  · exact fun hx => ⟨x, hx⟩

lemma cols_le_iff {E : Matrix I I A} (h : E * E = E) (D : Matrix I I A) :
    cols D ≤ cols E ↔ E * D = D := by
  constructor
  · intro hle
    apply Matrix.mulVec_injective
    funext x
    rw [← mulVec_mulVec]
    exact (mem_cols h).mp (hle ⟨x, rfl⟩)
  · rintro he _ ⟨x, rfl⟩
    exact ⟨D *ᵥ x, by simp only [mulVecLin_apply, mulVec_mulVec, he]⟩

lemma stable_cols_iff {E : Matrix I I A} (h : E * E = E) (S : Matrix I I A) :
    (∀ x ∈ cols E, S *ᵥ x ∈ cols E) ↔ E * (S * E) = S * E := by
  rw [← cols_le_iff h]
  constructor
  · rintro hs _ ⟨x, rfl⟩
    rw [mulVecLin_apply, ← mulVec_mulVec]
    exact hs _ ⟨x, rfl⟩
  · rintro hs _ ⟨x, rfl⟩
    exact hs ⟨x, (mulVec_mulVec _ _ _).symm⟩

variable [DecidableEq I]

lemma exists_projection (U : Submodule A (I → A)) (h : Module.Projective A ((I → A) ⧸ U)) :
    ∃ E : Matrix I I A, E * E = E ∧ U = cols E := by
  obtain ⟨s, hs⟩ := U.mkQ.exists_rightInverse_of_surjective U.range_mkQ
  let E := LinearMap.toMatrix' (LinearMap.id - s.comp U.mkQ)
  have hE (x) : E *ᵥ x = x - s (U.mkQ x) := LinearMap.toMatrix'_mulVec _ _
  have hm (x) : E *ᵥ x ∈ U := by
    rw [← U.ker_mkQ, LinearMap.mem_ker, hE, map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun hs (U.mkQ x)).symm
  have hf (x) (hx : x ∈ U) : E *ᵥ x = x := by
    rw [hE, (LinearMap.mem_ker.mp (U.ker_mkQ.symm ▸ hx : x ∈ LinearMap.ker U.mkQ)),
      map_zero, sub_zero]
  refine ⟨E, Matrix.mulVec_injective (funext fun x => ?_), le_antisymm ?_ ?_⟩
  · rw [← mulVec_mulVec, hf _ (hm _)]
  · exact fun x hx => ⟨x, hf x hx⟩
  · rintro _ ⟨x, rfl⟩
    exact hm x

omit [DecidableEq I] in
lemma projective_cols {E : Matrix I I A} (h : E * E = E) :
    Module.Projective A ((I → A) ⧸ cols E) := by
  let U := cols E
  let s := U.liftQ (LinearMap.id - E.mulVecLin) (by
    intro x hx
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr ((mem_cols h).mp hx).symm))
  apply Module.Projective.of_split s U.mkQ
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := U.mkQ_surjective x
  change U.mkQ (x - E *ᵥ x) = U.mkQ x
  have hz : U.mkQ (E *ᵥ x) = 0 := LinearMap.mem_ker.mp (by
    rw [U.ker_mkQ]; exact ⟨x, rfl⟩)
  rw [map_sub, hz, sub_zero]

end Linear

variable {k : Type u} [Field k] (T : Matrix I I k)

/-- Invariant submodules with projective quotient, of arbitrary locally varying rank. -/
abbrev Point (A : CommAlgCat.{u} k) :=
  {U : Submodule A (I → A) // Module.Projective A ((I → A) ⧸ U) ∧
    ∀ x ∈ U, T.map (algebraMap k A) *ᵥ x ∈ U}

variable {A B C : CommAlgCat.{u} k} [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
lemma change_matrix (f : A ⟶ B) :
    (T.map (algebraMap k A)).map f.hom.toRingHom = T.map (algebraMap k B) := by
  ext i j
  exact f.hom.commutes _

/-- Scalar extension of an invariant summand. -/
def map (f : A ⟶ B) (U : Point T A) : Point T B := by
  refine ⟨extend f.hom.toRingHom U.val, ?_⟩
  obtain ⟨E, h, he⟩ := exists_projection U.val U.property.1
  have hs := U.property.2
  rw [he] at hs
  rw [he, extend_cols]
  have h' : E.map f.hom.toRingHom * E.map f.hom.toRingHom = E.map f.hom.toRingHom := by
    rw [← Matrix.map_mul, h]
  refine ⟨projective_cols h', (stable_cols_iff h' _).mpr ?_⟩
  simpa only [Matrix.map_mul, change_matrix] using
    congrArg (fun M : Matrix I I A => M.map f.hom.toRingHom) ((stable_cols_iff h _).mp hs)

lemma map_val (f : A ⟶ B) (U : Point T A) :
    (map T f U).val = extend f.hom.toRingHom U.val := rfl

lemma map_id (U : Point T A) : map T (𝟙 A) U = U := by
  apply Subtype.ext
  obtain ⟨E, -, he⟩ := exists_projection U.val U.property.1
  rw [map_val, he, extend_cols]
  rfl

lemma map_comp (f : A ⟶ B) (g : B ⟶ C) (U : Point T A) :
    map T (f ≫ g) U = map T g (map T f U) := by
  apply Subtype.ext
  obtain ⟨E, -, he⟩ := exists_projection U.val U.property.1
  simp only [map_val, he, extend_cols]
  rfl

/-- The invariant summand functor on all commutative test algebras. -/
def functor : CommAlgCat.{u} k ⥤ Type u where
  obj A := Point T A
  map f := ↾(map T f)
  map_id _ := ConcreteCategory.hom_ext _ _ (fun U => map_id T U)
  map_comp f g := ConcreteCategory.hom_ext _ _ (fun U => map_comp T f g U)

/-- The submodule generated by the indicated coordinate vectors. -/
def coord (R : Type u) [CommRing R] (W : Set I) : Submodule R (I → R) :=
  Submodule.span R ((fun i => Pi.single i (1 : R)) '' W)

/-- Coordinate projector onto the span indexed by `W`. -/
def mask (R : Type u) [CommRing R] (W : Set I) : Matrix I I R := by
  classical
  exact Matrix.of fun i j => if j ∈ W then (Pi.single j 1 : I → R) i else 0

omit [Fintype I] in
lemma map_mask {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (W : Set I) :
    (mask R W).map f = mask S W := by
  classical
  ext i j
  simp [mask, Pi.single_apply, apply_ite f]

lemma cols_mask (R : Type u) [CommRing R] (W : Set I) : cols (mask R W) = coord R W := by
  classical
  rw [cols, Matrix.range_mulVecLin, coord]
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ W
    · exact Submodule.subset_span ⟨i, hi, by ext j; simp [mask, hi]⟩
    · rw [show (mask R W).col i = 0 by ext j; simp [mask, hi]]
      exact Submodule.zero_mem _
  · rintro _ ⟨i, hi, rfl⟩
    exact Submodule.subset_span ⟨i, by ext j; simp [mask, hi]⟩

lemma mask_sq (R : Type u) [CommRing R] (W : Set I) : mask R W * mask R W = mask R W := by
  classical
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, mulVec_single_one]
  by_cases hi : i ∈ W
  · rw [show (mask R W).col i = Pi.single i 1 by ext j; simp [mask, hi], mulVec_single_one]
    ext j; simp [mask, hi]
  · rw [show (mask R W).col i = 0 by ext j; simp [mask, hi], mulVec_zero]

lemma extend_coord (f : A ⟶ B) (W : Set I) :
    extend f.hom.toRingHom (coord A W) = coord B W := by
  rw [← cols_mask, extend_cols, map_mask, cols_mask]

/-- Lower and upper coordinate bounds on an invariant summand. -/
abbrev Bounded (W V : Set I) (A : CommAlgCat.{u} k) :=
  {U : Point T A // coord A W ≤ U.val ∧ U.val ≤ coord A V}

/-- Extension with both coordinate bounds. -/
def mapBounded (W V : Set I) (f : A ⟶ B) (U : Bounded T W V A) : Bounded T W V B := by
  have hm : Monotone (extend (I := I) f.hom.toRingHom) :=
    fun _ _ h => Submodule.span_mono (Set.image_mono h)
  refine ⟨map T f U.val, ?_⟩
  rw [map_val, ← extend_coord f W, ← extend_coord f V]
  exact ⟨hm U.property.1, hm U.property.2⟩

/-- Affine test points of a scheme over a field. -/
abbrev Test {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (A : CommAlgCat.{u} k) :=
  {g : Spec (CommRingCat.of A) ⟶ X // g ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k A))}

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A projective scheme representing the invariant summands, with the bounded
subfunctors realized by closed immersions. -/
def ProjectiveStatement : Prop :=
  ∀ {k : Type u} [Field k] {I : Type} [Fintype I] [DecidableEq I]
    (T : Matrix I I k),
  ∃ (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (pt : ∀ A : CommAlgCat.{u} k, Point T A ≃ Test p A),
    (∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (U : Point T A),
      (pt B (map T f U)).val = Spec.map (CommRingCat.ofHom f.hom.toRingHom) ≫ (pt A U).val) ∧
    (∃ (m : ℕ) (ι : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k)),
      IsClosedImmersion ι ∧ ι ≫ ProjSpace.π k m = p) ∧
    ∀ W V : Set I, ∃ (Y : Scheme.{u}) (j : Y ⟶ X), IsClosedImmersion j ∧
      ∃ e : ∀ A : CommAlgCat.{u} k, Bounded T W V A ≃ Test (j ≫ p) A,
        (∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (U : Bounded T W V A),
          (e B (mapBounded T W V f U)).val =
            Spec.map (CommRingCat.ofHom f.hom.toRingHom) ≫ (e A U).val) ∧
        ∀ (A : CommAlgCat.{u} k) (U : Bounded T W V A), (e A U).val ≫ j = (pt A U.val).val

end Langlands.Grassmannian.InvariantSummand
