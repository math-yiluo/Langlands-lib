import Langlands.GroupScheme.AffineFrobeniusPeriod
import Langlands.GroupScheme.Commutative.Frobenius
import Mathlib.Data.Fintype.Pigeonhole

/-! # Frobenius and scalar multiplication on affine commutative groups

We lift the absolute `q ^ m`-power Frobenius to commutative group schemes.
For an affine group of finite type, a common repetition among the power maps
on matrices over the base field yields an identity on the universal point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct Matrix

namespace Langlands

variable {k : Type u} [Field k] [Finite k]

namespace CommGroupScheme

open MonoidalCategory CartesianMonoidalCategory MonObj

/-- The absolute `q ^ m`-power Frobenius as a morphism over `k`. -/
private def frobOver (X : Over (Spec (.of k))) (m : ℕ) : X ⟶ X :=
  Over.homMk (X.hom.absoluteFrobenius m) (X.hom.absoluteFrobenius_comp m)

private lemma frobOver_nat {X Y : Over (Spec (.of k))} (f : X ⟶ Y) (m : ℕ) :
    frobOver X m ≫ f = f ≫ frobOver Y m := by
  apply Over.OverMorphism.ext
  change X.hom.absoluteFrobenius m ≫ f.left = f.left ≫ Y.hom.absoluteFrobenius m
  simpa only [Over.w] using Scheme.Hom.absoluteFrobenius_naturality f.left Y.hom m

/-- Naturality on the projections identifies Frobenius on a product with the product
of the two Frobenius maps. Thus naturality on multiplication gives multiplicativity. -/
private instance (A : Over (Spec (.of k))) [GrpObj A] (m : ℕ) :
    IsMonHom (frobOver A m) where
  one_hom := by
    have h : frobOver (𝟙_ (Over (Spec (.of k)))) m = 𝟙 _ := by
      apply Over.OverMorphism.ext
      exact Scheme.Hom.absoluteFrobenius_spec m
    rw [← frobOver_nat, h, Category.id_comp]
  mul_hom := by
    have h : frobOver (A ⊗ A) m = frobOver A m ⊗ₘ frobOver A m := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [tensorHom_fst, frobOver_nat]
      · rw [tensorHom_snd, frobOver_nat]
    rw [← frobOver_nat, h]

/-- The `m`-fold iterate of the cardinality-power Frobenius over a finite field. -/
def cardinalFrobenius (G : CommGroupScheme (Spec (.of k))) (m : ℕ) : G ⟶ G :=
  Additive.ofMul (Grp.ofHom (frobOver G.X m))

/-- The underlying scheme map is the prescribed iterate. -/
theorem cardinalFrobenius_spec (G : CommGroupScheme (Spec (.of k))) (m : ℕ) :
    GroupScheme.IsCardinalFrobenius G m (cardinalFrobenius G m) := rfl

/-- The underlying scheme map determines the group endomorphism. -/
theorem eq_cardinalFrobenius {G : CommGroupScheme (Spec (.of k))} {m : ℕ} {F : G ⟶ G}
    (h : GroupScheme.IsCardinalFrobenius G m F) : F = cardinalFrobenius G m := by
  apply Additive.toMul.injective
  apply Grp.hom_ext
  exact Over.OverMorphism.ext h

/-- Every homomorphism over `k` intertwines the cardinality-power Frobenius iterates. -/
theorem cardinalFrobenius_naturality {G H : CommGroupScheme (Spec (.of k))}
    (f : G ⟶ H) (m : ℕ) : cardinalFrobenius G m ≫ f = f ≫ cardinalFrobenius H m := by
  apply Additive.toMul.injective
  apply Grp.hom_ext
  exact frobOver_nat (groupHom f).hom.hom m

end CommGroupScheme

namespace GroupScheme.CommutativeFrobenius

variable {n : Type} [Fintype n] [DecidableEq n]

/-- One pair of indices works for all matrices of the given size, including singular ones. -/
private theorem matrix_period (k : Type u) [Field k] [Finite k]
    (n : Type) [Fintype n] [DecidableEq n] :
    ∃ e m : ℕ, 0 < m ∧ ∀ C : Matrix n n k, C ^ Nat.card k ^ e = C ^ Nat.card k ^ (m + e) := by
  classical
  let := Fintype.ofFinite k
  let f (i : ℕ) (C : Matrix n n k) := C ^ Nat.card k ^ i
  obtain ⟨a, b, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hex : ∃ i j, i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne hne with hab | hab
    · exact ⟨a, b, hab, h⟩
    · exact ⟨b, a, hab, h.symm⟩
  obtain ⟨i, j, hij, hij'⟩ := hex
  refine ⟨i, j - i, Nat.sub_pos_of_lt hij, fun C => ?_⟩
  rw [Nat.sub_add_cancel hij.le]
  exact congrFun hij' C

/-- For a matrix with commuting tensor evaluations, a common repetition of matrix
powers over the base field compares the two powers after Frobenius on the scalars. -/
private theorem matrix_period_map {B A : Type u} [CommRing B] [Algebra k B]
    [CommRing A] [Algebra k A] (M : Matrix n n B)
    (hM : Commute
      (M.map (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] B))
      (M.map (Algebra.TensorProduct.includeRight : B →ₐ[k] B ⊗[k] B)))
    (e m : ℕ) (h : ∀ C : Matrix n n k, C ^ Nat.card k ^ e = C ^ Nat.card k ^ (m + e))
    (f g : B →ₐ[k] A) (hfg : ∀ a, f a = g a ^ Nat.card k ^ m) :
    (M.map f) ^ Nat.card k ^ e = (M.map g) ^ Nat.card k ^ (m + e) := by
  classical
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  cases isEmpty_or_nonempty n with
  | inl hn => exact Subsingleton.elim _ _
  | inr hn =>
    let p := ringChar k
    have : Fact p.Prime := ⟨FiniteField.ringChar_prime (k := k)⟩
    have : ExpChar k p := by infer_instance
    have : ExpChar (Matrix n n A) p :=
      expChar_of_injective_algebraMap (algebraMap k (Matrix n n A)).injective p
    let b := Module.Free.chooseBasis k B
    let s := coefficientSupport b M
    have hs (i j : n) : (b.repr (M i j)).support ⊆ s :=
      support_subset_coefficientSupport b M i j
    -- Each coefficient matrix is defined over k, even when the test algebra is infinite.
    let C := fun t => (M.map (b.coord t)).map (algebraMap k A)
    have hC (i j) : Commute (C i) (C j) :=
      (coefficient_matrices_commute M hM (b.coord i) (b.coord j)).map
        (algebraMap k A).mapMatrix
    have expand (a : B →ₐ[k] A) (r : ℕ) : (M.map a) ^ Nat.card k ^ r =
        ∑ t ∈ s, a (b t) ^ Nat.card k ^ r • C t ^ Nat.card k ^ r := by
      rw [matrix_map_eq_sum_coefficients b M s hs a]
      have hexp : Nat.card k ^ r = p ^ (Nat.log p (Nat.card k) * r) := by
        rw [pow_mul, FiniteField.ringChar_pow_log_card]
      rw [hexp, sum_pow_expChar_pow p _ s _]
      · exact Finset.sum_congr rfl fun _ _ => smul_pow _ _ _
      · intro i _ j _
        show (a (b i) • C i) * (a (b j) • C j) = (a (b j) • C j) * (a (b i) • C i)
        rw [smul_mul_smul_comm, smul_mul_smul_comm, (hC i j).eq, mul_comm]
    rw [expand, expand]
    apply Finset.sum_congr rfl
    intro t _
    have hc : C t ^ Nat.card k ^ e = C t ^ Nat.card k ^ (m + e) := by
      have ht := congrArg (algebraMap k A).mapMatrix (h (M.map (b.coord t)))
      rw [map_pow, map_pow] at ht
      exact ht
    rw [hc, hfg, ← pow_mul, ← pow_add]

/-- Recover Frobenius on an affine test scheme as the spectrum of the power map. -/
private theorem frob_on_affine (A : Type u) [CommRing A] [Algebra k A] (m : ℕ) :
    ∃ φ : A →ₐ[k] A, (∀ a, φ a = a ^ Nat.card k ^ m) ∧
      (algSpec (.of k)).map (CommAlgCat.ofHom φ).op =
        CommGroupScheme.frobOver ((algSpec (.of k)).obj (op (CommAlgCat.of _ A))) m := by
  let C := CommRingCat.of A
  let T := (algSpec (.of k)).obj (op (CommAlgCat.of _ A))
  let g := CommGroupScheme.frobOver T m
  let φ := (algSpec.fullyFaithful.preimage g).unop.hom
  have h : (algSpec (.of k)).map (CommAlgCat.ofHom φ).op = g :=
    algSpec.fullyFaithful.map_preimage g
  refine ⟨φ, ?_, h⟩
  let s : Spec C ⟶ Spec (.of k) := T.hom
  have h' : Spec.map (CommRingCat.ofHom φ.toRingHom) = s.absoluteFrobenius m :=
    congrArg (fun f : T ⟶ T => f.left) h
  have hc : (ringChar k : C) = 0 := by
    rw [← map_natCast (Scheme.ΓSpecIso C).hom.hom, s.natCast_ringChar_eq_zero, map_zero]
  rw [Scheme.Hom.absoluteFrobenius, Scheme.iterateFrobenius_Spec _ C hc] at h'
  intro a
  have hv := congrArg (fun f : C ⟶ C => f.hom a) (Spec.map_injective h')
  rw [CommRingCat.hom_ofHom, CommRingCat.hom_ofHom, iterateFrobeniusOfPrime_apply,
    pow_mul, FiniteField.ringChar_pow_log_card] at hv
  exact hv

open TorusUnipotence

/-- A closed linear embedding detects the power identity over every test algebra. -/
private theorem affine_period (Z : CommGroupScheme (Spec (.of k)))
    [IsAffineHom Z.X.hom] [LocallyOfFiniteType Z.X.hom] :
    ∃ e m : ℕ, 0 < m ∧ ∀ (A : Type u) [CommRing A] [Algebra k A]
      (x : Lie.AffinePoints Z.toGrp A),
      (x ≫ (CommGroupScheme.cardinalFrobenius Z m).toMul.hom.hom) ^ Nat.card k ^ e =
        x ^ Nat.card k ^ (m + e) := by
  obtain ⟨N, ρ, hρ⟩ :=
    affineLinearEmbeddingStatement k Z.toGrp inferInstance inferInstance
  have : IsClosedImmersion ρ.hom.hom.left := hρ
  have : Mono ρ.hom.hom := Over.mono_of_mono_left _
  obtain ⟨e, m, hm, h⟩ := matrix_period k (Fin N)
  refine ⟨e, m, hm, ?_⟩
  intro A _ _ x
  obtain ⟨φ, hp, hφ⟩ := frob_on_affine (k := k) A m
  have he : x ≫ (CommGroupScheme.cardinalFrobenius Z m).toMul.hom.hom =
      Lie.affineMap Z.toGrp φ x := by
    rw [Lie.affineMap_apply, hφ, CommGroupScheme.frobOver_nat]
    rfl
  rw [he]
  apply (cancel_mono ρ.hom.hom).1
  apply (GeneralLinear.affinePointsEquiv (Fin N) (CommRingCat.of k)
    (CommAlgCat.of _ A)).injective
  change ρ.affineMatrix _ (Lie.affineMap Z.toGrp φ x ^ Nat.card k ^ e) =
    ρ.affineMatrix _ (x ^ Nat.card k ^ (m + e))
  rw [map_pow, map_pow]
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val]
  have hmatrix (y : Lie.AffinePoints Z.toGrp A) :
      (ρ.affineMatrix (CommAlgCat.of _ A) y : Matrix (Fin N) (Fin N) A) =
        (coeffMatrix ρ).map (Lie.pointCoordinates Z.toGrp y) := by
    simpa only [pt, Equiv.symm_apply_apply] using
      affineMatrix_pt ρ (Lie.pointCoordinates Z.toGrp y)
  rw [hmatrix, hmatrix, Lie.pointCoordinates_naturality]
  exact matrix_period_map (coeffMatrix ρ) (coeffMatrix_tensor_commute Z ρ)
    e m h _ _ (fun b => hp (Lie.pointCoordinates Z.toGrp x b))

omit [Finite k] in
/-- Evaluation sends a natural multiple of a homomorphism to a power of its value. -/
private theorem comp_nsmul {G H : CommGroupScheme (Spec (.of k))}
    {T : Over (Spec (.of k))} (x : T ⟶ G.X) (f : G ⟶ H) (r : ℕ) :
    x ≫ (r • f).toMul.hom.hom = (x ≫ f.toMul.hom.hom) ^ r :=
  congrArg Additive.toMul
    (map_nsmul (GroupScheme.evalHom G.toGrp H.toGrp T x) r f)

end GroupScheme.CommutativeFrobenius

namespace GroupScheme

open Langlands.CommGroupScheme CommutativeFrobenius

/-- Functorial Frobenius and its eventual scalar identity on affine groups. -/
theorem affineFrobeniusPeriod : AffineFrobeniusPeriodStatement.{u} := by
  intro k _ _
  refine ⟨fun G m => ⟨cardinalFrobenius G m, rfl, fun _ h => eq_cardinalFrobenius h⟩,
    ?_, ?_⟩
  · intro G H m F F' h h' f
    rw [eq_cardinalFrobenius h, eq_cardinalFrobenius h']
    exact cardinalFrobenius_naturality f m
  · intro G _ _
    obtain ⟨e, m, hm, h⟩ := affine_period G
    refine ⟨e, m, hm, fun F hF => ?_⟩
    rw [eq_cardinalFrobenius hF]
    apply Additive.toMul.injective
    apply Grp.hom_ext
    -- The coordinate isomorphism is itself an affine point, so it suffices to test there.
    apply (cancel_epi (Lie.coordinateIso G.toGrp).hom).mp
    rw [comp_nsmul, comp_nsmul]
    change _ = ((Lie.coordinateIso G.toGrp).hom ≫ 𝟙 G.X) ^ Nat.card k ^ (m + e)
    rw [Category.comp_id]
    let alg : Algebra k (Lie.coordinateAlgebra G.toGrp) :=
      inferInstanceAs (Algebra (CommRingCat.of k) (Lie.coordinateAlgebra G.toGrp))
    exact @h (Lie.coordinateAlgebra G.toGrp) _ alg (Lie.coordinateIso G.toGrp).hom

end GroupScheme

end Langlands
