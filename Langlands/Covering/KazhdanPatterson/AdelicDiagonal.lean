import Langlands.Covering.KazhdanPatterson.AdelicKPPullback
import Langlands.Group.GL.IntegralSubgroup

/-! # Rational linear points on the adelic base -/

namespace Langlands.KazhdanPatterson

open Filter Function
open Matrix (SpecialLinearGroup)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

section ScalarExtension

private theorem determinantEmbedding_fromBlocks {R : Type*} [CommRing R] {r : ℕ}
    (g : GeneralLinear r R) (i j : Fin r ⊕ Fin 1) :
    determinantEmbedding g (finSumFinEquiv i) (finSumFinEquiv j) =
      Matrix.fromBlocks g.val 0 0 (Matrix.scalar (Fin 1) ((GeneralLinear.determinant g)⁻¹).val) i j := by
  change (Matrix.fromBlocks g.val 0 0
    (Matrix.scalar (Fin 1) ((GeneralLinear.determinant g)⁻¹).val)).reindex
      finSumFinEquiv finSumFinEquiv (finSumFinEquiv i) (finSumFinEquiv j) = _
  simp [Matrix.reindex_apply]

variable {R S : Type*} [CommRing R] [CommRing S] {r : ℕ}

/-- The determinant embedding commutes with extension of scalars. -/
theorem determinantEmbedding_map (f : R →+* S) (g : GeneralLinear r R) :
    SpecialLinearGroup.map f (determinantEmbedding g) =
      determinantEmbedding (Matrix.GeneralLinearGroup.map f g) := by
  let e : Fin r ⊕ Fin 1 ≃ Fin (r + 1) := finSumFinEquiv
  have hdet : GeneralLinear.determinant (Matrix.GeneralLinearGroup.map f g) =
      Units.map f.toMonoidHom (GeneralLinear.determinant g) :=
    Matrix.GeneralLinearGroup.map_det f g
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  change f (determinantEmbedding g (finSumFinEquiv i) (finSumFinEquiv j)) =
    determinantEmbedding (Matrix.GeneralLinearGroup.map f g) (finSumFinEquiv i) (finSumFinEquiv j)
  rw [determinantEmbedding_fromBlocks, determinantEmbedding_fromBlocks]
  cases i with
  | inl i =>
    cases j with
    | inl j => rfl
    | inr j => exact f.map_zero
  | inr i =>
    cases j with
    | inl j => exact f.map_zero
    | inr j =>
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.scalar_apply, Matrix.diagonal_apply,
        Subsingleton.elim i j, ↓reduceIte, hdet]
      rw [← map_inv (Units.map f.toMonoidHom)]
      rfl

end ScalarExtension

section Diagonal

variable {ι F : Type*} {E : ι → Type*} [Field F] [∀ i, Field (E i)] {r : ℕ}
  (O : ∀ i, Subring (E i)) (diagonal : F →+* (Πʳ i, [E i, O i]))

/-- Placewise evaluation of the rational scalar diagonal. -/
def adeleDiagonalAt (i : ι) : F →+* E i := (RestrictedProduct.evalRingHom E i).comp diagonal

@[simp]
theorem adeleDiagonalAt_apply (a : F) (i : ι) : adeleDiagonalAt O diagonal i a = diagonal a i := rfl

include diagonal in
/-- The inverse of the covering degree is integral at almost every place because it is
itself the diagonal of a rational scalar. -/
theorem eventually_inv_degree_mem (n : ℕ) : ∀ᶠ i in cofinite, (n : E i)⁻¹ ∈ O i := by
  filter_upwards [(diagonal ((n : F)⁻¹)).eventually] with i hi
  change adeleDiagonalAt O diagonal i ((n : F)⁻¹) ∈ O i at hi
  simpa only [map_inv₀, map_natCast] using hi

private theorem eventually_integralLinear (g : GeneralLinear r F) :
    ∀ᶠ i in cofinite, Matrix.GeneralLinearGroup.map (adeleDiagonalAt O diagonal i) g ∈
      GeneralLinearGroup.integralSubgroup (Fin r) (O i) := by
  have h (a : GeneralLinear r F) : ∀ᶠ i in cofinite, ∀ j k, diagonal (a j k) i ∈ O i :=
    eventually_all.mpr fun j => eventually_all.mpr fun k => (diagonal (a j k)).eventually
  filter_upwards [h g, h g⁻¹] with i hg hi
  refine (GeneralLinearGroup.mem_integralSubgroup (Fin r) (O i) _).2 ⟨hg, ?_⟩
  rw [← map_inv]
  exact hi

variable {K : ∀ i, Subgroup (GeneralLinear r (E i))}
  (hK : ∀ᶠ i in cofinite, GeneralLinearGroup.integralSubgroup (Fin r) (O i) ≤ K i)

/-- The actual rational diagonal in the restricted product of linear groups. -/
def adelicLinearDiagonal : GeneralLinear r F →* (Πʳ i, [GeneralLinear r (E i), K i]) where
  toFun g := ⟨fun i => Matrix.GeneralLinearGroup.map (adeleDiagonalAt O diagonal i) g, by
    filter_upwards [eventually_integralLinear O diagonal g, hK] with i hg hi
    exact hi hg⟩
  map_one' := by
    apply RestrictedProduct.ext
    exact fun i => map_one (Matrix.GeneralLinearGroup.map (adeleDiagonalAt O diagonal i))
  map_mul' g h := by
    apply RestrictedProduct.ext
    exact fun i => map_mul (Matrix.GeneralLinearGroup.map (adeleDiagonalAt O diagonal i)) g h

@[simp]
theorem adelicLinearDiagonal_apply (g : GeneralLinear r F) (i : ι) :
    adelicLinearDiagonal O diagonal hK g i =
      Matrix.GeneralLinearGroup.map (adeleDiagonalAt O diagonal i) g := rfl

theorem adelicLinearDiagonal_injective (i : ι) : Injective (adelicLinearDiagonal O diagonal hK) := by
  intro g h he
  apply Matrix.GeneralLinearGroup.ext
  intro j k
  apply (adeleDiagonalAt O diagonal i).injective
  exact congrArg (fun a : Πʳ s, [GeneralLinear r (E s), K s] => a i j k) he

variable {J : ∀ i, Subgroup (SpecialLinearGroup (Fin (r + 1)) (E i))}
  (hJ : ∀ i, Set.MapsTo (determinantEmbedding : GeneralLinear r (E i) →* _) (K i) (J i))
  {A : Type*} [CommGroup A] (D : RestrictedProductCocycleData J A)
  (H : ∀ i, (E i)ˣ →* (E i)ˣ →* A) (c : ℤ)
  (hH : ∀ i (g h : K i), H i (GeneralLinear.determinant g.val) (GeneralLinear.determinant h.val) = 1)
  (s : SpecialLinearGroup (Fin (r + 1)) F →* D.cocycle.Extension)
  (hs : ∀ x i, (s x).right i = SpecialLinearGroup.map (adeleDiagonalAt O diagonal i) x)
  (hrec : ∀ a b : Fˣ, (∏ᶠ i, H i (Units.map (adeleDiagonalAt O diagonal i).toMonoidHom a)
    (Units.map (adeleDiagonalAt O diagonal i).toMonoidHom b)) = 1)

/-- Compose the special-linear rational splitting with the determinant embedding and transfer
it to the adelic linear cover by reciprocity of the rational determinants. -/
noncomputable def adelicKPRationalSplitting :
    GeneralLinear r F →* (adelicKPCocycleData hJ D H c hH).cocycle.Extension :=
  let d := adelicLinearDiagonal O diagonal hK
  adelicKPRationalLift hJ D H c hH d (s.comp determinantEmbedding)
    (fun g => by
      apply RestrictedProduct.ext
      intro i
      exact (hs (determinantEmbedding g) i).trans
        (determinantEmbedding_map (adeleDiagonalAt O diagonal i) g))
    (fun g h => by
      convert hrec (GeneralLinear.determinant g) (GeneralLinear.determinant h) using 1
      apply congrArg finprod
      funext i
      change H i (GeneralLinear.determinant (Matrix.GeneralLinearGroup.map
        (adeleDiagonalAt O diagonal i) g)) (GeneralLinear.determinant (Matrix.GeneralLinearGroup.map
        (adeleDiagonalAt O diagonal i) h)) = _
      rw [Matrix.GeneralLinearGroup.map_det, Matrix.GeneralLinearGroup.map_det]
      rfl)

@[simp]
theorem adelicKPRationalSplitting_right (g : GeneralLinear r F) :
    (adelicKPRationalSplitting O diagonal hK hJ D H c hH s hs hrec g).right =
      adelicLinearDiagonal O diagonal hK g := rfl

theorem adelicKPRationalSplitting_injective (i : ι) :
    Injective (adelicKPRationalSplitting O diagonal hK hJ D H c hH s hs hrec) := by
  intro g h he
  apply adelicLinearDiagonal_injective O diagonal hK i
  rw [← adelicKPRationalSplitting_right O diagonal hK hJ D H c hH s hs hrec g,
    ← adelicKPRationalSplitting_right O diagonal hK hJ D H c hH s hs hrec h, he]

end Diagonal

end Langlands.KazhdanPatterson
