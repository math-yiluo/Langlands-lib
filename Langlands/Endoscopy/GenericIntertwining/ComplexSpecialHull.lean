import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalTemperedParameter
import Langlands.LinearAlgebra.ComplexOrthogonalMatrices

/-! # A determinant-one hull for complex special orthogonal groups -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open ClassicalForm Langlands.RealReductive Langlands.QuadraticForm
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open scoped _root_.Matrix

section Determinant

variable {n : ℕ}
local notation "A" => Matrix (Fin n) (Fin n) ℂ

private theorem det_re_poly : (fun X : A => X.det.re) ∈ polynomialFunctions A := by
  let S : Subring (A → ℂ) :=
    { carrier := {f | (fun X => (f X).re) ∈ polynomialFunctions A ∧
        (fun X => (f X).im) ∈ polynomialFunctions A}
      zero_mem' := ⟨const_mem_polynomialFunctions _, const_mem_polynomialFunctions _⟩
      one_mem' := ⟨const_mem_polynomialFunctions _, const_mem_polynomialFunctions _⟩
      add_mem' := fun hf hg => ⟨Subalgebra.add_mem _ hf.1 hg.1, Subalgebra.add_mem _ hf.2 hg.2⟩
      neg_mem' := fun hf => ⟨Subalgebra.neg_mem _ hf.1, Subalgebra.neg_mem _ hf.2⟩
      mul_mem' := fun hf hg =>
        ⟨Subalgebra.sub_mem _ (Subalgebra.mul_mem _ hf.1 hg.1) (Subalgebra.mul_mem _ hf.2 hg.2),
         Subalgebra.add_mem _ (Subalgebra.mul_mem _ hf.1 hg.2) (Subalgebra.mul_mem _ hf.2 hg.1)⟩ }
  have he (i j : Fin n) : (fun X : A => X i j) ∈ S := by
    let e : A →ₗ[ℝ] ℂ := { toFun X := X i j, map_add' := by intros; rfl,
                             map_smul' := by intros; rfl }
    exact ⟨dual_mem_polynomialFunctions (Complex.reLm.comp e),
      dual_mem_polynomialFunctions (Complex.imLm.comp e)⟩
  suffices h : (fun X : A => X.det) ∈ S from h.1
  have eq : (fun X : A => X.det) = ∑ σ : Equiv.Perm (Fin n),
      (fun _ : A => ((Equiv.Perm.sign σ : ℤ) : ℂ)) * ∏ i, (fun X : A => X (σ i) i) := by
    funext X
    simp only [Matrix.det_apply', Finset.sum_apply, Pi.mul_apply, Finset.prod_apply]
  rw [eq]
  exact S.sum_mem fun σ _ => S.mul_mem
    ⟨const_mem_polynomialFunctions _, const_mem_polynomialFunctions _⟩
    (S.prod_mem fun i _ => he _ _)

private theorem special_preconnected (J : GeneralLinear n ℂ) (hs : J.val.IsSymm) :
    PreconnectedSpace (special J) := by
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let := moduleNormedRing_completeSpace A
  have h : IsPreconnected (properMatrices J.val) := by
    rw [← component_matrixIsometries J.val hs (GeneralLinear.determinant J).ne_zero]
    exact isPreconnected_connectedComponentIn
  let f : special J → A := fun g => g.val.val
  have hmap : f '' Set.univ = properMatrices J.val := by
    ext X
    constructor
    · rintro ⟨x, -, rfl⟩
      exact ⟨(mem_isometries J x.val).mp x.property.1,
        congrArg Units.val (MonoidHom.mem_ker.mp x.property.2)⟩
    · intro hX
      have hx : IsUnit X := (Matrix.isUnit_iff_isUnit_det X).mpr (hX.2.symm ▸ isUnit_one)
      refine ⟨⟨hx.unit, ?_⟩, Set.mem_univ _, hx.unit_spec⟩
      constructor
      · change hx.unit ∈ isometries J
        rw [mem_isometries, hx.unit_spec]
        exact hX.1
      · apply MonoidHom.mem_ker.mpr
        apply Units.ext
        change hx.unit.val.det = 1
        rw [hx.unit_spec, hX.2]
  have hf : Topology.IsInducing f :=
    Units.isOpenEmbedding_val.isEmbedding.isInducing.comp Topology.IsEmbedding.subtypeVal.isInducing
  rw [preconnectedSpace_iff_univ, ← hf.isPreconnected_image, hmap]
  exact h

end Determinant

variable (m : ℕ)

/-- The same matrix realization as `specialComplex`, with the determinant equation
included in the equations for the hull. -/
def specialFull : RealReductiveGroup (evenMat m ℂ) (evenSO m true ℂ) where
  dagger := (specialComplex m).dagger
  dagger_isPositive := (specialComplex m).dagger_isPositive
  toUnits := (specialComplex m).toUnits
  isEmbedding := (specialComplex m).isEmbedding
  equations := insert (fun X => X.det.re - 1) (specialComplex m).equations
  equations_le := Set.insert_subset (Subalgebra.sub_mem _ det_re_poly
    (const_mem_polynomialFunctions 1)) (specialComplex m).equations_le
  hull := evenSO m true ℂ
  mem_hull g := by
    rw [Set.forall_mem_insert, ← (specialComplex m).mem_hull]
    constructor
    · intro hg
      have hd : g.val.det = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hg.2)
      exact ⟨by change g.val.det.re - 1 = 0; rw [hd, Complex.one_re, sub_self], hg.1⟩
    · rintro ⟨he, hg⟩
      refine ⟨hg, MonoidHom.mem_ker.mpr (Units.ext ?_)⟩
      change g.val.det = 1
      exact (det_cases (evenGram m true ℂ) hg).resolve_right (by
        intro h
        change g.val.det.re - 1 = 0 at he
        rw [h, Complex.neg_re, Complex.one_re] at he
        norm_num at he)
  dagger_mem_hull := special_dagger _ (evenModel m true ℂ (isPositive_ofStar_complexMatrix _)) rfl
  range_le := fun _ h => by obtain ⟨x,rfl⟩ := h; exact x.property
  isOpen_range := by
    convert (isOpen_univ : IsOpen (Set.univ : Set (evenSO m true ℂ))) using 1
    exact Set.eq_univ_of_forall fun g => ⟨g, rfl⟩
  dagger_mem_range := (specialComplex m).dagger_mem_range

theorem specialFull_connected : (specialFull m).IsConnectedRealPoints := by
  have hs : (evenGram m true ℂ).val.IsSymm := by
    rw [evenGram_eq]
    ext i j
    simp only [Matrix.transpose_apply, evenForm, Matrix.of_apply]
    by_cases hij : j = i.rev
    · simp [hij]
    · simp [hij, show i ≠ j.rev from fun h => hij (by rw [h, Fin.rev_rev])]
  let : PreconnectedSpace (specialFull m).hull := special_preconnected _ hs
  refine ⟨Subgroup.range_subtype _, fun p _ hp u hu => ?_⟩
  exact hp ⟨u, hu⟩ (isPreconnected_univ.subset_connectedComponent (Set.mem_univ _) (Set.mem_univ _))

/-- The flag pair with unchanged split subspace and chamber. -/
def evenFullBorel : ParabolicPair (specialFull m) :=
  let P := (evenBorel m).pair
  ⟨P.splitPart, P.splitPart_le, P.dagger_eq, P.commute, P.mem_splitPart, P.regular,
    P.regular_mem, P.regular_spec⟩

set_option maxHeartbeats 1400000 in
theorem evenPrincipalSeries_eq_fullBorel (d : Fin (m+1) → ComplexCharacterData) :
    evenPrincipalSeries m d = (evenFullBorel m).normalizedInduction
      (HilbertRepresentation.ofCharacter (evenInducing m (dataCharacter d))
        (continuous_evenInducing m _)) (evenExponent m d) := by rfl

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
