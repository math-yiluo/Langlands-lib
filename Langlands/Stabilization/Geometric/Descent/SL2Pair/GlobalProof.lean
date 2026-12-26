import Langlands.Stabilization.Geometric.Descent.SL2Pair.Global
import Langlands.GroupScheme.SpecialLinearPointTopology

/-! # The restricted product for the split pair: proof

`restrictedProduct` proves `RestrictedProductStatement` from
`Langlands.Stabilization.Geometric.Descent.SL2Pair.Global`: a family of local points of
`SL₂ × SL₂` comes from an adelic point exactly when it lies in the split integral
subgroups at all but finitely many finite places. The proof works in the matrix
coordinates `pointMatrices` of coefficient points. -/

noncomputable section

universe u

open CategoryTheory Opposite _root_.AlgebraicGeometry CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj ValuativeRel MatrixGroups
open Langlands.GroupScheme Langlands.GroupScheme.SpecialLinear.BinaryRoot
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.Global Langlands.Global.AdelicGroupPoints
open scoped NumberField
open IsDedekindDomain

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

section Coordinates

variable (F : Type u) [Field F]

/-- Matrix coordinates of the coefficient points of the product: a point over an
`F`-algebra `A` is a pair of determinant-one matrices over `A`. -/
def pointMatrices (A : CommAlgCat.{u} F) :
    (group F).affinePoints A ≃* SL(2, A) × SL(2, A) :=
  (productPointsEquiv (factor F) (factor F) _).trans
    ((SpecialLinear.affinePointsEquiv (Fin 2) (CommRingCat.of F) A).prodCongr
      (SpecialLinear.affinePointsEquiv (Fin 2) (CommRingCat.of F) A))

/-- The regular function giving an entry of the first matrix. -/
def firstEntry (i j : Fin 2) : Γ((group F).X.left, ⊤) :=
  (fst (factor F).X (factor F).X).left.appTop
    (SpecialLinear.entrySection (Fin 2) (CommRingCat.of F) i j)

/-- The regular function giving an entry of the second matrix. -/
def secondEntry (i j : Fin 2) : Γ((group F).X.left, ⊤) :=
  (snd (factor F).X (factor F).X).left.appTop
    (SpecialLinear.entrySection (Fin 2) (CommRingCat.of F) i j)

/-- The entries of the first matrix are the values of `firstEntry`. -/
theorem pointMatrices_fst_apply (A : CommAlgCat.{u} F) (x : (group F).affinePoints A)
    (i j : Fin 2) :
    (pointMatrices F A x).1 i j = (group F).affinePointEvaluation A x (firstEntry F i j) :=
  SpecialLinear.affinePointsEquiv_entry_evaluation (Fin 2) (CommRingCat.of F) A _ i j

/-- The entries of the second matrix are the values of `secondEntry`. -/
theorem pointMatrices_snd_apply (A : CommAlgCat.{u} F) (x : (group F).affinePoints A)
    (i j : Fin 2) :
    (pointMatrices F A x).2 i j = (group F).affinePointEvaluation A x (secondEntry F i j) :=
  SpecialLinear.affinePointsEquiv_entry_evaluation (Fin 2) (CommRingCat.of F) A _ i j

variable (L : Type u) [Field L] [Algebra F L]

/-- On a relative test scheme, the entries of the first matrix are the pullbacks of
`firstEntry`. -/
theorem testMatrices_fst_apply (T : Over (Spec (CommRingCat.of F))) (w : T ⟶ (group F).X)
    (i j : Fin 2) : (testMatrices F T w).1 i j = w.left.appTop (firstEntry F i j) := by
  change SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) T (w ≫ fst _ _) i j = _
  rw [SpecialLinear.pointsEquiv_apply_apply]
  rfl

/-- On a relative test scheme, the entries of the second matrix are the pullbacks of
`secondEntry`. -/
theorem testMatrices_snd_apply (T : Over (Spec (CommRingCat.of F))) (w : T ⟶ (group F).X)
    (i j : Fin 2) : (testMatrices F T w).2 i j = w.left.appTop (secondEntry F i j) := by
  change SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) T (w ≫ snd _ _) i j = _
  rw [SpecialLinear.pointsEquiv_apply_apply]
  rfl

/-- The matrix coordinates of the generic comparison of a coefficient point are its
own matrix coordinates. -/
theorem coordinates_coeffComparison (x : (group F).affinePoints (CommAlgCat.of F L)) :
    coordinates L (coeffComparison F L x) = pointMatrices F (CommAlgCat.of F L) x := by
  obtain ⟨z, rfl⟩ := (baseChangeCoeffEquiv F L (group F)).surjective x
  rw [coeffComparison, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, isoPointsEquiv_apply]
  have hc : testMatrices L (Over.mk (𝟙 _)) (z ≫ (changeIso F L).hom.hom.hom) =
      testMatrices F ((Over.map (Spec.algebraMap F L)).obj (Over.mk (𝟙 _)))
        (baseChangePointsEquiv (Spec.algebraMap F L) (group F) (Over.mk (𝟙 _)) z) := by
    rw [changeIso, comp_isoOfPoints_hom, changePoints, MulEquiv.trans_apply,
      MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  refine Prod.ext (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)
    (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)
  · rw [pointMatrices_fst_apply]
    have h1 := congrArg (fun p => (Scheme.ΓSpecIso (CommRingCat.of L)).hom (p.1 i j)) hc
    rw [testMatrices_fst_apply] at h1
    exact h1
  · rw [pointMatrices_snd_apply]
    have h1 := congrArg (fun p => (Scheme.ΓSpecIso (CommRingCat.of L)).hom (p.2 i j)) hc
    rw [testMatrices_snd_apply] at h1
    exact h1

variable (R : Type u) [CommRing R] [IsDomain R] [Algebra R L] [IsFractionRing R L]

/-- A coefficient point lies in the split integral subgroup exactly when the
entries of its two matrices are integral. -/
theorem mem_level_iff (x : (group F).affinePoints (CommAlgCat.of F L)) :
    x ∈ level F L R ↔ ∀ i j,
      (pointMatrices F (CommAlgCat.of F L) x).1 i j ∈ Set.range (algebraMap R L) ∧
        (pointMatrices F (CommAlgCat.of F L) x).2 i j ∈ Set.range (algebraMap R L) := by
  rw [← coeffComparison_mem F L R]
  constructor
  · intro hmem
    have hex : ∃ s : rationalPoints (group R),
        changeSection R L s = coeffComparison F L x := hmem
    obtain ⟨s, hs⟩ := hex
    have h := congrArg (coordinates L) hs
    rw [coordinates_changeSection, coordinates_coeffComparison] at h
    intro i j
    rw [← h]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · intro h
    choose a ha using fun i j => (h i j).1
    choose b hb using fun i j => (h i j).2
    have hinj := IsFractionRing.injective R L
    have ha1 : (Matrix.of a).det = 1 := by
      apply hinj
      rw [RingHom.map_det, map_one, ← (pointMatrices F (CommAlgCat.of F L) x).1.2]
      congr 1
      ext i j
      exact ha i j
    have hb1 : (Matrix.of b).det = 1 := by
      apply hinj
      rw [RingHom.map_det, map_one, ← (pointMatrices F (CommAlgCat.of F L) x).2.2]
      congr 1
      ext i j
      exact hb i j
    refine ⟨(coordinates R).symm (⟨Matrix.of a, ha1⟩, ⟨Matrix.of b, hb1⟩), ?_⟩
    apply (coordinates L).injective
    change coordinates L (changeSection R L _) = _
    rw [coordinates_changeSection, MulEquiv.apply_symm_apply, coordinates_coeffComparison]
    refine Prod.ext (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)
      (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)
    · exact ha i j
    · exact hb i j

end Coordinates

section Global

variable (F : Type u) [Field F] [NumberField F]

attribute [local instance] completionValuativeRel completionLocalField

/-- At a finite place the split integral subgroup consists of the points whose
eight matrix entries are integral. -/
theorem mem_splitLevels_iff (v : FinitePlace F)
    (x : PlaceGroupPoints F (group F) (.inr v)) :
    x ∈ splitLevels F (.inr v) ↔ ∀ i j,
      (pointMatrices F (placeCompletion F (.inr v)) x).1 i j ∈ v.adicCompletionIntegers F ∧
        (pointMatrices F (placeCompletion F (.inr v)) x).2 i j ∈
          v.adicCompletionIntegers F := by
  have key (c : FiniteCompletion F v) :
      c ∈ Set.range (algebraMap 𝒪[FiniteCompletion F v] (FiniteCompletion F v)) ↔
        c ∈ v.adicCompletionIntegers F := by
    rw [← FiniteCompletion.mem_canonicalIntegers_iff]
    exact ⟨fun ⟨r, hr⟩ => hr ▸ r.2, fun hc => ⟨⟨c, hc⟩, rfl⟩⟩
  refine (mem_level_iff F (FiniteCompletion F v) 𝒪[FiniteCompletion F v] x).trans ?_
  exact forall_congr' fun i => forall_congr' fun j => and_congr (key _) (key _)

/-- An adele is determined by its components at all places. -/
theorem adeleRing_ext {a b : NumberField.AdeleRing (𝓞 F) F}
    (h : ∀ i : Place F, adeleProjection F i a = adeleProjection F i b) : a = b :=
  Prod.ext (funext fun w => h (.inl w)) (FiniteAdeleRing.ext _ fun v => h (.inr v))

/-- Local determinant-one matrices whose entries are integral at almost every
finite place are the components of one adelic determinant-one matrix. -/
theorem exists_adelic_matrix (P : ∀ i : Place F, SL(2, placeCompletion F i))
    (hP : ∀ᶠ v : FinitePlace F in Filter.cofinite,
      ∀ a b, P (.inr v) a b ∈ v.adicCompletionIntegers F) :
    ∃ M : SL(2, NumberField.AdeleRing (𝓞 F) F),
      ∀ i a b, adeleProjection F i (M a b) = P i a b := by
  let m : Matrix (Fin 2) (Fin 2) (NumberField.AdeleRing (𝓞 F) F) := Matrix.of fun a b =>
    (fun w => P (.inl w) a b, ⟨fun v => P (.inr v) a b, hP.mono fun _ hv => hv a b⟩)
  have hm (i : Place F) (a b : Fin 2) : adeleProjection F i (m a b) = P i a b := by
    cases i <;> rfl
  have hdet : m.det = 1 := adeleRing_ext F fun i => by
    rw [map_one]
    change (adeleProjection F i : NumberField.AdeleRing (𝓞 F) F →+* placeCompletion F i)
      m.det = 1
    rw [RingHom.map_det, ← (P i).2]
    congr 1
    ext a b
    exact hm i a b
  exact ⟨⟨m, hdet⟩, hm⟩

/-- A family of local points of `SL₂ × SL₂` over a number field comes from an adelic
point exactly when it lies in the split integral subgroups at almost every finite
place. -/
theorem restrictedProduct : RestrictedProductStatement.{u} := by
  intro k _ _ x
  constructor
  · rintro ⟨y, hy⟩
    have hent (c : Γ((group k).X.left, ⊤)) : ∀ᶠ v : FinitePlace k in Filter.cofinite,
        (group k).affinePointEvaluation (placeCompletion k (.inr v)) (x (.inr v)) c ∈
          v.adicCompletionIntegers k :=
      (eventually_atPlace_evaluation_mem k (group k) y c).mono fun v hv => by rwa [← hy]
    have h := Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      (hent (firstEntry k i j)).and (hent (secondEntry k i j))
    refine h.mono fun v hv => (mem_splitLevels_iff k v _).2 fun i j => ?_
    rw [pointMatrices_fst_apply, pointMatrices_snd_apply]
    exact hv i j
  · intro h
    have hint : ∀ᶠ v : FinitePlace k in Filter.cofinite, ∀ a b,
        (pointMatrices k (placeCompletion k (.inr v)) (x (.inr v))).1 a b ∈
            v.adicCompletionIntegers k ∧
          (pointMatrices k (placeCompletion k (.inr v)) (x (.inr v))).2 a b ∈
            v.adicCompletionIntegers k :=
      h.mono fun v hv => (mem_splitLevels_iff k v _).1 hv
    obtain ⟨M, hM⟩ := exists_adelic_matrix k
      (fun i => (pointMatrices k (placeCompletion k i) (x i)).1)
      (hint.mono fun v hv a b => (hv a b).1)
    obtain ⟨N, hN⟩ := exists_adelic_matrix k
      (fun i => (pointMatrices k (placeCompletion k i) (x i)).2)
      (hint.mono fun v hv a b => (hv a b).2)
    refine ⟨(pointMatrices k (CommAlgCat.of k (NumberField.AdeleRing (𝓞 k) k))).symm (M, N),
      fun i => ?_⟩
    apply (pointMatrices k (placeCompletion k i)).injective
    refine Prod.ext (Matrix.SpecialLinearGroup.ext _ _ fun a b => ?_)
      (Matrix.SpecialLinearGroup.ext _ _ fun a b => ?_)
    · rw [pointMatrices_fst_apply, atPlace_evaluation, ← pointMatrices_fst_apply,
        MulEquiv.apply_symm_apply]
      exact hM i a b
    · rw [pointMatrices_snd_apply, atPlace_evaluation, ← pointMatrices_snd_apply,
        MulEquiv.apply_symm_apply]
      exact hN i a b

end Global

end Langlands.Stabilization.Geometric.Descent.SL2Pair
