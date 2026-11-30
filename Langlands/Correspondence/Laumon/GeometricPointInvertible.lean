import Langlands.MathlibBase
import WeilConjectures.TraceFormula.Specialization.TraitNearbyMonoidal
import WeilConjectures.TraceFormula.Specialization.TraitNearbyMonoidalTorsion
import WeilConjectures.CategoryTheory.RingObjects.Condensed.PadicAlgClGlobalSections
import WeilConjectures.WeilObject.Sheaf.EndTensorUnit

/-!
# Invertible bounded constructible complexes on a separably closed point

Let `K` be a separably closed field of characteristic `p ≠ ℓ`. A bounded constructible
`ℚ̄_ℓ`-complex on `Spec K` is a finite direct sum of shifts of the unit
(`AlgebraicGeometry.ProEtale.CondensedRing.nonempty_shiftDecomposition_of_boundedConstructible`).
This file shows that the invertible ones are the single shifts `𝟙⟦m⟧` of the unit: if
`P ⊗ P' ≅ 𝟙⟦c⟧`, then `P ≅ 𝟙⟦m⟧` and `P' ≅ 𝟙⟦m'⟧` with `m + m' = c`
(`exists_iso_shift_tensorUnit_of_tensor_iso`). When moreover `P ⊗ P' ≅ 𝟙` and the cohomology of
`P` and `P'` vanishes in negative degrees, both are the regular module placed in degree `0`
(`nonempty_iso_singleFunctor_regular_of_tensor_iso_tensorUnit`).

This linear algebra (two complexes of finite-dimensional vector spaces whose tensor product has
total dimension one each have total dimension one) supports a tensor-product proof that the Gauss
line has rank one. That is not the proof of SGA 4½, *Sommes trig.*, Proposition 4.3(i),
pp. 196–197, which obtains the vanishing outside degree one from the ramification of the sheaf
and the dimension from the Euler–Poincaré characteristic `-1`, computed with the Swan conductors.

The first part is categorical (`CategoryTheory.ShiftDecomposition.exists_iso_shift_of_tensor_iso`).
If `P = ⨁ᵢ E⟦aᵢ⟧`, `P' = ⨁ⱼ E⟦bⱼ⟧` and `P ⊗ P' ≅ L`, the summands `E⟦aᵢ⟧ ⊗ E⟦bⱼ⟧` give pairwise
orthogonal idempotents of `L`, each nonzero when no `E⟦a⟧ ⊗ E⟦b⟧` is zero. If every nonzero
endomorphism of `L` is invertible, two orthogonal nonzero idempotents cannot exist, so there is
at most one pair `(i, j)`; there is at least one because `L` is not zero.

The second part checks the hypotheses for `E = 𝟙` and `L = 𝟙⟦c⟧` in the derived category of
`Mod_{Spec K}`: the endomorphisms of the unit of `Mod_{Spec K}` form the field `ℚ̄_ℓ`
(`AlgebraicGeometry.ProEtale.CondensedRing.endTensorUnitRingEquiv`), the functor "degree `0`, then
shift by `c`" is fully faithful, and `𝟙⟦a⟧ ⊗ 𝟙⟦b⟧ ≅ 𝟙⟦a + b⟧`. The t-structure separates the
shifts of the unit (`eq_of_iso_shift_tensorUnit`), which gives `m + m' = c`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace CategoryTheory.ShiftDecomposition

variable {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasShift C ℤ]

/-- A shift decomposition indexed by a type with a single element `j` is an isomorphism with the
summand `j`. -/
def isoOfUnique {E P : C} (D : ShiftDecomposition E P) [Subsingleton D.ι] (j : D.ι) :
    P ≅ (shiftFunctor C (D.deg j)).obj E where
  hom := D.proj j
  inv := D.incl j
  hom_inv_id := by
    rw [← D.total]
    exact (Fintype.sum_subsingleton (fun j ↦ D.proj j ≫ D.incl j) j).symm
  inv_hom_id := D.incl_proj_self j

/-- Let `P` and `P'` be finite direct sums of shifts of `E`, and let `L` be a nonzero object all
of whose nonzero endomorphisms are invertible. If `P ⊗ P' ≅ L` and no tensor product
`E⟦a⟧ ⊗ E⟦b⟧` is zero, then `P` and `P'` are each a single shift of `E`. -/
theorem exists_iso_shift_of_tensor_iso {E L P P' : C}
    (hL₀ : ¬ IsZero L) (hL : ∀ t : L ⟶ L, t ≠ 0 → IsIso t)
    (hE : ∀ a b : ℤ, ¬ IsZero ((shiftFunctor C a).obj E ⊗ (shiftFunctor C b).obj E))
    (D : ShiftDecomposition E P) (D' : ShiftDecomposition E P') (e : P ⊗ P' ≅ L) :
    ∃ a b : ℤ, Nonempty (P ≅ (shiftFunctor C a).obj E) ∧
      Nonempty (P' ≅ (shiftFunctor C b).obj E) := by
  let p : D.ι × D'.ι → (L ⟶ L) := fun x ↦
    e.inv ≫ (D.proj x.1 ⊗ₘ D'.proj x.2) ≫ (D.incl x.1 ⊗ₘ D'.incl x.2) ≫ e.hom
  have hp (x : D.ι × D'.ι) : p x ≠ 0 := by
    intro h
    refine hE (D.deg x.1) (D'.deg x.2) ((IsZero.iff_id_eq_zero _).2 ?_)
    have h1 : (D.incl x.1 ⊗ₘ D'.incl x.2) ≫ (D.proj x.1 ⊗ₘ D'.proj x.2) = 𝟙 _ := by
      rw [tensorHom_comp_tensorHom, D.incl_proj_self, D'.incl_proj_self, id_tensorHom_id]
    calc 𝟙 _ = ((D.incl x.1 ⊗ₘ D'.incl x.2) ≫ e.hom) ≫ p x ≫
          (e.inv ≫ (D.proj x.1 ⊗ₘ D'.proj x.2)) := by
          simp only [p, Category.assoc, Iso.hom_inv_id_assoc]
          rw [reassoc_of% h1, h1]
      _ = 0 := by rw [h, zero_comp, comp_zero]
  have hpp (x y : D.ι × D'.ι) (hxy : x ≠ y) : p x ≫ p y = 0 := by
    have h0 : (D.incl x.1 ⊗ₘ D'.incl x.2) ≫ (D.proj y.1 ⊗ₘ D'.proj y.2) = 0 := by
      rw [tensorHom_comp_tensorHom]
      by_cases h1 : x.1 = y.1
      · have h2 : x.2 ≠ y.2 := fun h2 ↦ hxy (Prod.ext h1 h2)
        rw [D'.incl_proj_of_ne _ _ h2, MonoidalPreadditive.tensor_zero]
      · rw [D.incl_proj_of_ne _ _ h1, MonoidalPreadditive.zero_tensor]
    simp only [p, Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% h0]
    simp
  have hsub : Subsingleton (D.ι × D'.ι) := by
    refine ⟨fun x y ↦ ?_⟩
    by_contra hxy
    have := hL (p x) (hp x)
    exact hp y (by rw [← cancel_epi (p x), hpp x y hxy, comp_zero])
  have hP : ¬ IsZero (P ⊗ P') := fun h ↦ hL₀ (h.of_iso e.symm)
  have hne : Nonempty D.ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    refine hP ((IsZero.iff_id_eq_zero _).2 ?_)
    have : 𝟙 P = 0 := by rw [← D.total]; exact Finset.sum_of_isEmpty _
    rw [← id_tensorHom_id, this, MonoidalPreadditive.zero_tensor]
  have hne' : Nonempty D'.ι := by
    by_contra hne'
    rw [not_nonempty_iff] at hne'
    refine hP ((IsZero.iff_id_eq_zero _).2 ?_)
    have : 𝟙 P' = 0 := by rw [← D'.total]; exact Finset.sum_of_isEmpty _
    rw [← id_tensorHom_id, this, MonoidalPreadditive.tensor_zero]
  obtain ⟨j⟩ := hne
  obtain ⟨j'⟩ := hne'
  have : Subsingleton D.ι := ⟨fun a b ↦
    (Prod.ext_iff.1 (Subsingleton.elim ((a, j') : D.ι × D'.ι) (b, j'))).1⟩
  have : Subsingleton D'.ι := ⟨fun a b ↦
    (Prod.ext_iff.1 (Subsingleton.elim ((j, a) : D.ι × D'.ι) (j, b))).2⟩
  exact ⟨D.deg j, D'.deg j', ⟨D.isoOfUnique j⟩, ⟨D'.isoOfUnique j'⟩⟩

end CategoryTheory.ShiftDecomposition

namespace AlgebraicGeometry.ProEtale.CondensedRing

section GeometricPoint

variable (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]

local notation "PtMod" =>
  CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (CommRingCat.of K))) Ab)
    (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (CommRingCat.of K)))

/-- Every nonzero endomorphism of the unit of `Mod_{Spec K}` is invertible, for a separably closed
field `K`: the endomorphisms form the field `ℚ̄_ℓ`. -/
theorem isIso_of_ne_zero_end_tensorUnit_point (t : End (𝟙_ PtMod)) (ht : t ≠ 0) :
    IsIso t.asHom :=
  isIso_of_ne_zero_of_surjective (endTensorUnitRingEquiv ℓ K).symm.toRingHom
    (endTensorUnitRingEquiv ℓ K).symm.surjective t ht

/-- The identity of the unit of `Mod_{Spec K}` is not zero, for a separably closed field `K`. -/
theorem one_ne_zero_end_tensorUnit_point : (1 : End (𝟙_ PtMod)) ≠ 0 :=
  haveI := (endTensorUnitRingEquiv ℓ K).toEquiv.nontrivial
  one_ne_zero

/-- The shifted unit `𝟙⟦c⟧` of the derived category of `Mod_{Spec K}` is the image of the unit of
`Mod_{Spec K}` under the fully faithful functor "degree `0`, then shift by `c`". -/
def singleShiftTensorUnitIso (c : ℤ) :
    (DerivedCategory.singleFunctor PtMod 0 ⋙ shiftFunctor (DerivedCategory PtMod) c).obj
      (𝟙_ PtMod) ≅ (shiftFunctor (DerivedCategory PtMod) c).obj (𝟙_ (DerivedCategory PtMod)) :=
  (shiftFunctor (DerivedCategory PtMod) c).mapIso (DerivedCategory.singleFunctorObjUnitIso PtMod)

/-- Every nonzero endomorphism of a shift `𝟙⟦c⟧` of the unit of the derived category of
`Mod_{Spec K}` is invertible, for a separably closed field `K`. -/
theorem isIso_of_ne_zero_end_shift_tensorUnit (c : ℤ)
    (t : (shiftFunctor (DerivedCategory PtMod) c).obj (𝟙_ (DerivedCategory PtMod)) ⟶
      (shiftFunctor (DerivedCategory PtMod) c).obj (𝟙_ (DerivedCategory PtMod))) (ht : t ≠ 0) :
    IsIso t :=
  (DerivedCategory.singleFunctor PtMod 0 ⋙
    shiftFunctor (DerivedCategory PtMod) c).isIso_of_ne_zero_end
    (singleShiftTensorUnitIso ℓ K c) (isIso_of_ne_zero_end_tensorUnit_point ℓ K) (End.of t)
    (fun h ↦ ht congr($(h).asHom))

/-- No shift `𝟙⟦c⟧` of the unit of the derived category of `Mod_{Spec K}` is zero, for a
separably closed field `K`. -/
theorem not_isZero_shift_tensorUnit (c : ℤ) :
    ¬ IsZero ((shiftFunctor (DerivedCategory PtMod) c).obj (𝟙_ (DerivedCategory PtMod))) := by
  intro h
  refine (DerivedCategory.singleFunctor PtMod 0 ⋙
    shiftFunctor (DerivedCategory PtMod) c).one_ne_zero_end
    (singleShiftTensorUnitIso ℓ K c) (one_ne_zero_end_tensorUnit_point ℓ K) ?_
  apply End.ext
  exact h.eq_of_src _ _

omit [IsSepClosed K] in
/-- The shift `𝟙⟦a⟧` of the unit of the derived category of `Mod_{Spec K}` is concentrated in
cohomological degree `-a`. -/
lemma isGE_shift_tensorUnit (a : ℤ) :
    ((shiftFunctor (DerivedCategory PtMod) a).obj (𝟙_ (DerivedCategory PtMod))).IsGE (-a) := by
  have : (𝟙_ (DerivedCategory PtMod)).IsGE 0 :=
    DerivedCategory.TStructure.t.isGE_of_iso (DerivedCategory.singleFunctorObjUnitIso PtMod) 0
  exact DerivedCategory.TStructure.t.isGE_shift (𝟙_ (DerivedCategory PtMod)) 0 a (-a)

omit [IsSepClosed K] in
/-- The shift `𝟙⟦a⟧` of the unit of the derived category of `Mod_{Spec K}` is concentrated in
cohomological degree `-a`. -/
lemma isLE_shift_tensorUnit (a : ℤ) :
    ((shiftFunctor (DerivedCategory PtMod) a).obj (𝟙_ (DerivedCategory PtMod))).IsLE (-a) := by
  have : (𝟙_ (DerivedCategory PtMod)).IsLE 0 :=
    DerivedCategory.TStructure.t.isLE_of_iso (DerivedCategory.singleFunctorObjUnitIso PtMod) 0
  exact DerivedCategory.TStructure.t.isLE_shift (𝟙_ (DerivedCategory PtMod)) 0 a (-a)

variable {ℓ K}

/-- If `P ≅ 𝟙⟦m⟧` lies in cohomological degrees `≥ n`, then `n ≤ -m`. -/
lemma le_neg_of_iso_shift_tensorUnit_of_isGE {P : DerivedCategory PtMod} {m : ℤ}
    (e : P ≅ (shiftFunctor (DerivedCategory PtMod) m).obj (𝟙_ (DerivedCategory PtMod))) (n : ℤ)
    [P.IsGE n] : n ≤ -m := by
  by_contra h
  have := isLE_shift_tensorUnit ℓ K m
  have : ((shiftFunctor (DerivedCategory PtMod) m).obj (𝟙_ (DerivedCategory PtMod))).IsGE n :=
    DerivedCategory.TStructure.t.isGE_of_iso e n
  exact not_isZero_shift_tensorUnit ℓ K m (DerivedCategory.TStructure.t.isZero _ (-m) n (by lia))

/-- If `P ≅ 𝟙⟦m⟧` lies in cohomological degrees `≤ n`, then `-m ≤ n`. -/
lemma neg_le_of_iso_shift_tensorUnit_of_isLE {P : DerivedCategory PtMod} {m : ℤ}
    (e : P ≅ (shiftFunctor (DerivedCategory PtMod) m).obj (𝟙_ (DerivedCategory PtMod))) (n : ℤ)
    [P.IsLE n] : -m ≤ n := by
  by_contra h
  have := isGE_shift_tensorUnit ℓ K m
  have : ((shiftFunctor (DerivedCategory PtMod) m).obj (𝟙_ (DerivedCategory PtMod))).IsLE n :=
    DerivedCategory.TStructure.t.isLE_of_iso e n
  exact not_isZero_shift_tensorUnit ℓ K m (DerivedCategory.TStructure.t.isZero _ n (-m) (by lia))

/-- Two shifts of the unit of the derived category of `Mod_{Spec K}` are isomorphic only if the
shifts are equal. -/
theorem eq_of_iso_shift_tensorUnit {a b : ℤ}
    (e : (shiftFunctor (DerivedCategory PtMod) a).obj (𝟙_ (DerivedCategory PtMod)) ≅
      (shiftFunctor (DerivedCategory PtMod) b).obj (𝟙_ (DerivedCategory PtMod))) : a = b := by
  have := isGE_shift_tensorUnit ℓ K a
  have := isLE_shift_tensorUnit ℓ K a
  have h₁ := le_neg_of_iso_shift_tensorUnit_of_isGE e (-a)
  have h₂ := neg_le_of_iso_shift_tensorUnit_of_isLE e (-a)
  lia

/-- The tensor product of two shifts of the unit is a shift of the unit:
`𝟙⟦a⟧ ⊗ 𝟙⟦b⟧ ≅ 𝟙⟦a + b⟧`. -/
def shiftTensorUnitTensorIso (a b : ℤ) :
    (shiftFunctor (DerivedCategory PtMod) a).obj (𝟙_ (DerivedCategory PtMod)) ⊗
      (shiftFunctor (DerivedCategory PtMod) b).obj (𝟙_ (DerivedCategory PtMod)) ≅
      (shiftFunctor (DerivedCategory PtMod) (a + b)).obj (𝟙_ (DerivedCategory PtMod)) :=
  DerivedCategory.shiftTensorShiftIso PtMod (𝟙_ _) (𝟙_ _) a b ≪≫
    (shiftFunctor _ (a + b)).mapIso (λ_ _)

section

/- The instance `DerivedCategory.monoidalPreadditive` is stated for the monoidal structure found
by the general derived-category instances; the two high-priority instances removed here name the
same structure but hide it from instance search. -/
attribute [-instance]
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct

variable (ℓ K) in
omit [IsSepClosed K] in
/-- The derived tensor product on the derived category of `Mod_{Spec K}` is additive in each
variable. -/
theorem monoidalPreadditive_derivedCategory_point :
    MonoidalPreadditive (DerivedCategory PtMod) :=
  inferInstance

end

variable [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]

/-- **Invertible bounded constructible complexes on a separably closed point.** Let `K` be a
separably closed field of characteristic `p ≠ ℓ`, and let `P`, `P'` be bounded constructible
`ℚ̄_ℓ`-complexes on `Spec K` with `P ⊗ P' ≅ 𝟙⟦c⟧`. Then `P ≅ 𝟙⟦m⟧` and `P' ≅ 𝟙⟦m'⟧` with
`m + m' = c`. -/
theorem exists_iso_shift_tensorUnit_of_tensor_iso {P P' : DerivedCategory PtMod}
    (hP : boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ)
      (Spec (.of K))) P)
    (hP' : boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ)
      (Spec (.of K))) P') {c : ℤ}
    (e : P ⊗ P' ≅ (shiftFunctor (DerivedCategory PtMod) c).obj (𝟙_ (DerivedCategory PtMod))) :
    ∃ m m' : ℤ, m + m' = c ∧
      Nonempty (P ≅ (shiftFunctor (DerivedCategory PtMod) m).obj (𝟙_ (DerivedCategory PtMod))) ∧
      Nonempty (P' ≅
        (shiftFunctor (DerivedCategory PtMod) m').obj (𝟙_ (DerivedCategory PtMod))) := by
  obtain ⟨D⟩ := nonempty_shiftDecomposition_of_boundedConstructible ℓ P hP
  obtain ⟨D'⟩ := nonempty_shiftDecomposition_of_boundedConstructible ℓ P' hP'
  obtain ⟨m, m', ⟨f⟩, ⟨f'⟩⟩ := @ShiftDecomposition.exists_iso_shift_of_tensor_iso _ _ _ _
    (monoidalPreadditive_derivedCategory_point ℓ K) _ _ _ _ _
    (not_isZero_shift_tensorUnit ℓ K c) (isIso_of_ne_zero_end_shift_tensorUnit ℓ K c)
    (fun a b h ↦ not_isZero_shift_tensorUnit ℓ K (a + b)
      (h.of_iso (shiftTensorUnitTensorIso a b).symm)) D D' e
  exact ⟨m, m', eq_of_iso_shift_tensorUnit
    ((shiftTensorUnitTensorIso m m').symm ≪≫ (tensorIso f f').symm ≪≫ e), ⟨f⟩, ⟨f'⟩⟩

/-- **Invertible bounded constructible complexes in nonnegative degrees.** Let `K` be a
separably closed field of characteristic `p ≠ ℓ`, and let `P`, `P'` be bounded constructible
`ℚ̄_ℓ`-complexes on `Spec K` whose cohomology vanishes in negative degrees. If `P ⊗ P' ≅ 𝟙`,
then `P` and `P'` are both isomorphic to the regular module placed in degree `0`. -/
theorem nonempty_iso_singleFunctor_regular_of_tensor_iso_tensorUnit
    {P P' : DerivedCategory PtMod}
    (hP : boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ)
      (Spec (.of K))) P)
    (hP' : boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ)
      (Spec (.of K))) P')
    (h : ∀ i : ℤ, i < 0 → IsZero ((DerivedCategory.homologyFunctor PtMod i).obj P))
    (h' : ∀ i : ℤ, i < 0 → IsZero ((DerivedCategory.homologyFunctor PtMod i).obj P'))
    (e : P ⊗ P' ≅ 𝟙_ (DerivedCategory PtMod)) :
    Nonempty (P ≅ (DerivedCategory.singleFunctor PtMod 0).obj
        (Mod.regular (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (.of K))))) ∧
      Nonempty (P' ≅ (DerivedCategory.singleFunctor PtMod 0).obj
        (Mod.regular (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (.of K))))) := by
  obtain ⟨m, m', hm, ⟨f⟩, ⟨f'⟩⟩ := exists_iso_shift_tensorUnit_of_tensor_iso hP hP'
    (e ≪≫ ((shiftFunctorZero (DerivedCategory PtMod) ℤ).app _).symm)
  have : P.IsGE 0 := (DerivedCategory.isGE_iff P 0).2 h
  have : P'.IsGE 0 := (DerivedCategory.isGE_iff P' 0).2 h'
  have h₁ := le_neg_of_iso_shift_tensorUnit_of_isGE f 0
  have h₂ := le_neg_of_iso_shift_tensorUnit_of_isGE f' 0
  obtain rfl : m = 0 := by lia
  obtain rfl : m' = 0 := by lia
  have u : (shiftFunctor (DerivedCategory PtMod) (0 : ℤ)).obj (𝟙_ (DerivedCategory PtMod)) ≅
      (DerivedCategory.singleFunctor PtMod 0).obj
        (Mod.regular (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (.of K)))) :=
    (shiftFunctorZero (DerivedCategory PtMod) ℤ).app _ ≪≫
      (DerivedCategory.singleFunctorObjUnitIso PtMod).symm
  exact ⟨⟨f ≪≫ u⟩, ⟨f' ≪≫ u⟩⟩

end GeometricPoint

end AlgebraicGeometry.ProEtale.CondensedRing
