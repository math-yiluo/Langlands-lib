import Langlands.Cohomology.ModuleComplex.FieldKunneth
import Langlands.Cohomology.ModuleComplex.LowDegreeCochainSplitting
import Langlands.Cohomology.ModuleComplex.TotalCochainCoordinates

/-! # Degree-two tensor cohomology from low-degree homotopy models -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Cohomology.ModuleComplex

local notation "up" => ComplexShape.up ℕ

variable {R : Type u} [CommRing R]

section Summand

variable (K : HomologicalComplex₂ (ModuleCat.{u} R) up up)

/-- If every other bidegree term is zero, the inclusion of one summand
is an isomorphism onto the total term. -/
def totalCochainSummandIso (n : ℕ) (a : TotalCochainIndex n)
    (h : ∀ b : TotalCochainIndex n, b ≠ a → IsZero ((K.X b.1.1).X b.1.2)) :
    (K.X a.1.1).X a.1.2 ≅ (K.total up).X n := by
  let i := K.ιTotal up a.1.1 a.1.2 n a.2
  let e := totalCochainCoordinates K n
  refine (LinearEquiv.ofBijective i.hom ⟨?_, ?_⟩).toModuleIso
  · intro x y hxy
    have h' := congrArg (fun w => e w a) hxy
    change totalCochainCoordinates K n (i x) a = totalCochainCoordinates K n (i y) a at h'
    dsimp only [i] at h'
    simpa only [totalCochainCoordinates_ι, Pi.single_eq_same] using h'
  · intro x
    refine ⟨e x a, e.injective ?_⟩
    rw [show e (i.hom (e x a)) = Pi.single a (e x a) from totalCochainCoordinates_ι K n a _]
    funext b
    by_cases hb : b = a
    · subst b
      exact Pi.single_eq_same _ _
    · let := ModuleCat.subsingleton_of_isZero (h b hb)
      exact Subsingleton.elim _ _

end Summand

variable (A B : CochainComplex (ModuleCat.{u} R) ℕ)

private abbrev moduleTensor (R : Type u) [CommRing R] := curriedTensor (ModuleCat.{u} R)

local notation "F" => moduleTensor R

/-- The signed total tensor complex of two nonnegative cochain complexes. -/
abbrev tensorCochain := mapBifunctor A B F up

private abbrev tensorBicomplex :=
  ((((F).mapBifunctorHomologicalComplex up up).obj A).obj B)

private lemma tensorZero (M N : ModuleCat.{u} R) (h : IsZero M ∨ IsZero N) :
    IsZero (ModuleCat.of R (M ⊗[R] N)) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  have hz (x : M ⊗[R] N) : x = 0 := by
    induction x using TensorProduct.inductionOn with
    | tmul m n =>
      rcases h with h | h
      · let := ModuleCat.subsingleton_of_isZero h
        rw [Subsingleton.elim m (0 : M), TensorProduct.zero_tmul]
      · let := ModuleCat.subsingleton_of_isZero h
        rw [Subsingleton.elim n (0 : N), TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

variable (hA₀ : IsZero (A.X 0)) (hB₀ : IsZero (B.X 0))
  (hA₁ : A.d 1 2 = 0) (hB₁ : B.d 1 2 = 0)

/-- The bidegree `(1,1)` inclusion is an isomorphism in tensor degree two
when both factor complexes have zero degree-zero term. -/
def tensorDegreeTwoInclusionIso :
    ModuleCat.of R (A.X 1 ⊗[R] B.X 1) ≅ (tensorCochain A B).X 2 :=
  totalCochainSummandIso (tensorBicomplex A B) 2 ⟨(1, 1), rfl⟩ (by
    rintro ⟨⟨p, q⟩, hpq⟩ h
    change p + q = 2 at hpq
    have hp : p = 0 ∨ q = 0 := by
      by_contra! hn
      have e : p = 1 ∧ q = 1 := by omega
      exact h (Subtype.ext (Prod.ext e.1 e.2))
    apply tensorZero
    rcases hp with rfl | rfl
    · exact Or.inl hA₀
    · exact Or.inr hB₀)

include hA₀ hB₀ in
private lemma tensor_d_one_zero : (tensorCochain A B).d 1 2 = 0 := by
  apply mapBifunctor.hom_ext
  intro p q h
  change p + q = 1 at h
  have hp : p = 0 ∨ q = 0 := by omega
  apply (tensorZero (A.X p) (B.X q) ?_).eq_of_src
  rcases hp with rfl | rfl
  · exact Or.inl hA₀
  · exact Or.inr hB₀

include hA₀ hB₀ hA₁ hB₁ in
private lemma tensor_d_two_zero : (tensorCochain A B).d 2 3 = 0 := by
  let e := tensorDegreeTwoInclusionIso A B hA₀ hB₀
  apply (cancel_epi e.hom).mp
  change ιMapBifunctor A B F up 1 1 2 rfl ≫ (tensorCochain A B).d 2 3 =
    ιMapBifunctor A B F up 1 1 2 rfl ≫ 0
  rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq' _ _ _ _ (show (up).Rel 1 2 from rfl),
    mapBifunctor.d₂_eq' _ _ _ _ _ (show (up).Rel 1 2 from rfl), hA₁, hB₁]
  simp

private def reducedCohomologyOne (L : CochainComplex (ModuleCat.{u} R) ℕ)
    (h₀ : IsZero (L.X 0)) (h₁ : L.d 1 2 = 0) : L.X 1 ≅ L.homology 1 :=
  (L.iCyclesIso 1 2 ((up).next_eq' (show (up).Rel 1 2 from rfl)) h₁).symm ≪≫
    L.isoHomologyπ 0 1 ((up).prev_eq' (show (up).Rel 0 1 from rfl)) (h₀.eq_of_src _ _)

private def reducedTermToCohomology {L : CochainComplex (ModuleCat.{u} R) ℕ}
    (r : LowDegreeCochainSplitting.Reduction L) : r.complex.X 1 ≅ L.homology 1 :=
  reducedCohomologyOne r.complex r.degreeZero r.degreeOneDifferential ≪≫
    r.equivalence.toHomologyIso 1

private lemma homologyπ_reducedTermToCohomology_inv {L : CochainComplex (ModuleCat.{u} R) ℕ}
    (r : LowDegreeCochainSplitting.Reduction L) :
    L.homologyπ 1 ≫ (reducedTermToCohomology r).inv = L.iCycles 1 ≫ r.equivalence.inv.f 1 := by
  change L.homologyπ 1 ≫ homologyMap r.equivalence.inv 1 ≫ _ ≫
    r.complex.iCycles 1 = _
  rw [homologyπ_naturality_assoc, isoHomologyπ_hom_inv_id_assoc, cyclesMap_i]

/-- Low-degree Künneth isomorphism from reductions with zero degree-zero
terms and zero differentials out of degree one. -/
def lowDegreeTensorCohomologyIso
    (a : LowDegreeCochainSplitting.Reduction A) (b : LowDegreeCochainSplitting.Reduction B) :
    (A.homology 1 ⊗ B.homology 1) ≅ (tensorCochain A B).homology 2 := by
  let eA := reducedTermToCohomology a
  let eB := reducedTermToCohomology b
  let T := tensorCochain a.complex b.complex
  let h₁ := tensor_d_one_zero a.complex b.complex a.degreeZero b.degreeZero
  let h₂ := tensor_d_two_zero a.complex b.complex a.degreeZero b.degreeZero
    a.degreeOneDifferential b.degreeOneDifferential
  exact (eA.symm ⊗ᵢ eB.symm) ≪≫
    tensorDegreeTwoInclusionIso a.complex b.complex a.degreeZero b.degreeZero ≪≫
    (T.iCyclesIso 2 3 ((up).next_eq' (show (up).Rel 2 3 from rfl)) h₂).symm ≪≫
    T.isoHomologyπ 1 2 ((up).prev_eq' (show (up).Rel 1 2 from rfl)) h₁ ≪≫
    (FieldKunneth.mapBifunctorHomotopyEquiv F up a.equivalence b.equivalence).toHomologyIso 2

/-- The tensor of two degree-one cycles gives a total tensor cycle in
bidegree `(1,1)`. -/
def tensorDegreeOneCycles : (A.cycles 1 ⊗ B.cycles 1) ⟶ (tensorCochain A B).cycles 2 :=
  (tensorCochain A B).liftCycles'
    ((A.iCycles 1 ⊗ₘ B.iCycles 1) ≫ ιMapBifunctor A B F up 1 1 2 rfl)
    3 (show (up).Rel 2 3 from rfl) (by
      have h₁ : (A.iCycles 1 ⊗ₘ B.iCycles 1) ≫ ((F).map (A.d 1 2)).app (B.X 1) = 0 := by
        change _ ≫ (A.d 1 2 ⊗ₘ 𝟙 (B.X 1)) = _
        rw [tensorHom_comp_tensorHom, A.iCycles_d]
        simp
      have h₂ : (A.iCycles 1 ⊗ₘ B.iCycles 1) ≫ ((F).obj (A.X 1)).map (B.d 1 2) = 0 := by
        change _ ≫ (𝟙 (A.X 1) ⊗ₘ B.d 1 2) = _
        rw [tensorHom_comp_tensorHom, B.iCycles_d]
        simp
      rw [Category.assoc, mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
        mapBifunctor.d₁_eq' _ _ _ _ (show (up).Rel 1 2 from rfl),
        mapBifunctor.d₂_eq' _ _ _ _ _ (show (up).Rel 1 2 from rfl)]
      simp only [Preadditive.comp_add, Linear.comp_units_smul, reassoc_of% h₁, reassoc_of% h₂,
        zero_comp, smul_zero, add_zero])

@[reassoc (attr := simp)]
lemma tensorDegreeOneCycles_i :
    tensorDegreeOneCycles A B ≫ (tensorCochain A B).iCycles 2 =
      (A.iCycles 1 ⊗ₘ B.iCycles 1) ≫ ιMapBifunctor A B F up 1 1 2 rfl := by
  unfold tensorDegreeOneCycles
  rw [HomologicalComplex.liftCycles_i]

/-- The Künneth isomorphism takes the tensor of cohomology classes to
the class of their included tensor of cycles. -/
theorem lowDegreeTensorCohomologyIso_homologyπ
    (a : LowDegreeCochainSplitting.Reduction A) (b : LowDegreeCochainSplitting.Reduction B) :
    (A.homologyπ 1 ⊗ₘ B.homologyπ 1) ≫ (lowDegreeTensorCohomologyIso A B a b).hom =
      tensorDegreeOneCycles A B ≫ (tensorCochain A B).homologyπ 2 := by
  let T := tensorCochain a.complex b.complex
  let e := (FieldKunneth.mapBifunctorHomotopyEquiv F up a.equivalence b.equivalence).toHomologyIso 2
  let φ := mapBifunctorMap a.equivalence.inv b.equivalence.inv F up
  let i := ιMapBifunctor a.complex b.complex F up 1 1 2 rfl
  let c := T.iCyclesIso 2 3 ((up).next_eq' (show (up).Rel 2 3 from rfl))
    (tensor_d_two_zero a.complex b.complex a.degreeZero b.degreeZero
      a.degreeOneDifferential b.degreeOneDifferential)
  apply (cancel_mono e.inv).mp
  change (A.homologyπ 1 ⊗ₘ B.homologyπ 1) ≫
      ((reducedTermToCohomology a).inv ⊗ₘ (reducedTermToCohomology b).inv) ≫
        i ≫ c.inv ≫ T.homologyπ 2 ≫ e.hom ≫ e.inv =
    tensorDegreeOneCycles A B ≫ (tensorCochain A B).homologyπ 2 ≫ homologyMap φ 2
  rw [e.hom_inv_id, Category.comp_id, tensorHom_comp_tensorHom_assoc,
    homologyπ_reducedTermToCohomology_inv, homologyπ_reducedTermToCohomology_inv, homologyπ_naturality]
  have h : ((A.iCycles 1 ≫ a.equivalence.inv.f 1) ⊗ₘ (B.iCycles 1 ≫ b.equivalence.inv.f 1)) ≫
      i ≫ c.inv = tensorDegreeOneCycles A B ≫ cyclesMap φ 2 := by
    apply (cancel_mono (T.iCycles 2)).mp
    simp only [Category.assoc, c, iCyclesIso_inv_hom_id]
    erw [cyclesMap_i, tensorDegreeOneCycles_i_assoc, ι_mapBifunctorMap]
    rw [← tensorHom_comp_tensorHom_assoc, Category.comp_id]
    rw [tensorHom_def_assoc (a.equivalence.inv.f 1) (b.equivalence.inv.f 1)]
    rfl
  simpa only [Category.assoc] using congrArg (· ≫ T.homologyπ 2) h

end Langlands.Cohomology.ModuleComplex
