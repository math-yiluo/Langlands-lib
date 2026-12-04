import Langlands.Cohomology.RightDerivedSequence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! # A comparison for complexes with acyclic term functors -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Langlands.Cohomology.ComplexDerivedComparison

universe u v u' v' w w'

variable {A : Type u} [Category.{v} A] [Abelian A] [EnoughInjectives A]
  [HasDerivedCategory.{w} A]
variable {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]
variable (C : A ⥤ CochainComplex B ℕ) [C.Additive]
variable (Γ : A ⥤ B) [Γ.Additive] [PreservesFiniteLimits Γ]

/-- The degree-term functor of the given cochain complex functor. -/
abbrev term (j : ℕ) : A ⥤ B := C ⋙ HomologicalComplex.eval B (ComplexShape.up ℕ) j

/-- A coefficient object is good for a complex if all its term functors are acyclic on it. -/
def TermAcyclic : ObjectProperty A :=
  fun X => ∀ j n, IsZero (((term C j).rightDerived (n + 1)).obj X)

/-- Cohomology of the given complex, functorial in the coefficient object. -/
abbrev complexH (n : ℕ) : A ⥤ B := C ⋙ HomologicalComplex.homologyFunctor B (ComplexShape.up ℕ) n

private abbrev injectiveSequence (X : A) : ShortComplex A :=
  ShortComplex.mk (Injective.ι X) (cokernel.π (Injective.ι X)) (cokernel.condition _)

omit [HasDerivedCategory.{w} A] in
private theorem shortExact_injectiveSequence (X : A) : (injectiveSequence X).ShortExact :=
  ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (Injective.ι X)))
    (show Mono (Injective.ι X) from inferInstance)
    (show Epi (cokernel.π (Injective.ι X)) from inferInstance)

private def injectiveSequenceMap {X Y : A} (f : X ⟶ Y) :
    injectiveSequence X ⟶ injectiveSequence Y := by
  let g := Injective.factorThru (f ≫ Injective.ι Y) (Injective.ι X)
  have w : Injective.ι X ≫ g = f ≫ Injective.ι Y := Injective.comp_factorThru _ _
  refine { τ₁ := f, τ₂ := g, τ₃ := cokernel.map _ _ f g w, comm₁₂ := w.symm, comm₂₃ := ?_ }
  exact (cokernel.π_desc _ _ _).symm

private theorem acyclic_injectiveQuotient {X : A} (hX : TermAcyclic C X) :
    TermAcyclic C (injectiveSequence X).X₃ := by
  intro j n
  exact (DerivedPlus.rightDerived_exact₃ (term C j) (shortExact_injectiveSequence X)
    (n + 1) (n + 1 + 1) rfl).isZero_of_both_isZero
    ((term C j).isZero_rightDerived_obj_injective_succ n (Injective.under X)) (hX j (n + 1))

variable [∀ j, PreservesFiniteLimits (term C j)]

private theorem shortExact_mapC {S : ShortComplex A} (hS : S.ShortExact)
    (hX : TermAcyclic C S.X₁) : (S.map C).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun j =>
    DerivedPlus.shortExact_map_of_isZero_rightDerived_one (term C j) hS (hX j 0)

private def δC {S : ShortComplex A} (hS : S.ShortExact) (hX : TermAcyclic C S.X₁) (n : ℕ) :
    (complexH C n).obj S.X₃ ⟶ (complexH C (n + 1)).obj S.X₁ :=
  (shortExact_mapC C hS hX).δ n (n + 1) rfl

private def δΓ {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ) :
    (Γ.rightDerived n).obj S.X₃ ⟶ (Γ.rightDerived (n + 1)).obj S.X₁ :=
  DerivedPlus.rightDerivedδ Γ hS n (n + 1) rfl

variable (zeroIso : complexH C 0 ≅ Γ.rightDerived 0)
variable (hI : ∀ (I : A) [Injective I] n, IsZero ((complexH C (n + 1)).obj I))

include hI in
private theorem epi_δC_injectiveSequence (X : (TermAcyclic C).FullSubcategory) (n : ℕ) :
    Epi (δC C (shortExact_injectiveSequence X.obj) X.property n) :=
  (shortExact_mapC C (shortExact_injectiveSequence X.obj) X.property).epi_δ n (n + 1) rfl
    (hI (Injective.under X.obj) n)

private def δCIso (X : (TermAcyclic C).FullSubcategory) (n : ℕ) :
    (complexH C (n + 1)).obj (injectiveSequence X.obj).X₃ ≅ (complexH C (n + 1 + 1)).obj X.obj :=
  (shortExact_mapC C (shortExact_injectiveSequence X.obj) X.property).δIso (n + 1) (n + 1 + 1) rfl
    (hI (Injective.under X.obj) n) (hI (Injective.under X.obj) (n + 1))

private def δΓIso (X : A) (n : ℕ) :
    (Γ.rightDerived (n + 1)).obj (injectiveSequence X).X₃ ≅ (Γ.rightDerived (n + 1 + 1)).obj X :=
  @asIso _ _ _ _ (δΓ Γ (shortExact_injectiveSequence X) (n + 1))
    (DerivedPlus.isIso_rightDerivedδ_of_isZero Γ (shortExact_injectiveSequence X) _ _ rfl
      (Γ.isZero_rightDerived_obj_injective_succ n (Injective.under X))
      (Γ.isZero_rightDerived_obj_injective_succ (n + 1) (Injective.under X)))

section Cokernels

variable {P Q : ShortComplex B} (hP : P.Exact) (hQ : Q.Exact)
variable (p : P.X₁ ≅ Q.X₁) (q : P.X₂ ≅ Q.X₂) (hpq : P.f ≫ q.hom = p.hom ≫ Q.f)

omit [HasDerivedCategory.{w'} B] in
include hpq in
private def isoOfCokernels (hPg : Epi P.g) (hQg : Epi Q.g) : P.X₃ ≅ Q.X₃ where
  hom := hP.desc (q.hom ≫ Q.g) (by rw [← Category.assoc, hpq, Category.assoc, Q.zero, comp_zero])
  inv := hQ.desc (q.inv ≫ P.g) (by
    rw [← cancel_epi p.hom, ← Category.assoc, ← hpq, Category.assoc, q.hom_inv_id_assoc,
      P.zero, comp_zero])
  hom_inv_id := by
    apply (cancel_epi P.g).1
    simp
  inv_hom_id := by
    apply (cancel_epi Q.g).1
    simp

omit [HasDerivedCategory.{w'} B] in
include hpq in
private theorem comp_isoOfCokernels_hom (hPg : Epi P.g) (hQg : Epi Q.g) :
    P.g ≫ (isoOfCokernels hP hQ p q hpq hPg hQg).hom = q.hom ≫ Q.g := hP.g_desc _ _

end Cokernels

private def firstIso (X : (TermAcyclic C).FullSubcategory) :
    (complexH C 1).obj X.obj ≅ (Γ.rightDerived 1).obj X.obj := by
  let S := injectiveSequence X.obj
  let hS := shortExact_injectiveSequence X.obj
  let hCS := shortExact_mapC C hS X.property
  let E := ShortComplex.mk ((complexH C 0).map S.g) (δC C hS X.property 0)
    (hCS.comp_δ 0 1 rfl)
  let D := ShortComplex.mk ((Γ.rightDerived 0).map S.g) (δΓ Γ hS 0)
    (DerivedPlus.rightDerived_map_comp_δ Γ hS 0 1 rfl)
  exact isoOfCokernels (P := E) (Q := D) (hCS.homology_exact₃ 0 1 rfl)
    (DerivedPlus.rightDerived_exact₃ Γ hS 0 1 rfl) (zeroIso.app S.X₂) (zeroIso.app S.X₃)
    (zeroIso.hom.naturality S.g) (epi_δC_injectiveSequence C hI X 0)
    (DerivedPlus.epi_rightDerivedδ_of_isZero Γ hS 0 1 rfl
      (Γ.isZero_rightDerived_obj_injective_succ 0 (Injective.under X.obj)))

/-- On coefficients acyclic for all the term functors, complex cohomology computes
right-derived cohomology. The isomorphism extends the given degree-zero one. -/
def comparison (n : ℕ) (X : (TermAcyclic C).FullSubcategory) :
    (complexH C n).obj X.obj ≅ (Γ.rightDerived n).obj X.obj :=
  match n with
  | 0 => zeroIso.app X.obj
  | 1 => firstIso C Γ zeroIso hI X
  | j + 2 => (δCIso C hI X j).symm ≪≫ comparison (j + 1)
      ⟨_, acyclic_injectiveQuotient C X.property⟩ ≪≫ δΓIso Γ X.obj j

omit [PreservesFiniteLimits Γ] in
private theorem δC_comp_comparison (X : (TermAcyclic C).FullSubcategory) (n : ℕ) :
    δC C (shortExact_injectiveSequence X.obj) X.property n ≫ (comparison C Γ zeroIso hI (n + 1) X).hom =
      (comparison C Γ zeroIso hI n ⟨_, acyclic_injectiveQuotient C X.property⟩).hom ≫
        δΓ Γ (shortExact_injectiveSequence X.obj) n := by
  cases n with
  | zero =>
    rw [comparison, comparison]
    have hS := shortExact_injectiveSequence X.obj
    have hCS := shortExact_mapC C hS X.property
    exact comp_isoOfCokernels_hom
      (P := ShortComplex.mk ((complexH C 0).map (injectiveSequence X.obj).g)
        (δC C hS X.property 0) (hCS.comp_δ 0 1 rfl))
      (Q := ShortComplex.mk ((Γ.rightDerived 0).map (injectiveSequence X.obj).g) (δΓ Γ hS 0)
        (DerivedPlus.rightDerived_map_comp_δ Γ hS 0 1 rfl))
      (hCS.homology_exact₃ 0 1 rfl) (DerivedPlus.rightDerived_exact₃ Γ hS 0 1 rfl)
      (zeroIso.app (injectiveSequence X.obj).X₂) (zeroIso.app (injectiveSequence X.obj).X₃)
      (zeroIso.hom.naturality (injectiveSequence X.obj).g) (epi_δC_injectiveSequence C hI X 0)
      (DerivedPlus.epi_rightDerivedδ_of_isZero Γ hS 0 1 rfl
        (Γ.isZero_rightDerived_obj_injective_succ 0 (Injective.under X.obj)))
  | succ n =>
    rw [comparison]
    change (δCIso C hI X n).hom ≫
      ((δCIso C hI X n).inv ≫ _) = _
    rw [Iso.hom_inv_id_assoc]
    rfl

omit [PreservesFiniteLimits Γ] in
private theorem comparison_naturality (n : ℕ) {X Y : (TermAcyclic C).FullSubcategory}
    (f : X ⟶ Y) :
    (complexH C n).map f.hom ≫ (comparison C Γ zeroIso hI n Y).hom =
      (comparison C Γ zeroIso hI n X).hom ≫ (Γ.rightDerived n).map f.hom := by
  induction n generalizing X Y with
  | zero => exact zeroIso.hom.naturality f.hom
  | succ n ih =>
    let hX := shortExact_injectiveSequence X.obj
    let hY := shortExact_injectiveSequence Y.obj
    let φ := injectiveSequenceMap f.hom
    let φ₃ : (⟨_, acyclic_injectiveQuotient C X.property⟩ : (TermAcyclic C).FullSubcategory) ⟶
        ⟨_, acyclic_injectiveQuotient C Y.property⟩ := ObjectProperty.homMk φ.τ₃
    have natC : δC C hX X.property n ≫ (complexH C (n + 1)).map f.hom =
        (complexH C n).map φ.τ₃ ≫ δC C hY Y.property n :=
      HomologicalComplex.HomologySequence.δ_naturality (C.mapShortComplex.map φ)
        (shortExact_mapC C hX X.property) (shortExact_mapC C hY Y.property) n (n + 1) rfl
    have natΓ : δΓ Γ hX n ≫ (Γ.rightDerived (n + 1)).map f.hom =
        (Γ.rightDerived n).map φ.τ₃ ≫ δΓ Γ hY n :=
      DerivedPlus.rightDerivedδ_naturality Γ hX hY φ n (n + 1) rfl
    have ihφ : (complexH C n).map φ.τ₃ ≫
        (comparison C Γ zeroIso hI n ⟨_, acyclic_injectiveQuotient C Y.property⟩).hom =
        (comparison C Γ zeroIso hI n ⟨_, acyclic_injectiveQuotient C X.property⟩).hom ≫
          (Γ.rightDerived n).map φ.τ₃ := ih φ₃
    have := epi_δC_injectiveSequence C hI X n
    apply (cancel_epi (δC C hX X.property n)).1
    calc _ = ((complexH C n).map φ.τ₃ ≫ δC C hY Y.property n) ≫
          (comparison C Γ zeroIso hI (n + 1) Y).hom := by rw [← natC, Category.assoc]
      _ = ((complexH C n).map φ.τ₃ ≫
          (comparison C Γ zeroIso hI n ⟨_, acyclic_injectiveQuotient C Y.property⟩).hom) ≫
            δΓ Γ hY n := by
          rw [Category.assoc, Category.assoc, δC_comp_comparison]
      _ = ((comparison C Γ zeroIso hI n ⟨_, acyclic_injectiveQuotient C X.property⟩).hom ≫
          (Γ.rightDerived n).map φ.τ₃) ≫ δΓ Γ hY n := by rw [ihφ]
      _ = (comparison C Γ zeroIso hI n ⟨_, acyclic_injectiveQuotient C X.property⟩).hom ≫
          δΓ Γ hX n ≫ (Γ.rightDerived (n + 1)).map f.hom := by rw [natΓ, Category.assoc]
      _ = _ := by rw [← Category.assoc, ← δC_comp_comparison, Category.assoc]

/-- The comparison is natural on the full subcategory of coefficients acyclic for all
term functors. -/
def comparisonNatIso (n : ℕ) :
    (TermAcyclic C).ι ⋙ complexH C n ≅ (TermAcyclic C).ι ⋙ Γ.rightDerived n :=
  NatIso.ofComponents (comparison C Γ zeroIso hI n)
    (fun f => comparison_naturality C Γ zeroIso hI n f)

end Langlands.Cohomology.ComplexDerivedComparison
