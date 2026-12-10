import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicSectionQuotient
import Langlands.Cohomology.SiteCech.FiniteOpenCoverTerms

/-! # Quotient topologies on holomorphic Čech cochains -/

open AlgebraicGeometry CategoryTheory Opposite Set TopologicalSpace
open Langlands.AlgebraicGeometry.PointManifold
open Langlands.Cohomology.SiteCech
open scoped BigOperators Simplicial

noncomputable section

namespace Langlands.Cohomology.ArtinComparison

variable {Y : Over (Spec (.of ℂ))}
  {F : SheafOfModules.{0} (complexHolomorphicRings Y)}

/-- Finite families of holomorphic sections with embeddings matching the sections
under restriction. -/
structure ComplexHolomorphicSectionFamily
    (F : SheafOfModules.{0} (complexHolomorphicRings Y)) where
  Index : Opens (complexPoints Y) → Type
  finiteIndex : ∀ W, Fintype (Index W)
  sections : ∀ W, Index W → F.val.obj (op W)
  embed : ∀ {V U}, V ≤ U → Index U ↪ Index V
  sections_embed : ∀ {V U} (h : V ≤ U) (i : Index U),
    sections V (embed h i) = F.val.map (homOfLE h).op (sections U i)

namespace ComplexHolomorphicSectionFamily

variable (G : ComplexHolomorphicSectionFamily F)

instance (W : Opens (complexPoints Y)) : Fintype (G.Index W) := G.finiteIndex W

/-- The quotient of scalar coefficient tuples by the relations among the chosen sections. -/
abbrev Quotient (W : Opens (complexPoints Y)) :=
  ComplexHolomorphicSectionQuotient (Y := Y) (U := W) F (G.sections W)

instance quotientAddCommGroup (W : Opens (complexPoints Y)) : AddCommGroup (G.Quotient W) :=
  inferInstanceAs (AddCommGroup
    (ComplexHolomorphicSectionQuotient (Y := Y) (U := W) F (G.sections W)))

instance quotientModule (W : Opens (complexPoints Y)) : Module ℂ (G.Quotient W) :=
  inferInstanceAs (Module ℂ
    (ComplexHolomorphicSectionQuotient (Y := Y) (U := W) F (G.sections W)))

/-- The continuous restriction induced on the coefficient quotients. -/
def restrict {V U : Opens (complexPoints Y)} (h : V ≤ U) :
    G.Quotient U →L[ℂ] G.Quotient V :=
  complexHolomorphicSectionQuotientRestriction (Y := Y) F h (G.embed h)
    (G.sections U) (G.sections V) (G.sections_embed h)

variable {k : ℕ} (U : Fin k → Opens (complexPoints Y))
  (hU : ∀ x : complexPoints Y, ∃ i, x ∈ U i)

set_option hygiene false in
local notation "P" => finiteOpenCoverCechPresentation U hU
set_option hygiene false in
local notation "C" =>
  Functor.obj (finiteOpenCoverCochains U hU ℂ)
    (Functor.obj (complexAnalyticModuleToComplexSheaf Y) F)

/-- Surjectivity of the coefficient maps on the intersections in the Čech nerve. -/
def CechSurjective : Prop :=
  ∀ n (j : Fin ((P).size n)),
    Function.Surjective (complexHolomorphicSectionLinearCombination
      (Y := Y) (U := (P).index n j) F (G.sections ((P).index n j)))

/-- The degree term is the product of the coefficient quotients on the intersections. -/
abbrev CechTerm (n : ℕ) :=
  ∀ j : Fin ((P).size n), G.Quotient ((P).index n j)

instance (n : ℕ) : AddCommGroup (G.CechTerm U hU n) :=
  @Pi.addCommGroup _ (fun j => G.Quotient ((P).index n j))
    (fun j => G.quotientAddCommGroup ((P).index n j))

instance (n : ℕ) : Module ℂ (G.CechTerm U hU n) :=
  @Pi.module _ (fun j => G.Quotient ((P).index n j)) ℂ _
    (fun j => (G.quotientAddCommGroup ((P).index n j)).toAddCommMonoid)
    (fun j => G.quotientModule ((P).index n j))

/-- The product of quotients on chart intersections is Hausdorff, first countable and complete. -/
theorem cechTerm_complete [F.IsFiniteType] (n : ℕ) {d : Fin ((P).size n) → ℕ}
    (c : ∀ i, PointChart Y (d i))
    (hc : ∀ i, (((P).index n i : Opens (complexPoints Y)) : Set (complexPoints Y)) ⊆
      (complexPointChart (c i)).source) :
    T2Space (G.CechTerm U hU n) ∧ FirstCountableTopology (G.CechTerm U hU n) ∧
      CompleteSpace (G.CechTerm U hU n) := by
  have h (i : Fin ((P).size n)) :=
    complexHolomorphicSectionQuotient_complete (Y := Y) (U := (P).index n i)
      F (c i) (hc i) (G.sections ((P).index n i))
  let (i : Fin ((P).size n)) : T2Space (G.Quotient ((P).index n i)) := (h i).1
  let (i : Fin ((P).size n)) : FirstCountableTopology (G.Quotient ((P).index n i)) := (h i).2.1
  let (i : Fin ((P).size n)) : CompleteSpace (G.Quotient ((P).index n i)) := (h i).2.2
  exact ⟨inferInstance, inferInstance, inferInstance⟩

variable (hG : G.CechSurjective U hU)

/-- Combine the coordinatewise section equivalences with the finite Čech presentation. -/
def cechTermEquiv (n : ℕ) : G.CechTerm U hU n ≃ₗ[ℂ] (C).X n := by
  letI (j : Fin ((P).size n)) : AddCommMonoid (G.Quotient ((P).index n j)) :=
    (G.quotientAddCommGroup ((P).index n j)).toAddCommMonoid
  letI (j : Fin ((P).size n)) : Module ℂ (G.Quotient ((P).index n j)) :=
    G.quotientModule ((P).index n j)
  exact (LinearEquiv.piCongrRight (φ := fun j => G.Quotient ((P).index n j))
    fun j : Fin ((P).size n) =>
      complexHolomorphicSectionQuotientEquiv (Y := Y) (U := (P).index n j)
        F (G.sections ((P).index n j)) (hG n j)).trans
    (finiteOpenCoverCochainTermEquiv U hU ℂ
      ((complexAnalyticModuleToComplexSheaf Y).obj F) n).symm

set_option hygiene false in
local notation "E" n => LinearEquiv.toModuleIso (cechTermEquiv G U hU hG n)

/-- Transport the Čech differential to the products of coefficient quotients. -/
def cechComplex : CochainComplex (ModuleCat ℂ) ℕ where
  X n := ModuleCat.of ℂ (G.CechTerm U hU n)
  d n m := (E n).hom ≫ (C).d n m ≫ (E m).inv
  shape n m h := by rw [(C).shape n m h, Limits.zero_comp, Limits.comp_zero]
  d_comp_d' n m l _ _ := by
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, (C).d_comp_d_assoc,
      Limits.zero_comp, Limits.comp_zero]

/-- The transported complex computes the same Čech cohomology. -/
def cechComplexIso : G.cechComplex U hU hG ≅ C :=
  HomologicalComplex.Hom.isoOfComponents (fun n => E n) fun n m _ => by
    change (E n).hom ≫ (C).d n m = ((E n).hom ≫ (C).d n m ≫ (E m).inv) ≫ (E m).hom
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- In the usual section coordinates, the term equivalence applies the section quotient equivalences. -/
theorem cechTermEquiv_apply (n : ℕ) (x : G.CechTerm U hU n)
    (j : Fin ((P).size n)) :
    finiteOpenCoverCochainTermEquiv U hU ℂ
        ((complexAnalyticModuleToComplexSheaf Y).obj F) n (G.cechTermEquiv U hU hG n x) j =
      complexHolomorphicSectionQuotientEquiv (Y := Y) (U := (P).index n j)
        F (G.sections ((P).index n j)) (hG n j) (x j) := by
  simp only [cechTermEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.piCongrRight_apply]

private theorem cechComplex_d_apply (n : ℕ) (x : G.CechTerm U hU n)
    (i : Fin ((P).size (n + 1))) :
    ((G.cechComplex U hU hG).d n (n + 1) x : G.CechTerm U hU (n + 1)) i =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
        G.restrict (leOfHom (openTupleFace U hU n j i))
          (x (cechTupleIndexMap (SimplexCategory.δ j) i)) := by
  let e := complexHolomorphicSectionQuotientEquiv (Y := Y) (U := (P).index (n + 1) i)
    F (G.sections ((P).index (n + 1) i)) (hG (n + 1) i)
  apply e.injective
  let x' := G.cechTermEquiv U hU hG n x
  let y := (G.cechTermEquiv U hU hG (n + 1)).symm ((C).d n (n + 1) x')
  change e (y i) = _
  calc
    _ = finiteOpenCoverCochainTermEquiv U hU ℂ ((complexAnalyticModuleToComplexSheaf Y).obj F)
        (n + 1) ((C).d n (n + 1) x') i := by
      simpa only [y, LinearEquiv.apply_symm_apply] using
        (G.cechTermEquiv_apply U hU hG (n + 1) y i).symm
    _ = _ := by
      rw [finiteOpenCoverCochainTermEquiv_d, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [x']
      erw [e.toLinearMap.toAddMonoidHom.map_zsmul, G.cechTermEquiv_apply U hU hG n x]
      congr 1
      exact (complexHolomorphicSectionQuotientEquiv_restriction (Y := Y) F
        (leOfHom (openTupleFace U hU n j i)) _ _ _ _ (hG n _) (hG (n + 1) i) _).symm

/-- The Čech differential is continuous for the quotient topologies on the terms. -/
theorem continuous_cechComplex_d (n m : ℕ) :
    @Continuous (G.CechTerm U hU n) (G.CechTerm U hU m) _ _
      (fun x => (G.cechComplex U hU hG).d n m x) := by
  by_cases h : n + 1 = m
  · subst m
    refine continuous_pi fun i => ?_
    simp only [cechComplex_d_apply]
    refine continuous_finsetSum _ fun j _ => ?_
    have hproj := continuous_apply (A := fun l : Fin ((P).size n) => G.Quotient ((P).index n l))
      (cechTupleIndexMap (SimplexCategory.δ j) i)
    exact ((G.restrict (leOfHom (openTupleFace U hU n j i))).continuous.comp hproj).const_smul
      ((-1 : ℤ) ^ (j : ℕ))
  · rw [(G.cechComplex U hU hG).shape n m h]
    exact continuous_const

end ComplexHolomorphicSectionFamily

end Langlands.Cohomology.ArtinComparison
