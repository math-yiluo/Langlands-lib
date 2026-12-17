import Langlands.Geometry.Perverse.DualizingVanishing
import Langlands.Geometry.Perverse.GenericLissityProof
import Langlands.Geometry.Perverse.LisseSupportBoundProof
import Langlands.Geometry.Perverse.ImmersionSupportProof
import WeilConjectures.TraceFormula.ConstructibleGeneration
import WeilConjectures.TraceFormula.DualizingSmooth
import WeilConjectures.CategoryTheory.DerivedCategory.FlatModel

/-! # Vanishing into the dualizing complex by smooth stratification -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open scoped CategoryTheory.Obj ZeroObject
open DerivedCategory.TStructure AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Derived pullback here is exact on ordinary cohomology. -/
theorem isLE_pull {Y X : Scheme.{u}} (j : Y ⟶ X) (B : Db ℓ X) (b : ℤ)
    (hB : B.obj.IsLE b) : ((pull ℓ j).obj B).obj.IsLE b := by
  refine (DerivedCategory.isLE_iff _ _).mpr fun q hq ↦ ?_
  exact ((upperStar (Profinite.padicAlgClRingObj ℓ) j).map_isZero
    ((DerivedCategory.isLE_iff _ _).mp hB q hq)).of_iso (pullOrdinaryIso ℓ j B q).symm

variable {F : Type u} [Field F] [Fact (ringChar F).Prime] [Fact (ringChar F ≠ ℓ)]
  {X Y : Over (Spec (.of F))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

set_option maxHeartbeats 1200000 in
private theorem smoothTest (X : Over (Spec (.of F)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [IrreducibleSpace X.left] (e : ℕ) [SmoothOfRelativeDimension e X.hom]
    (b n : ℤ) (hs : b + n < -(e : ℤ)) (B A : Db ℓ X.left) (hB : B.obj.IsLE b)
    (hA : le ℓ X.left n A) (hl : LisseCohomology ℓ A)
    (f : B ⊗ A ⟶ dualizingComplex' ℓ X) : f = 0 := by
  have hd := topologicalKrullDim_eq_of_smoothOfRelativeDimension X.hom e
  have : A.obj.IsLE (n - e) := (lisseSupportBound F ℓ X e hd A hl n).mp hA
  have ht : (B ⊗ A).obj.IsLE (b + (n - e)) :=
    DerivedCategory.isLE_tensor B.obj A.obj b (n - e)
  have ht' : (dualizingComplex' ℓ X).obj.IsGE (-(2 * e : ℤ)) := by
    let T := ProEtale.tateTwist X.left ℓ e
    let E := dualizingComplexSmoothIso ℓ X e ≪≫
      ((DerivedCategory.singleFunctors (Modules ℓ X.left)).shiftIso (2 * e) (-(2 * e)) 0
        (by omega)).app T
    exact t.isGE_of_iso E.symm _
  apply ObjectProperty.hom_ext
  exact t.zero_of_isLE_of_isGE f.hom (b + (n - e)) (-(2 * e : ℤ)) (by omega) ht ht'

set_option maxHeartbeats 1200000 in
private theorem shriekTest (j : Y ⟶ X) (B A : Db ℓ X.left)
    (h : ∀ f : (pull ℓ j.left).obj B ⊗ (pull ℓ j.left).obj A ⟶ dualizingComplex' ℓ Y, f = 0)
    (f : (boundedConstructibleLowerShriek ℓ j).obj ((pull ℓ j.left).obj (B ⊗ A)) ⟶
      dualizingComplex' ℓ X) : f = 0 := by
  let P := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ j
  let e := Functor.Monoidal.μIso P B A
  let E := ((boundedConstructibleUpperShriekAdjunction ℓ j).homEquiv (P.obj (B ⊗ A))
    (dualizingComplex' ℓ X)).trans (Iso.homCongr e.symm (dualizingComplexComp ℓ j))
  exact E.injective ((h (E f)).trans (h (E 0)).symm)

set_option maxHeartbeats 1200000 in
private theorem closedTest (i : Y ⟶ X) [IsClosedImmersion i.left] (b n : ℤ)
    (h : DualizingBound ℓ Y b n) (B A : Db ℓ X.left) (hB : B.obj.IsLE b)
    (hA : le ℓ X.left n A)
    (f : (boundedConstructibleLowerStar ℓ i).obj ((pull ℓ i.left).obj (B ⊗ A)) ⟶
      dualizingComplex' ℓ X) : f = 0 := by
  let e := (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ i).app
    ((pull ℓ i.left).obj (B ⊗ A))
  rw [← cancel_epi e.hom, comp_zero]
  exact shriekTest ℓ i B A (h _ _ (isLE_pull ℓ i.left B b hB) (le_pull ℓ i.left A n hA)) _

set_option maxHeartbeats 1200000 in
private theorem fromReduction (X : Over (Spec (.of F)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (b n : ℤ) (h : DualizingBound ℓ (overReduction X) b n) : DualizingBound ℓ X b n := by
  intro B A hB hA f
  let r := overReductionι X
  have := isIso_unit_boundedConstructibleUpperStarLowerStarAdjunction ℓ r
  let e := asIso ((boundedConstructibleUpperStarLowerStarAdjunction ℓ r).unit.app (B ⊗ A))
  rw [← cancel_epi e.inv, comp_zero]
  exact closedTest ℓ r b n h B A hB hA _

set_option maxHeartbeats 1600000 in
private theorem fromOpen (j : Y ⟶ X) [IsOpenImmersion j.left] [QuasiCompact j.left]
    [IrreducibleSpace Y.left] (e : ℕ) [SmoothOfRelativeDimension e Y.hom]
    (b n : ℤ) (hs : b + n < -(e : ℤ))
    (h : DualizingBound ℓ (overClosedComplementObj j) b n)
    (B A : Db ℓ X.left) (hB : B.obj.IsLE b) (hA : le ℓ X.left n A)
    (hl : LisseCohomology ℓ ((pull ℓ j.left).obj A))
    (f : B ⊗ A ⟶ dualizingComplex' ℓ X) : f = 0 := by
  let i := overClosedComplement j
  obtain ⟨δ, hT⟩ := exists_distTriang_openClosed_boundedConstructible ℓ
    (j := j) (i := i) (isCompl_range_overClosedComplement j).symm (B ⊗ A)
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hT f
    (shriekTest ℓ j B A (smoothTest ℓ Y e b n hs _ _ (isLE_pull ℓ j.left B b hB)
      (le_pull ℓ j.left A n hA) hl) _)
  have hg' : g = 0 := closedTest ℓ i b n h B A hB hA g
  rw [hg, hg', comp_zero]

variable [PerfectField F]

set_option maxHeartbeats 1600000 in
private theorem inductionTest (X : Over (Spec (.of F)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (d : ℕ) (hd : topologicalKrullDim X.left ≤ (d : ℕ∞))
    (b n : ℤ) (hs : b + n < -(d : ℤ)) (C : TopologicalSpace.Closeds X.left) :
    ∀ (Z : Over (Spec (.of F))) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
      [IsSeparated Z.hom] (g : Z ⟶ X) [IsClosedImmersion g.left],
      Set.range g.left.base ⊆ C → DualizingBound ℓ Z b n := by
  induction C using WellFoundedLT.induction with
  | _ C ih =>
  suffices H : ∀ (Z : Over (Spec (.of F))) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
      [IsSeparated Z.hom] [AlgebraicGeometry.IsReduced Z.left] (g : Z ⟶ X)
      [IsClosedImmersion g.left], Set.range g.left.base ⊆ C → DualizingBound ℓ Z b n by
    intro Z _ _ _ g _ hg
    let r := overReductionι Z
    have : IsClosedImmersion (r ≫ g).left := by rw [Over.comp_left]; infer_instance
    exact fromReduction ℓ Z b n
      (H _ (r ≫ g) fun y ⟨z, hz⟩ ↦ hg ⟨r.left.base z, by simpa using hz⟩)
  intro Z _ _ _ _ g _ hg B A hB hA f
  rcases isEmpty_or_nonempty Z.left with hZ | hZ
  · exact (isZero_boundedConstructible_of_isEmpty ℓ (Z := Z) (B ⊗ A)).eq_of_src _ _
  obtain ⟨U, e, _, hi, he, hl⟩ := genericLissity F ℓ Z.left Z.hom A
  let j := overRestrictι Z U
  let i := overClosedComplement j
  have : IrreducibleSpace (overRestrict Z U).left := hi
  have : SmoothOfRelativeDimension e (overRestrict Z U).hom := he
  have hdim : e ≤ d := by
    have hle := j.left.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans
      (g.left.isClosedEmbedding.isInducing.topologicalKrullDim_le.trans hd)
    rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension (overRestrict Z U).hom e] at hle
    exact Nat.cast_le.mp hle
  have : IsClosedImmersion (i ≫ g).left := by rw [Over.comp_left]; infer_instance
  have hlt : (⟨Set.range (i ≫ g).left.base, (i ≫ g).left.isClosedEmbedding.isClosed_range⟩ :
      TopologicalSpace.Closeds X.left) < C := by
    refine lt_of_le_of_ne (fun y ⟨z, hz⟩ ↦ hg ⟨i.left.base z, by simpa using hz⟩) fun h ↦ ?_
    obtain ⟨u⟩ := (inferInstance : Nonempty (overRestrict Z U).left)
    have hy : g.left.base (j.left.base u) ∈ (C : Set X.left) := hg ⟨_, rfl⟩
    rw [← h] at hy
    obtain ⟨z, hz⟩ := hy
    have hz' : i.left.base z = j.left.base u :=
      g.left.isClosedEmbedding.injective (by simpa using hz)
    exact Set.disjoint_left.1 (isCompl_range_overClosedComplement j).disjoint ⟨z, hz'⟩ ⟨u, rfl⟩
  exact fromOpen ℓ j e b n (by omega) (ih _ hlt _ (i ≫ g) subset_rfl) B A hB hA hl f

theorem dualizingVanishing : DualizingVanishingStatement.{u} := by
  intro F _ _ _ ℓ _ _ X _ _ _ d hd b n hs
  let j : X ⟶ X := 𝟙 X
  have : IsClosedImmersion j.left := inferInstanceAs (IsClosedImmersion (𝟙 X.left))
  exact inductionTest ℓ X d hd b n hs ⊤ X j (Set.subset_univ _)

end Langlands.Geometry.Perverse
