import Langlands.Cohomology.SiteCech.FiniteCechDifferentials
import Langlands.Cohomology.SiteCech.InjectiveCoefficients
import Langlands.Cohomology.SiteCech.FreeSections
import Langlands.Topology.CompactRealAlgebraicTriangulation
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

/-! # Finite products of sections in the Čech cochains of an open cover -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Simplicial

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Cohomology.SiteCech

variable {X : TopCat.{u}} {k : ℕ} (U : Fin k → Opens X)

/-- The actual intersection corresponding to a tuple in a finite open cover. -/
def openTupleIntersection (n : ℕ) (α : Fin (n + 1) → Fin k) : Opens X :=
  ⟨⋂ j, (U (α j) : Set X), isOpen_iInter_of_finite fun j => (U (α j)).isOpen⟩

variable (hU : ∀ x : X, ∃ i : Fin k, x ∈ U i)

set_option hygiene false in
local notation "J" => Opens.grothendieckTopology X
set_option hygiene false in
local notation "inc" i => homOfLE (le_top : U i ≤ ⊤)

/-- The cover of the top open as a finite site cover. -/
def finiteOpenCover : FiniteBasisCover J (id : Opens X → Opens X) ⊤ where
  size := k
  index := U
  arrow i := inc i
  covering := by
    intro x _
    obtain ⟨i, hi⟩ := hU x
    exact ⟨U i, inc i, Sieve.ofArrows_mk _ _ i, hi⟩

private def openTupleCone (n : ℕ) (α : Fin (n + 1) → Fin k) :
    WidePullbackCone (fun j => inc (α j)) :=
  WidePullbackCone.mk (homOfLE (le_top : openTupleIntersection U n α ≤ ⊤))
    (fun j => homOfLE (fun _ hx => Set.mem_iInter.mp hx j)) (fun _ => Subsingleton.elim _ _)

private def openTupleConeIsLimit (n : ℕ) (α : Fin (n + 1) → Fin k) :
    IsLimit (openTupleCone U n α) :=
  WidePullbackCone.IsLimit.mk _
    (fun T => homOfLE fun _ hy => Set.mem_iInter.mpr (fun j => (T.π j).le hy))
    (fun _ => Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _)
    (fun _ _ _ _ => Subsingleton.elim _ _)

/-- The Čech nerve of the actual cover is represented in each degree by the
finite coproduct indexed by tuples of its open intersections. -/
def finiteOpenCoverCechPresentation :
    FiniteBasisCover.CechPresentation.{u, u, u, u} J (id : Opens X → Opens X)
      (finiteOpenCover U hU) :=
  (finiteOpenCover U hU).cechPresentationOfCones J id (openTupleIntersection U)
    (openTupleCone U) (openTupleConeIsLimit U) (fun _ _ => Iso.refl _)

variable (R : Type u) [CommRing R]

set_option hygiene false in
local notation "cover" => finiteOpenCover U hU
set_option hygiene false in
local notation "pres" => finiteOpenCoverCechPresentation U hU
set_option hygiene false in
local notation "arrow" => (cover).presheafArrow J (id : Opens X → Opens X)

/-- The cochain complex of the actual finite open cover, functorial in the coefficient sheaf. -/
def finiteOpenCoverCochains : X.Sheaf (ModuleCat.{u} R) ⥤ CochainComplex (ModuleCat.{u} R) ℕ :=
  cochainComplexFunctor J R arrow

/-- The term in each degree is the product of the sections on the corresponding intersections. -/
def finiteOpenCoverCochainTermEquiv (F : X.Sheaf (ModuleCat.{u} R)) (n : ℕ) :
    ((finiteOpenCoverCochains U hU R).obj F).X n ≃ₗ[R]
      (∀ j : Fin ((pres).size n), F.obj.obj (op ((pres).index n j))) := by
  let e := (pres).freeTermIso J id R n
  let c (j : Fin ((pres).size n)) :=
    (freeSheafFunctor J R).obj (shrinkYoneda.{u}.obj ((pres).index n j))
  let ψ (j : Fin ((pres).size n)) := freeRepresentableHomLinearEquiv J R ((pres).index n j) F
  change ((freeCechChainComplex J R arrow).X n ⟶ F) ≃ₗ[R] _
  refine
    { toFun := fun f j => ψ j (Sigma.ι c j ≫ e.inv ≫ f)
      invFun := fun y => e.hom ≫ Sigma.desc (fun j => (ψ j).symm (y j))
      left_inv := ?left
      right_inv := ?right
      map_add' := ?add
      map_smul' := ?smul }
  case left =>
    intro f
    apply (cancel_epi e.inv).1
    rw [e.inv_hom_id_assoc]
    apply Sigma.hom_ext
    intro j
    simp only [Sigma.ι_comp_desc, LinearEquiv.symm_apply_apply]
    rfl
  case right =>
    intro y
    funext j
    change ψ j (Sigma.ι c j ≫ e.inv ≫ e.hom ≫ Sigma.desc (fun j => (ψ j).symm (y j))) = y j
    rw [e.inv_hom_id_assoc]
    erw [Sigma.ι_comp_desc]
    exact LinearEquiv.apply_symm_apply _ _
  case add =>
    intro f g
    funext j
    simp only [Preadditive.comp_add, map_add, Pi.add_apply]
  case smul =>
    intro r f
    funext j
    simp only [Linear.comp_smul, map_smul, Pi.smul_apply]
    rfl

/-- The term equivalence commutes with the maps of coefficient sheaves. -/
theorem finiteOpenCoverCochainTermEquiv_map {F G : X.Sheaf (ModuleCat.{u} R)}
    (f : F ⟶ G) (n : ℕ) (x : ((finiteOpenCoverCochains U hU R).obj F).X n)
    (j : Fin ((pres).size n)) :
    finiteOpenCoverCochainTermEquiv U hU R G n (((finiteOpenCoverCochains U hU R).map f).f n x) j =
      f.hom.app (op ((pres).index n j)) (finiteOpenCoverCochainTermEquiv U hU R F n x j) := by
  simp only [finiteOpenCoverCochainTermEquiv, LinearEquiv.coe_mk,
    freeRepresentableHomLinearEquiv]
  change freeRepresentableHomEquiv J R _ G (_ ≫ _ ≫ (x ≫ f)) = _
  rw [← Category.assoc, ← Category.assoc]
  exact freeRepresentableHomEquiv_naturality_right J R _ _ f

/-- The inclusion of the intersection of a tuple into the intersection of the
face that omits its specified entry. -/
def openTupleFace (n : ℕ) (j : Fin (n + 2)) (i : Fin ((pres).size (n + 1))) :
    (pres).index (n + 1) i ⟶ (pres).index n (cechTupleIndexMap (SimplexCategory.δ j) i) :=
  FiniteBasisCover.tupleMapArrow.{u, u, u, u} J id (cover) (openTupleIntersection U)
    (openTupleCone U) (openTupleConeIsLimit U) (fun _ _ => Iso.refl _) (SimplexCategory.δ j) i

/-- In the finite product coordinates the Čech differential is the alternating sum
of the section restrictions along the tuple face inclusions. -/
theorem finiteOpenCoverCochainTermEquiv_d (F : X.Sheaf (ModuleCat.{u} R)) (n : ℕ)
    (x : ((finiteOpenCoverCochains U hU R).obj F).X n) (i : Fin ((pres).size (n + 1))) :
    finiteOpenCoverCochainTermEquiv U hU R F (n + 1)
      (((finiteOpenCoverCochains U hU R).obj F).d n (n + 1) x) i =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
        F.obj.map (openTupleFace U hU n j i).op
          (finiteOpenCoverCochainTermEquiv U hU R F n x (cechTupleIndexMap (SimplexCategory.δ j) i)) := by
  let P := freeCechChainComplex J R arrow
  let A := (finiteOpenCoverCochains U hU R).obj F
  have hd : (A.d n (n + 1) x : P.X (n + 1) ⟶ F) = P.d (n + 1) n ≫ x := by
    have h := (cochainComplexIsoLinearYoneda R J arrow F).hom.comm n (n + 1)
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h).symm x
  let Aₙ (n : ℕ) (i : Fin ((pres).size n)) :=
    (freeSheafFunctor J R).obj (shrinkYoneda.{u}.obj ((pres).index n i))
  let e (n : ℕ) := (pres).freeTermIso J id R n
  let H := freeRepresentableHomLinearEquiv J R ((pres).index (n + 1) i) F
  have hdiff : (e (n + 1)).inv ≫ P.d (n + 1) n =
      (cover).tupleFreeBoundary J id (openTupleIntersection U) (openTupleCone U)
        (openTupleConeIsLimit U) (fun _ _ => Iso.refl _) R n ≫ (e n).inv :=
    (cover).cechPresentationOfCones_free_inv_d J id (openTupleIntersection U) (openTupleCone U)
      (openTupleConeIsLimit U) (fun _ _ => Iso.refl _) R n
  change H (Sigma.ι (Aₙ (n + 1)) i ≫ (e (n + 1)).inv ≫ (A.d n (n + 1) x)) = _
  rw [hd, ← Category.assoc (e (n + 1)).inv, hdiff]
  dsimp only [FiniteBasisCover.tupleFreeBoundary, FiniteBasisCover.tupleFreeMap]
  simp only [Category.assoc, Preadditive.comp_sum, Preadditive.sum_comp,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp, map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [Sigma.ι_comp_map'_assoc]
  have key := freeRepresentableHomEquiv_naturality_left J R (openTupleFace U hU n j i) F
    (Sigma.ι (Aₙ n) (cechTupleIndexMap (SimplexCategory.δ j) i) ≫ (e n).inv ≫ x)
  refine Eq.trans ?_ (key.trans ?_)
  · rfl
  · rfl

/-- Finitely generated intersection sections give a finitely generated cochain term. -/
theorem moduleFinite_finiteOpenCoverCochainTerm (F : X.Sheaf (ModuleCat.{u} R)) (n : ℕ)
    (h : ∀ α : Fin (n + 1) → Fin k, Module.Finite R (F.obj.obj (op (openTupleIntersection U n α)))) :
    Module.Finite R (((finiteOpenCoverCochains U hU R).obj F).X n) := by
  have (j : Fin ((pres).size n)) : Module.Finite R (F.obj.obj (op ((pres).index n j))) :=
    h ((Fintype.equivFin _).symm j)
  exact Module.Finite.equiv (finiteOpenCoverCochainTermEquiv U hU R F n).symm

/-- Every inhabited tuple intersection in the vertex-star cover of a finite
triangulation is contractible. -/
theorem contractibleSpace_openTupleIntersection_vertexStars
    (T : Langlands.Topology.FiniteTriangulation X) (n : ℕ)
    (α : Fin (n + 1) → Fin T.vertices)
    (h : Nonempty (openTupleIntersection T.vertexOpenStar n α)) :
    ContractibleSpace (openTupleIntersection T.vertexOpenStar n α) := by
  let s := Finset.univ.image α
  have he : openTupleIntersection T.vertexOpenStar n α = T.openStarIntersection s := by
    ext x
    change (x ∈ ⋂ j, (T.vertexOpenStar (α j) : Set X)) ↔ ∀ v ∈ s, x ∈ T.vertexOpenStar v
    constructor
    · intro hx v hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      exact Set.mem_iInter.mp hx j
    · intro hx
      exact Set.mem_iInter.mpr fun j => hx _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  rw [he] at h ⊢
  exact T.contractibleSpace_openStarIntersection
    ⟨α 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩ h

end Langlands.Cohomology.SiteCech
