import Langlands.Cohomology.ContractibleConstantSheaf
import Langlands.Cohomology.OpenDerivedEvaluation
import Langlands.Cohomology.SiteCech.CohomologyComparison
import Langlands.Cohomology.SiteCech.FiniteCechSections
import Langlands.Cohomology.SiteCech.FiniteOpenCoverTerms
import Langlands.Topology.FiniteSimplicialLocalContractibility
import Mathlib.Topology.Sheaves.Abelian

/-! # The Leray comparison for a finite open cover -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Cohomology.SiteCech

variable {X : TopCat.{u}} {k : ℕ} (U : Fin k → Opens X)
  (hU : ∀ x : X, ∃ i : Fin k, x ∈ U i) (R : Type u) [CommRing R]

set_option quotPrecheck false
set_option hygiene false in
local notation "J" => Opens.grothendieckTopology X
set_option hygiene false in
local notation "M" => ModuleCat.{u} R
set_option hygiene false in
local notation "A" => X.Sheaf M
set_option hygiene false in
local notation "cover" => finiteOpenCover U hU
set_option hygiene false in
local notation "arrow" => (cover).presheafArrow J (id : Opens X → Opens X)
set_option hygiene false in
local notation "Cech" => finiteOpenCoverCochains U hU R
set_option hygiene false in
local notation "P" => finiteOpenCoverCechPresentation U hU
set_option hygiene false in
local notation "indices(" n ")" => Fin ((P).size n)

private def sectionFamily (n : ℕ) : A ⥤ Discrete (indices(n)) ⥤ M where
  obj F := Discrete.functor fun j => F.obj.obj (op ((P).index n j))
  map f := Discrete.natTrans fun j => f.hom.app (op ((P).index n j.as))

private instance (n : ℕ) : (sectionFamily U hU R n).Additive where
  map_add {_ _ f g} := by ext j; rfl

private instance {ι : Type*} [HasLimitsOfShape (Discrete ι) M] :
    (lim : (Discrete ι ⥤ M) ⥤ M).Additive where
  map_add {F G f g} := by
    apply limit.hom_ext
    intro j
    simp only [lim_map, limMap_π, Preadditive.add_comp, NatTrans.app_add, Preadditive.comp_add]

private def sectionFan (F : A) (n : ℕ) : Fan (fun i : indices(n) => F.obj.obj (op ((P).index n i))) :=
  Fan.mk (ModuleCat.of R (∀ i : indices(n), F.obj.obj (op ((P).index n i))))
    (fun i => ModuleCat.ofHom (LinearMap.proj i))

private def sectionFanIsLimit (F : A) (n : ℕ) : IsLimit (sectionFan U hU R F n) :=
  Fan.IsLimit.mk _ (fun S => ModuleCat.ofHom (LinearMap.pi fun i => (S.π.app ⟨i⟩).hom))
    (fun _ _ => rfl) (by
      intro S f h
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      funext i
      exact ConcreteCategory.congr_hom (h i) x)

private def sectionFamilyLimitIso (n : ℕ) :
    ComplexDerivedComparison.term Cech n ≅ sectionFamily U hU R n ⋙ lim :=
  NatIso.ofComponents (fun F => (finiteOpenCoverCochainTermEquiv U hU R F n).toModuleIso ≪≫
    (sectionFanIsLimit U hU R F n).conePointUniqueUpToIso (limit.isLimit _)) (by
    intro F G f
    apply limit.hom_ext
    intro j
    cases j with
    | mk j =>
      simp only [Functor.comp_map, lim_map, Iso.trans_hom, Category.assoc, limMap_π]
      erw [limit.conePointUniqueUpToIso_hom_comp, limit.conePointUniqueUpToIso_hom_comp_assoc]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact finiteOpenCoverCochainTermEquiv_map U hU R f n x j)

instance : (Cech).Additive :=
  inferInstanceAs (cochainComplexFunctor (Opens.grothendieckTopology X) R arrow).Additive

/-- If higher derived sections vanish on all intersections, every Čech term
functor has zero higher right derived functors on this coefficient sheaf. -/
theorem termAcyclic_of_openIntersections (F : A)
    (hF : ∀ n (α : Fin (n + 1) → Fin k) m,
      IsZero (((OpenDerivedEvaluation.evaluation (openTupleIntersection U n α) R).rightDerived
        (m + 1)).obj F)) : ComplexDerivedComparison.TermAcyclic Cech F := by
  intro n m
  let Φ := sectionFamily U hU R n
  have hFam : IsZero ((Φ.rightDerived (m + 1)).obj F) := by
    apply Functor.isZero
    intro j
    let ev := (CategoryTheory.evaluation (Discrete (indices(n))) M).obj j
    let T := OpenDerivedEvaluation.evaluation ((P).index n j.as) R
    let e : Φ ⋙ ev ≅ (𝟭 A) ⋙ T := Iso.refl _
    let e' := DerivedComparison.rightDerivedCompIso Φ ev (𝟭 A) T e (m + 1)
    exact (hF n ((Fintype.equivFin _).symm j.as) m).of_iso (e'.app F)
  let e := DerivedComparison.rightDerivedCompIso Φ lim (𝟭 A) (ComplexDerivedComparison.term Cech n)
    ((sectionFamilyLimitIso U hU R n).symm ≪≫ (Functor.leftUnitor _).symm) (m + 1)
  exact (lim.map_isZero hFam).of_iso (e.app F).symm

private instance : Presheaf.IsLocallySurjective J (arrow).hom :=
  (cover).presheafArrow_isLocallySurjective J id

private instance : QuasiIso (freeCechAugmentation J R arrow) :=
  quasiIso_freeCechAugmentation_of_locally_surjective J R arrow

attribute [local instance] HasDerivedCategory.standard

/-- The finite open cover computes the actual ordinary sheaf cohomology on the
full subcategory of coefficients acyclic on all its term functors. -/
def finiteOpenCoverCohomologyIso (n : ℕ) :
    (ComplexDerivedComparison.TermAcyclic Cech).ι ⋙
        Cech ⋙ HomologicalComplex.homologyFunctor _ _ n ≅
      (ComplexDerivedComparison.TermAcyclic Cech).ι ⋙ TopologicalDerivedSections.ordinaryCohomology X R n :=
  cohomologyIsoDerivedTargetHom J R arrow n ≪≫ Functor.isoWhiskerLeft _
    (freeRepresentableSectionsDerivedIso J R (⊤ : Opens X) n)

/-- An inhabited intersection of vertex stars of a finite triangulation of a Hausdorff
space is contractible, strongly locally contractible and paracompact. -/
theorem vertexStarIntersection_properties (T : Langlands.Topology.FiniteTriangulation X)
    [T2Space X] (n : ℕ) (α : Fin (n + 1) → Fin T.vertices)
    (hv : Nonempty (openTupleIntersection T.vertexOpenStar n α)) :
    ContractibleSpace (openTupleIntersection T.vertexOpenStar n α) ∧
      StronglyLocallyContractibleSpace (openTupleIntersection T.vertexOpenStar n α) ∧
      ParacompactSpace (openTupleIntersection T.vertexOpenStar n α) := by
  let V := openTupleIntersection T.vertexOpenStar n α
  refine ⟨contractibleSpace_openTupleIntersection_vertexStars T n α hv, ?_, ?_⟩
  · have := T.stronglyLocallyContractibleSpace
    exact V.isOpen.stronglyLocallyContractibleSpace
  · have : MetrizableSpace X := T.homeomorph.symm.isEmbedding.metrizableSpace
    have : MetrizableSpace V := inferInstanceAs (MetrizableSpace (V : Set X))
    let _ := TopologicalSpace.metrizableSpaceMetric V
    infer_instance

/-- A sheaf is acyclic for every Čech term functor of the vertex-star cover once the ordinary
cohomology of its restriction to every inhabited vertex-star intersection vanishes in
positive degrees. The empty intersections need no hypothesis. -/
theorem termAcyclic_vertexStars_of_isZero (T : Langlands.Topology.FiniteTriangulation X)
    (hT : ∀ x : X, ∃ v, x ∈ T.vertexOpenStar v) (F : A)
    (hF : ∀ n (α : Fin (n + 1) → Fin T.vertices),
      Nonempty (openTupleIntersection T.vertexOpenStar n α) → ∀ m,
        IsZero ((TopologicalDerivedSections.ordinaryCohomology
          (TopCat.of (openTupleIntersection T.vertexOpenStar n α)) R (m + 1)).obj
            ((OpenDerivedEvaluation.restrict (openTupleIntersection T.vertexOpenStar n α) R).obj
              F))) :
    ComplexDerivedComparison.TermAcyclic (finiteOpenCoverCochains T.vertexOpenStar hT R) F := by
  apply termAcyclic_of_openIntersections
  intro n α m
  let V := openTupleIntersection T.vertexOpenStar n α
  let F' := (OpenDerivedEvaluation.restrict V R).obj F
  let e := (OpenDerivedEvaluation.rightDerivedEvaluationIso V R (m + 1)).app F
  apply IsZero.of_iso _ e
  by_cases hv : Nonempty V
  · exact hF n α hv m
  · have : IsEmpty V := not_nonempty_iff.mp hv
    have h0 : IsZero F' :=
      (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).2 (fun x => isEmptyElim x)
    have : Injective F' := ⟨fun g f _ => ⟨0, h0.eq_of_tgt _ _⟩⟩
    exact (Langlands.Sheaf.CompactSupport.globalSections (X := TopCat.of V)
      (R := R)).isZero_rightDerived_obj_injective_succ m F'

/-- Every vertex-star intersection is acyclic for a sheaf whose restrictions
there are constant. The empty intersection has all section cohomology zero. -/
theorem termAcyclic_vertexStars (T : Langlands.Topology.FiniteTriangulation X)
    [T2Space X] (hT : ∀ x : X, ∃ v, x ∈ T.vertexOpenStar v)
    (vanishing : ContractibleConstantSheafAcyclicityStatement.{u}) (F : A)
    (hF : ∀ n (α : Fin (n + 1) → Fin T.vertices), let V := openTupleIntersection T.vertexOpenStar n α
      Nonempty V → ∃ N : M,
      Nonempty ((OpenDerivedEvaluation.restrict V R).obj F ≅
        (constantSheaf (Opens.grothendieckTopology V) M).obj N)) :
    ComplexDerivedComparison.TermAcyclic (finiteOpenCoverCochains T.vertexOpenStar hT R) F := by
  apply termAcyclic_vertexStars_of_isZero R T hT F
  intro n α hv m
  obtain ⟨h1, h2, h3⟩ := vertexStarIntersection_properties T n α hv
  obtain ⟨N, ⟨eF⟩⟩ := hF n α hv
  exact (vanishing (TopCat.of (openTupleIntersection T.vertexOpenStar n α)) R N m).of_iso
    ((TopologicalDerivedSections.ordinaryCohomology
      (TopCat.of (openTupleIntersection T.vertexOpenStar n α)) R (m + 1)).mapIso eF)

end Langlands.Cohomology.SiteCech
