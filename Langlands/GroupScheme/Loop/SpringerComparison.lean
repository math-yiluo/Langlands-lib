import Langlands.GroupScheme.Loop.SpringerSpecialization
import Langlands.GroupScheme.SectionTorsorActionProof
import Langlands.GroupScheme.SectionOperatorStabilizer
import Langlands.GroupScheme.OrbitGerbe

/-! # Specialization of the equivariant centralizer comparison -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop.SpringerDatum

open FppfTorsor.TwistBaseChange ActionStabilizer

variable {k : CommRingCat.{u}} {S : Scheme.{u}} {G : GroupScheme S} {Z C : Over S}
    (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z)
    (hi : b.hom ≫ χ = snd G.X Z ≫ χ) (hε : ε ≫ χ = 𝟙 C)
    (f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b)
    (hf : IsEquivariantExtension b χ ε f)
    {r : Spec (CommRingCat.of (PowerSeries k)) ⟶ S}
    (a : Over.mk r ⟶ C) (U : Z.left.Opens)

/-- The comparison evaluated over the disc at the chosen invariant. -/
def comparison :
    (specialize b r (a ≫ ε) U).CentralizerFamily ((baseChange a.left).obj (fibreGroup b ε))
      ((Over.pullback r).map χ) where
  invariant := specialize_invariant b (a ≫ ε) U hi
  eval {W} z hz :=
    let h := (specialize_section_iff b U χ ε hε a z).mp hz
    { toFun := sectionOperator b χ ε f a (point r Z W z) h
      map_one' := sectionOperator_one b χ ε f a _ h
      map_mul' := sectionOperator_mul b χ ε f a _ h }
  fixes := by
    intro W z hz j
    apply (point r Z W).injective
    rw [point_specialize_smul b (a ≫ ε) U]
    exact sectionOperator_fixed b χ ε f a _ ((specialize_section_iff b U χ ε hε a z).mp hz) j
  natural := by
    intro W V t z hz hz' j
    exact (sectionOperator_naturality b χ ε f a _
      ((specialize_section_iff b U χ ε hε a z).mp hz) j t _
      ((specialize_section_iff b U χ ε hε a (t ≫ z)).mp hz')
      ((Over.mapPullbackAdj r).homEquiv_naturality_left_symm t z).symm).symm
  conjugate := by
    intro W g z hz hz' j
    exact sectionOperator_conjugation b χ ε f a _
      ((specialize_section_iff b U χ ε hε a z).mp hz) hf j g _
      ((specialize_section_iff b U χ ε hε a (g • z)).mp hz')
      (point_specialize_smul b (a ≫ ε) U g z)

variable (he : IsSectionExtension b χ ε U f) (hu : Set.range ε.left ⊆ U)
    {W : Over (Spec (CommRingCat.of (PowerSeries k)))}

private theorem regular_reference (hu : Set.range ε.left ⊆ U) :
    Set.range (point r Z W (toUnit W ≫ (specialize b r (a ≫ ε) U).gamma)).left ⊆ U := by
  rw [point_specialize b (a ≫ ε) U]
  rintro _ ⟨w, rfl⟩
  exact hu ⟨a.left (W.hom w), rfl⟩

private theorem operator_at_reference
    (j : W ⟶ ((baseChange a.left).obj (fibreGroup b ε)).X) :
    (he.sectionOperatorEquiv a (point r Z W (toUnit W ≫ (specialize b r (a ≫ ε) U).gamma))
      ((specialize_section_iff b U χ ε hε a _).mp (Category.assoc _ _ _))
      (regular_reference b ε a U hu) j).val =
      baseChangePointsEquiv r G W (j ≫ (comparison b χ ε hi hε f hf a U).hom.hom.hom) := by
  rw [he.sectionOperatorEquiv_apply]
  erw [CentralizerFamily.hom, comp_homOfPoints]
  rfl

/-- The specialized homomorphism is the full stabilizer of the reference
section if the section lies in the comparison open. -/
theorem comparison_stabilizer (he : IsSectionExtension b χ ε U f) (hu : Set.range ε.left ⊆ U) :
    @FppfTorsor.IsOrbitStabilizer _ _ _ _ (specialize b r (a ≫ ε) U).action
      (comparison b χ ε hi hε f hf a U).hom
      (specialize b r (a ≫ ε) U).gamma := by
  constructor
  · constructor
    intro W j j' hj
    apply (he.sectionOperatorEquiv a (point r Z W (toUnit W ≫ (specialize b r (a ≫ ε) U).gamma))
      ((specialize_section_iff b U χ ε hε a _).mp (Category.assoc _ _ _))
      (regular_reference b ε a U hu)).injective
    apply Subtype.ext
    rw [operator_at_reference b χ ε hi hε f hf a U he hu,
      operator_at_reference b χ ε hi hε f hf a U he hu, hj]
  · intro W g
    constructor
    · intro hg
      have h := congrArg (point r Z W) hg
      rw [point_specialize_smul b (a ≫ ε) U] at h
      obtain ⟨j, hj⟩ := (he.sectionOperatorEquiv a _
        ((specialize_section_iff b U χ ε hε a _).mp (Category.assoc _ _ _))
        (regular_reference b ε a U hu)).surjective ⟨baseChangePointsEquiv r G W g, h⟩
      refine ⟨j, (baseChangePointsEquiv r G W).injective ?_⟩
      exact (operator_at_reference b χ ε hi hε f hf a U he hu j).symm.trans
        (congrArg Subtype.val hj)
    · rintro ⟨j, rfl⟩
      exact (comparison b χ ε hi hε f hf a U).hom_fixes j

private theorem reference_value {V : Over S} (x : V ⟶ Z) (d : V ⟶ C) (hx : x = d ≫ ε)
    (j : V.left ⟶ (fibreGroup b ε).X.left)
    (hj : j ≫ (fibreGroup b ε).X.hom = x.left ≫ χ.left)
    (he : IsSectionExtension b χ ε U f) (ho : Set.range (sectionOrbit b ε).left ⊆ U)
    (hs : ε ≫ χ = 𝟙 C) :
    (sectionValue b χ ε f x j hj).left =
      j ≫ pullback.fst (stabilizerGroup b).X.hom ε.left ≫ (stabGroup b).left := by
  subst x
  exact he.value_at_section ho hs d j hj

private theorem map_fst {B D : Scheme.{u}} (t : D ⟶ B) {H K : GroupScheme B} (u : H ⟶ K) :
    ((baseChange t).map u).hom.hom.left ≫ pullback.fst K.X.hom t =
      pullback.fst H.X.hom t ≫ u.hom.hom.left := pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

private theorem inclusion_fst :
    (fibreInclusion b ε).hom.hom.left ≫ pullback.fst G.X.hom C.hom =
      pullback.fst (stabilizerGroup b).X.hom ε.left ≫ (stabGroup b).left := by
  change (((baseChange ε.left).map (stabilizerHom b)).hom.hom.left ≫
    (Descent.pullbackComparison Z.hom ε.left C.hom ε.w G).hom.hom.hom.left) ≫ _ = _
  rw [Category.assoc, Descent.pullbackComparison_hom_fst Z.hom ε.left C.hom ε.w G,
    reassoc_of% (map_fst ε.left (stabilizerHom b)), stabilizerHom_hom, stabIncl_left_fst]

private theorem canonical_fst :
    ((baseChange a.left).map (fibreInclusion b ε) ≫
      (Descent.pullbackComparison C.hom a.left r a.w G).hom).hom.hom.left ≫
      pullback.fst G.X.hom r = pullback.fst (fibreGroup b ε).X.hom a.left ≫
        pullback.fst (stabilizerGroup b).X.hom ε.left ≫ (stabGroup b).left := by
  rw [Grp.comp_hom_hom, Over.comp_left, Category.assoc,
    Descent.pullbackComparison_hom_fst C.hom a.left r a.w G,
    reassoc_of% (map_fst a.left (fibreInclusion b ε)), inclusion_fst]

/-- Along the section, comparison induces exactly the base change of the
canonical inclusion of its stabilizer into the ambient group. -/
theorem comparison_hom (he : IsSectionExtension b χ ε U f)
    (ho : Set.range (sectionOrbit b ε).left ⊆ U) :
    (comparison b χ ε hi hε f hf a U).hom =
      (baseChange a.left).map (fibreInclusion b ε) ≫
        (Descent.pullbackComparison C.hom a.left r a.w G).hom := by
  apply hom_ext_points
  intro W j
  apply (baseChangePointsEquiv r G W).injective
  erw [CentralizerFamily.hom, comp_homOfPoints]
  change baseChangePointsEquiv r G W (sectionOperator b χ ε f a
    (point r Z W (toUnit W ≫ (specialize b r (a ≫ ε) U).gamma))
    ((specialize_section_iff b U χ ε hε a _).mp (Category.assoc _ _ _)) j) = _
  erw [sectionOperator, MulEquiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  have hx : point r Z W (toUnit W ≫ (specialize b r (a ≫ ε) U).gamma) =
      (ActionStabilizer.basePoint (Z := Over.mk r) W ≫ a) ≫ ε := by
    erw [point_specialize b (a ≫ ε) U, Category.assoc]
  rw [reference_value b χ ε f U _ _ hx _ _ he ho hε,
    baseChangePointsEquiv_left, baseChangePointsEquiv_left,
    Over.comp_left, Category.assoc, Category.assoc, canonical_fst]

end Langlands.GroupScheme.Loop.SpringerDatum
