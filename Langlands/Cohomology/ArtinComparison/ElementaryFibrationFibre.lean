import Langlands.Cohomology.ArtinComparison.ElementaryFibrationTopology
import Langlands.Cohomology.OpenRestrictionCohomology
import Langlands.AlgebraicGeometry.PointTopology.SchemePointFiniteLimits

/-!
# Fibres of elementary fibrations on complex points

The fibre of `f(ℂ) : X(ℂ) → S(ℂ)` over a complex point `s` is the complex-point space of the
scheme-theoretic fibre `X ×_S Spec ℂ`. For an elementary fibration that fibre again carries
relative curve compactification data, so `PuncturedCurveCohomologyStatement` applies to it.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Topology
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Cohomology.LocallyConstantCohomology

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The compactification data are stable under precomposition with an isomorphism. -/
theorem HasRelativeCurveCompactification.of_iso_comp {X X' S : Scheme} {f : X ⟶ S}
    (h : HasRelativeCurveCompactification f) (e : X' ≅ X) :
    HasRelativeCurveCompactification (e.hom ≫ f) := by
  obtain ⟨P, D, j, i, p, hj, hi, hfp, hcompl, hrest⟩ := h
  refine ⟨P, D, e.hom ≫ j, i, p, inferInstance, hi, by rw [Category.assoc, hfp], ?_, hrest⟩
  rw [← hcompl]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨e.hom y, by simp⟩
  · rintro ⟨y, rfl⟩
    exact ⟨e.inv y, by simp⟩

/-- The structure morphism of the test object `Spec ℂ` over `Spec ℂ` is the identity. -/
theorem ringTest_hom_complex : (ringTest ℂ ℂ).hom = 𝟙 _ := by
  simp [ringTest]

/-- The complex points of `Spec ℂ` over itself form a single point. -/
instance subsingleton_ringPoint_ringTest : Subsingleton (RingPoint ℂ (ringTest ℂ ℂ) ℂ) := by
  constructor
  intro p q
  ext1
  have hp := Over.w p
  have hq := Over.w q
  rw [ringTest_hom_complex, Category.comp_id] at hp hq
  rw [hp, hq]

variable {S X : Over (Spec (.of ℂ))} (f : X ⟶ S) (s : complexPoints S)

/-- A complex point of `S`, viewed as a morphism from `Spec ℂ` over `Spec ℂ`. -/
abbrev pointHom : ringTest ℂ ℂ ⟶ S := s

/-- The scheme-theoretic fibre of `f` over a complex point `s`, as a scheme over `Spec ℂ`. -/
abbrev pointFibre : Over (Spec (.of ℂ)) := pullback f (pointHom s)

/-- The complex points of the scheme-theoretic fibre of `f` over `s` are homeomorphic to
the fibre of `f(ℂ)` over `s`. -/
def pointFibreHomeomorph :
    complexPoints (pointFibre f s) ≃ₜ ((schemePointTopCatFunctor ℂ ℂ).map f) ⁻¹' {s} := by
  haveI : Subsingleton (complexPoints (ringTest ℂ ℂ)) := subsingleton_ringPoint_ringTest
  let g : complexPoints (ringTest ℂ ℂ) → complexPoints S := fun t => t ≫ pointHom s
  have hg : IsEmbedding g := .of_subsingleton g
  have hrange : range g = {s} := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      have ht : t = 𝟙 _ := Subsingleton.elim _ _
      simp [g, ht]
    · rintro rfl
      exact ⟨𝟙 _, Category.id_comp _⟩
  let c := PullbackCone.mk (pullback.fst f (pointHom s)) (pullback.snd f (pointHom s))
    pullback.condition
  let e₁ : complexPoints (pointFibre f s) ≃ₜ
      {q : complexPoints X × complexPoints (ringTest ℂ ℂ) // q.1 ≫ f = q.2 ≫ pointHom s} :=
    schemePullbackPointHomeomorph ℂ ℂ c (pullbackIsPullback f (pointHom s))
  let e₂ := TopCat.pullbackHomeoPreimage _ ((schemePointTopCatFunctor ℂ ℂ).map f).hom.continuous g
    hg
  exact e₁.trans (e₂.trans (Homeomorph.setCongr (by rw [hrange])))

/-- The structure morphism of the fibre is a base change of `f`, up to isomorphism. -/
theorem pointFibre_hom :
    (pointFibre f s).hom = (PreservesPullback.iso (Over.forget _) f (pointHom s)).hom ≫
      pullback.snd f.left (pointHom s).left := by
  rw [← Over.w (pullback.snd f (pointHom s)), ringTest_hom_complex, Category.comp_id]
  exact (PreservesPullback.iso_hom_snd (Over.forget _) f (pointHom s)).symm

/-- The fibre of `f` over a complex point of `S` inherits the compactification data of `f`, by
base change along the point. -/
theorem hasRelativeCurveCompactification_pointFibre
    (hf : HasRelativeCurveCompactification f.left) :
    HasRelativeCurveCompactification (pointFibre f s).hom := by
  rw [pointFibre_hom]
  exact (hf.baseChange _).of_iso_comp _

/-- The fibre of `f` over a complex point of `S` is locally of finite type over `ℂ`. -/
theorem locallyOfFiniteType_pointFibre [LocallyOfFiniteType X.hom] :
    LocallyOfFiniteType (pointFibre f s).hom := by
  have : LocallyOfFiniteType (f.left ≫ S.hom) := by rw [Over.w f]; infer_instance
  have : LocallyOfFiniteType f.left := locallyOfFiniteType_of_comp f.left S.hom
  rw [pointFibre_hom]
  infer_instance

/-- The fibre cohomology statement, transported to any space homeomorphic to a fibre of
`f(ℂ)` and stated with coefficients in locally constant functions. -/
theorem fibre_lcCohomology (hFC : PuncturedCurveCohomologyStatement)
    [LocallyOfFiniteType X.hom] (hf : HasRelativeCurveCompactification f.left)
    (F : Type) [TopologicalSpace F] (e : F ≃ₜ ((schemePointTopCatFunctor ℂ ℂ).map f) ⁻¹' {s})
    (R : Type) [CommRing R] (M : ModuleCat.{0} R) [Finite M] :
    (∀ i, IsZero (lcCohomology R M (TopCat.of F) (i + 2))) ∧
      Finite (lcCohomology R M (TopCat.of F) 0) ∧ Finite (lcCohomology R M (TopCat.of F) 1) := by
  have := locallyOfFiniteType_pointFibre f s
  have h := hFC (pointFibre f s) (hasRelativeCurveCompactification_pointFibre f s hf) R M
  let φ : TopCat.of F ≅ complexPoints (pointFibre f s) :=
    TopCat.isoOfHomeo (e.trans (pointFibreHomeomorph f s).symm)
  have ψ : ∀ n, (TopologicalDerivedSections.ordinaryCohomology (complexPoints (pointFibre f s))
      R n).obj ((constantSheaf (Opens.grothendieckTopology (complexPoints (pointFibre f s)))
        (ModuleCat.{0} R)).obj M) ≅ lcCohomology R M (TopCat.of F) n := fun n =>
    (TopologicalDerivedSections.ordinaryCohomology _ R n).mapIso
      (OpenRestriction.constantSheafIso R _ M) ≪≫
      haveI := isIso_lcPullback_of_isIso R M φ.hom n
      asIso (lcPullback R M φ.hom n)
  refine ⟨fun i => (h.1 i).of_iso (ψ (i + 2)).symm, ?_, ?_⟩
  · have := h.2.1
    exact Finite.of_equiv _ ((ψ 0).toLinearEquiv.toEquiv)
  · have := h.2.2
    exact Finite.of_equiv _ ((ψ 1).toLinearEquiv.toEquiv)

end Langlands.Cohomology.ArtinComparison
