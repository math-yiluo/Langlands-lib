import Langlands.AlgebraicGeometry.PointTopology.ComplexProjectiveMatrixPoints
import Langlands.AlgebraicGeometry.PointTopology.ComplexProjectiveMatrixEquations
import Langlands.AlgebraicGeometry.PointTopology.HProjectivePointCompactness
import Langlands.Topology.CompactRealAlgebraicTriangulation

/-! # A compact real algebraic model of complex projective scheme points -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open MvPolynomial

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.AlgebraicGeometry.PointTopology

open Langlands.AlgebraicGeometry.ProjectiveSpace Langlands.Topology

/-- The nonzero vector lies in the homogeneous zero set precisely when its
projection matrix lies in the associated column locus. -/
theorem normalizedOuterProduct_mem_projectiveMatrixColumnLocus_iff {V : Type*} [Fintype V]
    (S : Set (MvPolynomial V ℂ)) (hS : ∀ F ∈ S, ∃ d : ℕ, F.IsHomogeneous d)
    {z : V → ℂ} (hz : z ≠ 0) :
    normalizedOuterProduct z ∈ projectiveMatrixColumnLocus S ↔ ∀ F ∈ S, eval z F = 0 := by
  let a (j : V) := star (z j) / (coordinateNormSq z : ℂ)
  have he (j : V) : (fun i => normalizedOuterProduct z i j) = a j • z := by
    funext i
    simp only [normalizedOuterProduct, Pi.smul_apply, smul_eq_mul, a, div_mul_eq_mul_div]
    rw [mul_comm (z i)]
  constructor
  · intro hm F hF
    obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
      by_contra! h
      exact hz (funext h)
    have ha : a j ≠ 0 := div_ne_zero (star_ne_zero.mpr hj)
      (Complex.ofReal_ne_zero.mpr (coordinateNormSq_pos hz).ne')
    obtain ⟨d, hd⟩ := hS F hF
    have h := hm.2 j F hF
    rw [he, Langlands.GroupScheme.FlagCore.eval_smul_of_isHomogeneous hd] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero d ha)
  · intro hzS
    refine ⟨isRankOneProjection_normalizedOuterProduct hz, fun j F hF => ?_⟩
    obtain ⟨d, hd⟩ := hS F hF
    rw [he, Langlands.GroupScheme.FlagCore.eval_smul_of_isHomogeneous hd, hzS F hF, mul_zero]

variable (n : ℕ)
local notation "Vn" => Fin (n + 1)
local notation "P" => Over.mk (projectiveSpaceToSpec ℂ n)
local notation "gr" => projectiveSpaceGrading ℂ n
local notation "RP" => RingPoint ℂ P ℂ
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- The homogeneous members of the vanishing ideal of a closed set of projective space. -/
def homogeneousVanishingPolynomials (Z : Set (ProjectiveSpace ℂ n)) : Set (MvPolynomial Vn ℂ) :=
  {F | F ∈ ProjectiveSpectrum.vanishingIdeal (𝒜 := gr) Z ∧ ∃ d : ℕ, F.IsHomogeneous d}

private theorem closedSupport_mem_iff_coordinates {Z : Set (ProjectiveSpace ℂ n)} (hZ : IsClosed Z)
    (p : RP) : p.left (IsLocalRing.closedPoint ℂ) ∈ Z ↔
      ∀ F ∈ homogeneousVanishingPolynomials n Z, eval (relativeProjectiveCoordinates n p) F = 0 := by
  let y := p.left (IsLocalRing.closedPoint ℂ)
  have hy : HasCoordinates y (relativeProjectiveCoordinates n p) :=
    hasCoordinates_relativeProjectiveCoordinates n p
  constructor
  · intro hz F hF
    obtain ⟨d, hd⟩ := hF.2
    exact (hy d F hd).mp ((ProjectiveSpectrum.mem_vanishingIdeal _ _).mp hF.1 y hz)
  · intro h
    have he : ProjectiveSpectrum.zeroLocus gr (ProjectiveSpectrum.vanishingIdeal (𝒜 := gr) Z) = Z :=
      (ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure _ _).trans hZ.closure_eq
    rw [← he]
    refine (ProjectiveSpectrum.mem_zeroLocus _ _ _).2 fun F hF => ?_
    refine (mem_asHomogeneousIdeal_iff_homogeneousComponent y F).2 fun d => ?_
    have hd := homogeneousComponent_isHomogeneous d F
    apply (hy d _ hd).2
    refine h _ ⟨(ProjectiveSpectrum.mem_vanishingIdeal _ _).2 (fun x hx => ?_), d, hd⟩
    exact (mem_asHomogeneousIdeal_iff_homogeneousComponent x F).1
      ((ProjectiveSpectrum.mem_vanishingIdeal _ _).1 hF x hx) d

variable {X : Over (Spec (CommRingCat.of ℂ))} (i : X ⟶ Over.mk (projectiveSpaceToSpec ℂ n))
  [IsClosedImmersion i.left]

private theorem exists_lift_of_closedSupport_mem (p : RP)
    (h : p.left (IsLocalRing.closedPoint ℂ) ∈ Set.range i.left) :
    ∃ q : RingPoint ℂ X ℂ, q ≫ i = p := by
  let b := pullback.snd i.left p.left
  have : IsClosedImmersion b := inferInstanceAs (IsClosedImmersion (pullback.snd i.left p.left))
  have : Surjective b := ⟨fun y => by
    change y ∈ Set.range (pullback.snd i.left p.left)
    rw [Scheme.Pullback.range_snd]
    have : Subsingleton (ringTest ℂ ℂ).left := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
    have hy : y = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    exact hy.symm ▸ h⟩
  have : IsReduced (ringTest ℂ ℂ).left := inferInstanceAs (IsReduced (Spec (CommRingCat.of ℂ)))
  have : IsIso b := isIso_of_isClosedImmersion_of_surjective b
  let f : Sℂ ⟶ X.left := inv b ≫ pullback.fst i.left p.left
  have hf : f ≫ i.left = p.left := by
    dsimp only [f]
    rw [Category.assoc, pullback.condition]
    change inv b ≫ b ≫ p.left = p.left
    simp
  refine ⟨Over.homMk f ?_, ?_⟩
  · rw [← Over.w i, ← Category.assoc, hf]
    exact Over.w p
  · apply RingPoint.ext
    exact hf

private theorem projectiveMatrix_mem_columnLocus (p : RP) :
    complexProjectiveMatrix n p ∈ projectiveMatrixColumnLocus
      (homogeneousVanishingPolynomials n (Set.range i.left)) ↔
        p.left (IsLocalRing.closedPoint ℂ) ∈ Set.range i.left := by
  exact (normalizedOuterProduct_mem_projectiveMatrixColumnLocus_iff _ (fun F hF => hF.2)
    (relativeProjectiveCoordinates_ne_zero n p)).trans
      ((closedSupport_mem_iff_coordinates n i.left.isClosedEmbedding.isClosed_range p).symm)

include i in
/-- Actual complex points of a closed subscheme of projective space are homeomorphic to
real polynomial equations in the real and imaginary entries of a projection matrix. -/
theorem complexProjectivePointAlgebraicModel :
    ∃ I : Ideal (MvPolynomial (ComplexMatrixCoordinate Vn) ℝ),
      Nonempty (@Homeomorph (RingPoint ℂ X ℂ) (MvPolynomial.zeroLocus ℝ I)
        (schemePointTopology ℂ X ℂ) _) := by
  let _ : TopologicalSpace (RingPoint ℂ X ℂ) := schemePointTopology ℂ X ℂ
  let _ : TopologicalSpace RP := schemePointTopology ℂ P ℂ
  have hproj : IsHProjective X.hom := ⟨n, i.left, inferInstance, Over.w i⟩
  have : CompactSpace (RingPoint ℂ X ℂ) :=
    compactSpace_schemePointTopology_of_isHProjective ℂ ℂ X hproj
  let S := homogeneousVanishingPolynomials n (Set.range i.left)
  obtain ⟨I, hI⟩ := exists_realZeroLocus_projectiveMatrixColumnLocus S
  let e := complexMatrixRealCoordinatesHomeomorph (V := Vn)
  let t (q : RingPoint ℂ X ℂ) := complexProjectiveMatrix n (q ≫ i)
  have ht (q : RingPoint ℂ X ℂ) : t q ∈ projectiveMatrixColumnLocus S := by
    apply (projectiveMatrix_mem_columnLocus n i (q ≫ i)).2
    exact ⟨q.left (IsLocalRing.closedPoint ℂ), rfl⟩
  let f (q : RingPoint ℂ X ℂ) : MvPolynomial.zeroLocus ℝ I := ⟨e (t q), by
    rw [hI]
    change e.symm (e (t q)) ∈ projectiveMatrixColumnLocus S
    simpa only [Homeomorph.symm_apply_apply] using ht q⟩
  have hf : Continuous f := (e.continuous.comp ((continuous_complexProjectiveMatrix n).comp
    (schemePointContinuity_proof ℂ ℂ X P i))).subtype_mk _
  have hinc := isClosedEmbedding_schemeClosedPointMap ℂ ℂ i
  let E := complexProjectiveMatrixHomeomorph n
  have hinj : Function.Injective f := by
    intro q r hqr
    apply hinc.isEmbedding.injective
    apply E.injective
    apply Subtype.ext
    change t q = t r
    exact e.injective (congrArg Subtype.val hqr)
  have hsurj : Function.Surjective f := by
    intro y
    have hy : e.symm y.1 ∈ projectiveMatrixColumnLocus S := (Set.ext_iff.mp hI y.1).mp y.2
    let p : RP := E.symm ⟨e.symm y.1, hy.1⟩
    have hp : complexProjectiveMatrix n p = e.symm y.1 :=
      congrArg Subtype.val (E.apply_symm_apply ⟨e.symm y.1, hy.1⟩)
    obtain ⟨q, hq⟩ := exists_lift_of_closedSupport_mem n i p
      ((projectiveMatrix_mem_columnLocus n i p).1 (hp.symm ▸ hy))
    refine ⟨q, Subtype.ext ?_⟩
    change e (complexProjectiveMatrix n (q ≫ i)) = y.1
    rw [hq, hp, Homeomorph.apply_symm_apply]
  exact ⟨I, ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hf hf.isClosedMap⟩⟩

/-- The real algebraic triangulation theorem gives finite triangulations of the
actual complex point spaces of projective schemes. -/
theorem finiteTriangulation_complexProjectivePoints
    (h : CompactRealAlgebraicTriangulationStatement) (X : Over Sℂ) (hX : IsHProjective X.hom) :
    @Nonempty (@FiniteTriangulation (RingPoint ℂ X ℂ) (schemePointTopology ℂ X ℂ)) := by
  let _ : TopologicalSpace (RingPoint ℂ X ℂ) := schemePointTopology ℂ X ℂ
  have : CompactSpace (RingPoint ℂ X ℂ) :=
    compactSpace_schemePointTopology_of_isHProjective ℂ ℂ X hX
  obtain ⟨n, j, hj, hj_base⟩ := hX
  let i : X ⟶ Over.mk (projectiveSpaceToSpec ℂ n) := Over.homMk j hj_base
  have : IsClosedImmersion i.left := hj
  obtain ⟨I, ⟨e⟩⟩ := complexProjectivePointAlgebraicModel n i
  have := e.compactSpace
  obtain ⟨T⟩ := h _ I (isCompact_iff_compactSpace.mpr inferInstance)
  exact ⟨{ T with homeomorph := T.homeomorph.trans e.symm }⟩

end Langlands.AlgebraicGeometry.PointTopology
