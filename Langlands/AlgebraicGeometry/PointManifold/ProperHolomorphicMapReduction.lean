import Langlands.AlgebraicGeometry.ClosedGraphMorphism
import Langlands.AlgebraicGeometry.PointManifold.CompactImmersionStatement
import Langlands.AlgebraicGeometry.PointManifold.ProperHolomorphicMapStatement
import Langlands.AlgebraicGeometry.PointManifold.SmoothSchemeProducts
import Langlands.AlgebraicGeometry.PointTopology.LocalFieldProperPointProofs

/-! # Holomorphic maps between smooth proper complex schemes: reduction to Chow's theorem -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology

attribute [local instance] rationalSchemeTopology

/-- The complex points of a proper complex scheme are compact. -/
theorem compactSpace_rationalPoint_complex (X : Over (Spec (CommRingCat.of ℂ)))
    [IsProper X.hom] : CompactSpace (RationalPoint ℂ X) := by
  let := schemePointTopology ℂ X ℂ
  have hn : ¬ DiscreteTopology ℂ := by
    intro h
    let := h
    exact zero_ne_one (PreconnectedSpace.trivial_of_discrete (X := ℂ).elim 0 1)
  let : CompactSpace (RingPoint ℂ X ℂ) :=
    (localFieldProperPointProperties_proof ℂ hn).2 X
  exact (rationalSchemePointHomeomorph ℂ X).symm.surjective.compactSpace
    (rationalSchemePointHomeomorph ℂ X).symm.continuous

variable {X Y : Over (Spec (CommRingCat.of ℂ))}

/-- A product of proper complex schemes is proper. -/
theorem isProper_tensor_hom [IsProper X.hom] [IsProper Y.hom] : IsProper (X ⊗ Y).hom := by
  have hp : IsPullback (fst X Y).left (snd X Y).left X.hom Y.hom :=
    Over.isPullback_of_binaryFan_isLimit
      (BinaryFan.mk (fst X Y) (snd X Y)) (tensorProductIsBinaryProduct X Y)
  have : IsProper (fst X Y).left :=
    MorphismProperty.of_isPullback (P := @IsProper) hp.flip ‹IsProper Y.hom›
  rw [← Over.w (fst X Y)]
  infer_instance

/-- The graph map `p ↦ (p, f p)` of a map of complex points, with values in the complex points
of the product `X ⊗ Y`. -/
def graphPoint (f : RationalPoint ℂ X → RationalPoint ℂ Y) (p : RationalPoint ℂ X) :
    RationalPoint ℂ (X ⊗ Y) :=
  lift p (f p)

/-- The graph map `graphPoint f` is a section of the first projection. -/
@[simp]
theorem graphPoint_fst (f : RationalPoint ℂ X → RationalPoint ℂ Y) (p : RationalPoint ℂ X) :
    graphPoint f p ≫ fst X Y = p :=
  lift_fst _ _

/-- The graph `p ↦ (p, f p)` of an analytic map of complex points is analytic. -/
theorem contMDiff_graph {n m : ℕ} (hX : SmoothOfRelativeDimension n X.hom)
    (hY : SmoothOfRelativeDimension m Y.hom) (f : RationalPoint ℂ X → RationalPoint ℂ Y)
    (hf : letI := smoothSchemePointCharts hX
      letI := smoothSchemePointCharts hY
      ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) ω f) :
    letI := smoothSchemePointCharts hX
    letI := smoothSchemePointCharts (smoothOfRelativeDimension_tensor hX hY)
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n + m) → ℂ) ω
      (graphPoint f) := by
  let := smoothSchemePointCharts hX
  let := smoothSchemePointCharts hY
  let := smoothSchemePointCharts (smoothOfRelativeDimension_tensor hX hY)
  have h1 : ContMDiff 𝓘(ℂ, Fin n → ℂ) (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin m → ℂ)) ω
      (fun p : RationalPoint ℂ X => (p, f p)) :=
    contMDiff_id.prodMk hf
  have h2 := contMDiff_rationalPointPair hX hY
  have h3 := h2.comp h1
  exact h3

/-- The graph `p ↦ (p, f p)` of an analytic map of complex points is an immersion. -/
theorem injective_mfderiv_graph {n m : ℕ} (hX : SmoothOfRelativeDimension n X.hom)
    (hY : SmoothOfRelativeDimension m Y.hom) (f : RationalPoint ℂ X → RationalPoint ℂ Y)
    (hf : letI := smoothSchemePointCharts hX
      letI := smoothSchemePointCharts hY
      ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) ω f) (x : RationalPoint ℂ X) :
    letI := smoothSchemePointCharts hX
    letI := smoothSchemePointCharts (smoothOfRelativeDimension_tensor hX hY)
    Function.Injective (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n + m) → ℂ)
      (graphPoint f) x) := by
  let := smoothSchemePointCharts hX
  let := smoothSchemePointCharts hY
  have hXY := smoothOfRelativeDimension_tensor hX hY
  let := smoothSchemePointCharts hXY
  have := smoothSchemePointIsManifold hX
  have := smoothSchemePointIsManifold hXY
  have hs := contMDiff_graph hX hY f hf
  have hfst : ContMDiff 𝓘(ℂ, Fin (n + m) → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (fun q : RationalPoint ℂ (X ⊗ Y) => q ≫ fst X Y) :=
    contMDiff_rationalSchemePointsMap hXY hX (fst X Y)
  have hcomp : (fun q : RationalPoint ℂ (X ⊗ Y) => q ≫ fst X Y) ∘ graphPoint f = id := by
    funext p
    exact graphPoint_fst f p
  intro v w hvw
  have hd := mfderiv_comp_apply x (hfst.mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp))
  rw [hcomp, mfderiv_id] at hd
  exact (hd v).trans (by rw [hvw]; exact (hd w).symm)

/-- **GAGA for morphisms, from Chow's theorem.** If the complex points of a compact immersed
complex manifold in a smooth separated quasi-compact complex scheme always form a Zariski-closed
set, then every holomorphic map between the complex points of smooth proper complex schemes is
induced by a morphism of schemes: apply the hypothesis to the graph of the map in the product,
then the closed graph theorem `exists_hom_of_isClosed_graph`. -/
theorem properHolomorphicMapAlgebraicity_of_compactImmersion
    (hC : CompactImmersionZariskiClosedStatement) : ProperHolomorphicMapAlgebraicityStatement := by
  intro X Y n m hX hY hXp hYp f hf
  have hXY := smoothOfRelativeDimension_tensor hX hY
  have : IsProper (X ⊗ Y).hom := isProper_tensor_hom
  have : Smooth X.hom := @SmoothOfRelativeDimension.smooth n _ _ X.hom hX
  have hinj : Function.Injective (graphPoint f) := by
    intro p p' h
    have := congrArg (fun q : RationalPoint ℂ (X ⊗ Y) => q ≫ fst X Y) h
    simpa only [graphPoint_fst] using this
  let := smoothSchemePointCharts hX
  have := smoothSchemePointIsManifold hX
  have := compactSpace_rationalPoint_complex X
  obtain ⟨C, hCcl, hCs⟩ := hC (X ⊗ Y) (n + m) hXY inferInstance inferInstance n
    (RationalPoint ℂ X) _ (contMDiff_graph hX hY f hf) hinj (injective_mfderiv_graph hX hY f hf)
  exact Langlands.AlgebraicGeometry.exists_hom_of_isClosed_graph f C hCcl fun q =>
    (hCs q).trans (by simp only [Set.mem_range, graphPoint, eq_comm])

end Langlands.AlgebraicGeometry.PointManifold
