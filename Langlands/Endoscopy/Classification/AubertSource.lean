import Langlands.Endoscopy.Classification.AubertUnitaryTwist
import Langlands.Endoscopy.SimultaneousTransfer.SchemeCentralizer
import Langlands.GroupScheme.Reductive.GeneralLinearIsConnectedReductiveProof
import Langlands.GroupScheme.Reductive.AffineWeilConnectedReductive
import Langlands.GroupScheme.Rational.LocalFieldDensity
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # The rational source for the two pinned GL twists -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open SimultaneousTransfer Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped PointInstances
universe b

variable {F : Type b} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} {α : G ≅ G}

/-- The two algebraic requirements on the twisted group, expressed using the action on sections. -/
structure InvolutiveGroup (α : G ≅ G) : Prop where
  reductive : IsConnectedReductive G
  involutive : Function.Involutive (rationalPoints.mapEquiv α)

namespace InvolutiveGroup
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Rational sections are dense, so the automorphism itself squares to the identity. -/
theorem square (h : InvolutiveGroup α) : α.hom ≫ α.hom = 𝟙 G := by
  have := h.reductive.smooth
  have := h.reductive.isAffineHom
  have := h.reductive.connectedSpace
  have : IsReduced G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F G.X.left G.X.hom
  apply Grp.hom_ext
  apply hom_ext_of_denseRationalPoints (hasDenseRationalPoints_of_localField F G)
  intro p
  rw [Grp.comp_hom_hom, Grp.id_hom_hom, ← Category.assoc, Category.comp_id]
  exact h.involutive p

/-- After base change the second power is conjugation by the identity section. -/
theorem outer (h : InvolutiveGroup α) : FiniteGeometricOuterOrder α := by
  let b := GroupScheme.baseChange (toAlgebraicClosure F)
  refine ⟨2, by decide, 1, ?_⟩
  apply Iso.ext
  change ((Iso.refl _ ≪≫ b.mapIso α) ≪≫ b.mapIso α).hom = ((b.obj G).innerIso 1).hom
  rw [Iso.trans_hom, Iso.trans_hom, Iso.refl_hom, Category.id_comp, Functor.mapIso_hom,
    ← Functor.map_comp, h.square, b.map_id, innerIso_one_hom]

end InvolutiveGroup

theorem SplitGL.group (n : ℕ) (F : Type b) [Field F] :
    InvolutiveGroup (SplitGL.pinned n F) :=
  ⟨GroupScheme.GeneralLinear.isConnectedReductiveStatement F (Fin n), SplitGL.involutive n F⟩

namespace RestrictedGL
variable {E : Type b} [Field E] [Algebra F E] [Module.Finite F E]

theorem involutive (n : ℕ) (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) :
    Function.Involutive (rationalPoints.mapEquiv (pinned n σ hσ)) := by
  intro x
  apply (rationalMatrix n F E).injective
  rw [rationalMatrix_twist, rationalMatrix_twist, glTwist_glTwist]

set_option maxRecDepth 3000 in
theorem group [Algebra.IsSeparable F E] (n : ℕ) (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) :
    InvolutiveGroup (pinned n σ hσ) :=
  ⟨AffineWeil.isConnectedReductive_restriction F E (SplitGL.scheme n E)
    (SplitGL.group n E).reductive, involutive n σ hσ⟩

end RestrictedGL

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem neutral_le (p : Regular α) (m : RegularModel α p.val) :
    neutralPoints m.i ≤ (rationalTwist α).centralizer p.val :=
  (schemeCentralizer G α p.val m.Z m.i m.represents).2.1

/-- The measure choices at the strongly regular points, relative to a fixed ambient measure. -/
structure OrbitalMeasures (α : G ≅ G) (dg : Measure (rationalPoints G)) where
  model : ∀ p : Regular α, RegularModel α p.val
  neutral : ∀ p : Regular α, OrbitMeasure dg (neutralPoints (model p).i)
  full : ∀ p : Regular α, OrbitMeasure dg ((rationalTwist α).centralizer p.val)
  components : ∀ p : Regular α, Components (neutral_le p (model p)) (neutral p) (full p)

/-- Use the trivial twisting character and the given compatible orbit measures. -/
def InvolutiveGroup.source (h : InvolutiveGroup α) {dg : Measure (rationalPoints G)}
    [dg.IsHaarMeasure] (m : OrbitalMeasures α dg) : Source α where
  reductive := h.reductive
  finiteOrder := h.outer
  ω := 1
  continuous := continuous_const
  dg := dg
  model := m.model
  le p := neutral_le p (m.model p)
  neutral := m.neutral
  full := m.full
  components := m.components

end Langlands.Endoscopy.Classification.PrincipalCuts
