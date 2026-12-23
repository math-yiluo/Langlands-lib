import Langlands.Endoscopy.Weighted.TwistEmbedding
import Langlands.Endoscopy.Weighted.IntegralTwistRow
import Langlands.Endoscopy.Weighted.CoverJordanInclusions
import Langlands.Endoscopy.Weighted.JordanNeutral
import Langlands.Endoscopy.Weighted.ShiftCentralizer
import Langlands.Endoscopy.Weighted.DiagramCentralizerModelsProof

/-! # The ambient connected centralizer at an integral twist -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open CentralizerArrangement.CoverCells.Heights.Measures
open Langlands.Geometry.Building

attribute [local instance] diagramTopology affineGroup twistedLeviTopology

universe a b d e m v w

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {X : Type v} {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {T : HyperspecialTwistData D.M B} {L : RationalLevi P T}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {f : D.G ⟶ G} {V : TwistedUnit P.R.space}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "i₀" => twistRationalMap F D.G

/-- The Levi of the diagram as the integral Levi of the ambient chart,
with the chosen origin and its algebraic action. -/
structure AmbientTwist (L : RationalLevi P T) (M : TwistedLeviModel A U f)
    (E : TwistChart U V) : Prop where
  group : E.ambient.toMonoidHom.comp (rationalPoints.map f) = L.f
  origin : E.space U.origin = P.R.point
  action : M.δM = T.β.asIso
  model : M.levi = D.M

namespace AmbientTwist

variable {M : TwistedLeviModel A U f} {E : TwistChart U V}
  {y : D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {x : Additive (lieKernel D.G (SeparableClosure F))} {J : DiagramExponential D.G}
  (C : AmbientTwist L M E) (W : DiagramIntegralTwist T y) (Z : IntegralTwistRow R L J y x)

set_option maxHeartbeats 1000000
include C

/-- The algebraic action at the translated torsion point is the same
one that defines the corrected integral centralizer. -/
theorem adjoint : Aut.of (M.δM ≪≫ D.G.innerIso Z.k) = W.δ := by
  have hc : D.G.constantPoint Z.k (SplitExistence.extPoint Ω) =
      i₀ Z.k := by
    apply Over.OverMorphism.ext
    change baseMap F Ω ≫ Z.k.left = baseMap F Ω ≫ (rationalCoeffEquiv F D.G Z.k).left
    rw [rationalCoeffEquiv_left]
  have : Smooth D.G.X.hom := D.redG.smooth
  have : IsReduced D.G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F _ D.G.X.hom
  apply Aut.ext
  apply Iso.ext
  apply Grp.hom_ext
  apply SplitExistence.ext_of_extPoints Ω
  intro z
  change z ≫ (M.δM.hom ≫ (D.G.innerIso Z.k).hom).hom.hom = D.G.affinePointsTarget W.δ.asIso.hom 𝔸 z
  rw [C.action, ← W.action, ← Z.base, TwistedSpace.ad_left, Grp.comp_hom_hom, ← Category.assoc,
    comp_innerIso_hom, hc]
  change _ = i₀ Z.k * (B.ad T.origin).toMonoidHom z * _
  rw [T.originAction]
  rfl

theorem origin_eq : E.space (A.left (rationalPoints.map f Z.k) U.origin) =
    L.point (B.conj y⁻¹ T.base) := by
  have h₀ : T.origin ∈ twistedCoset B (i₀).range T.origin := ⟨1, Subgroup.one_mem _, B.one_left _⟩
  rw [E.left, C.origin, ← Z.base, L.left _ _ h₀, L.origin, ← C.group]
  rfl

/-- Construction from the same rational Levi element as in the
integral row, with the realization pulled back along the ambient chart. -/
theorem exists_point :
    ∃ Q : CentralizerPoint M (R.i.comp E.ambient.toMonoidHom) (R.x ∘ E.space),
      Q.x = Z.k ∧ E.space Q.point = L.point (B.conj y⁻¹ T.base) ∧ Q.leviAdjoint = W.δ := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := M.isConnectedReductive_ambient.smooth
  obtain ⟨D', k, hk, -, hs, ha⟩ := exists_smooth_fixed (M.δ ≪≫ G.innerIso (rationalPoints.map f Z.k))
  have hr : TwistedRealization A (R.i.comp E.ambient.toMonoidHom) (R.x ∘ E.space) := by
    refine ⟨R.compatible.embedding.comp E.ambient.toHomeomorph.isClosedEmbedding, ?_, ?_⟩
    · intro g ξ
      simp only [Function.comp_apply, E.left, R.compatible.left]
      rfl
    · intro ξ g
      simp only [Function.comp_apply, E.right, R.compatible.right]
      rfl
  refine ⟨⟨hr, Z.k, C.model.symm ▸ Z.level, ?_, D', hs, ha, k, hk⟩,
    rfl, C.origin_eq Z, C.adjoint W Z⟩
  rw [Function.comp_apply, C.origin_eq Z]
  exact Z.jordan.finite

omit C in
/-- The diagram's prescribed integral model is retained when the Levi
centralizer is embedded into the ambient connected centralizer. -/
structure Models (W : DiagramIntegralTwist T y)
    (Q : CentralizerPoint M (R.i.comp E.ambient.toMonoidHom) (R.x ∘ E.space)) where
  model : CentralizerModel Q
  incl : W.H ⟶ Q.D
  t : model.torus.toGrp ⟶ W.H
  square : incl ≫ Q.incl = W.j ≫ f
  torus : t ≫ incl = model.t
  inLevi : t ≫ W.j = model.tM
  centralizer : ∃ (A₀ : CommGroupScheme (Spec (CommRingCat.of F))) (a₀ : A₀.toGrp ⟶ Q.D),
    IsSplitSubtorus a₀ ∧ (torusCentralizer a₀).IsRepresentedBy incl
  maximal : IsMaximallySplitMaximalTorus t
  ambient : IsIntersectedModel Q.incl model.model M.ambient
  levi : IsIntersectedModel incl W.target model.model
  torusLevi : IsIntersectedModel t model.torusModel W.target
  torusAmbient : IsIntersectedModel model.t model.torusModel model.model

theorem exists_models (Q : CentralizerPoint M (R.i.comp E.ambient.toMonoidHom) (R.x ∘ E.space))
    (hδ : Q.leviAdjoint = W.δ) : Nonempty (Models W Q) := by
  have hf : IsConnectedFixed Q.leviAdjoint W.j := hδ.symm ▸ W.fixed
  have ht : IsIntersectedModel W.j W.target M.levi := C.model.symm ▸ W.second
  obtain ⟨N, i, t, hs, ht₁, ht₂, hc, hm, ha, hl, hu, hv⟩ :=
    ((diagramCentralizerModels M Q).2.2 W.H W.j hf).2 W.target ht
  exact ⟨N, i, t, hs, ht₁, ht₂, hc, hm, ha, hl, hu, hv⟩

theorem factor {Q : CentralizerPoint M (R.i.comp E.ambient.toMonoidHom) (R.x ∘ E.space)}
    (N : Models W Q) :
    (E.ambient.toMonoidHom.comp (rationalPoints.map Q.incl)).comp
      (rationalPoints.map N.incl) = L.f.comp (rationalPoints.map W.j) := by
  rw [← C.group]
  ext z
  simp only [MonoidHom.comp_apply, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
    N.square]

end AmbientTwist
end Langlands.Endoscopy.Weighted.Unramified
