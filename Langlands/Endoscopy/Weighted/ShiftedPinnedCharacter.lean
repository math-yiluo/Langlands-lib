import Langlands.Endoscopy.Weighted.ShiftedCharacterDiagram

/-! # The restricted parameter on a shifted pinned Lie orbit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ShiftedClass.PinnedChart
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open GeometricLie RationalLie Nonstandard Principal StableOrbit LieOrbitFactor LieTorusTwist
open CentralProjection LocalDuality TwistedConjugacy Multiplicative TorusAbelianization
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie
open GeometricIntegralForms LatticeExponential CocharacterComplex TorusLogCup Tate
open groupCohomology ClassFieldTheory.Local GaloisCohomology.Local

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {B : ShiftedClass M X}
  (L : B.PinnedChart T₀) {G C H : GroupScheme (Spec (CommRingCat.of F))}
  {i : B.n.group ⟶ G} (P : B.TorusPlacement i)

/-- Realization of the pinned cocharacters in the ambient geometric torus. -/
structure AmbientCoordinates where
  A : UpperTorus T₀ L.target.orbit
  l : L.target.D.Y ≃+ Lattice F (SeparableClosure F) P.T
  lift : ∀ x, post F (SeparableClosure F)
      (P.differential A ≫ (Additive.ofMul P.intoTorus : P.S ⟶ P.T))
      (extendIdentification T₀ L.target.Z.coord.split L.target.Z.coord.ident (SeparableClosure F) x) =
        l (L.target.T.f x)

namespace AmbientCoordinates

variable {L P} (a : L.AmbientCoordinates P)
  {δ : H ⟶ G} {q : C ⟶ H} {h : IsSimplyConnectedDerivedCover δ q} (f : M.group ⟶ C)
  (hsq : f ≫ q ≫ δ = B.D.f ≫ i)
  {R : P.Twist} {W J₁ J₂ : Type} [Group W] [TopologicalSpace W] [Group J₁] [Group J₂]
  [MulDistribMulAction W J₁] [MulDistribMulAction W J₂]
  {ρ' : J₁ →* J₂} {π : W →* (SeparableClosure F ≃ₐ[F] SeparableClosure F)}
  {Z : WeilTorus ((lattices π (R.twisted h)).dual continuousDual) ρ'}
  (e : R.Relation h Z) (param : ∀ y, e.s (ofAdd (a.l y)) = (L.target.q.s y).toMul)

include param in
/-- In these coordinates the adjoint projection of the Weil element restricts
    to the pinned dual point. -/
theorem projected : L.target.dual.val =
    dualMap (post F (SeparableClosure F) (P.intoPreimage a.A h f hsq)) Z.s := by
  apply MonoidHom.ext
  intro b
  obtain ⟨x, hx⟩ := (extendIdentification T₀ L.target.Z.coord.split L.target.Z.coord.ident
    (SeparableClosure F)).surjective b.toAdd
  change L.target.dual.val (ofAdd b.toAdd) =
    dualMap (post F (SeparableClosure F) (P.intoPreimage a.A h f hsq)) Z.s (ofAdd b.toAdd)
  rw [← hx, L.target.dual_apply, ← e.adjoint]
  change (L.target.q.s (L.target.T.f x)).toMul =
    e.s (ofAdd (post F (SeparableClosure F) (P.choice h).scToTorus
      (post F (SeparableClosure F) (P.intoPreimage a.A h f hsq)
        (extendIdentification T₀ L.target.Z.coord.split L.target.Z.coord.ident (SeparableClosure F) x))))
  rw [post_comp, ← P.square a.A h f hsq]
  exact ((congrArg (fun y => e.s (ofAdd y)) (a.lift x)).trans (param _)).symm

include param in
theorem lie_character (b : fixedDual (torusAction F (SeparableClosure F) T₀))
    (hb : b.val = dualMap (post F (SeparableClosure F) (P.intoPreimage a.A h f hsq)) Z.s) :
    L.target.orbit.χ = descendedTate F (SeparableClosure F) T₀ a.A.torus b := by
  have hpt : L.target.dual = b := Subtype.ext ((a.projected f hsq e param).trans hb.symm)
  rw [← hpt]
  exact L.target.character

variable {N : Type} [CommGroup N] [MulDistribMulAction W N]
  (c : Coefficients π N) (phase : H2 (Rep.ofMulDistribMulAction W N) →+ Additive ℂˣ)
  {J Y : Type} [Group J] [MulAction (SeparableClosure F ≃ₐ[F] SeparableClosure F) Y]
  {D : TwistedSpace J Y} {ρ : GeometricLie.Points (SeparableClosure F) C →* J}
  (U : PinnedTorus (GeometricIntegralForms.points (SeparableClosure F) (R.twisted h)) D ρ)
  (hs : U.sc = (ambient (SeparableClosure F) (P.choice h)).sc)
  (onto : Function.Surjective ((AlgEquiv.restrictNormalHom L.target.L).comp π))
  (I : InflationInvariant ((AlgEquiv.restrictNormalHom L.target.L).comp π) (c.finite L.target.L)
    (finiteInvariant F L.target.L (SeparableClosure F)) phase)

/-- The character diagram evaluated on the splitting field of the pinned chart. -/
def diagram := e.diagram a.A f hsq c phase U hs L.target.Z.coord.split onto I
  (a.lie_character f hsq e param)

include a hsq param hs onto I in
theorem weight_eq : L.weight = (e.omega c phase).comp (rationalPoints.map i) :=
  (a.diagram f hsq e param c phase U hs onto I).weight

include a hsq param hs onto I in
/-- The ambient character is evaluated at the image of the refinement transporter. -/
theorem factor_point (A : B.Projection) (x : B.n.lie) (b : Projection.Indices B x) :
    L.target.orbit.rationalFactor (A.point x b) =
      (e.omega c phase (rationalPoints.map i (scOrbitTransporter B.π
        (lieClassPoint (SeparableClosure F) B.n.group x b.1) b.2)) : ℂ) *
        L.target.orbit.rationalFactor (A.pr (lieClassPoint (SeparableClosure F) B.n.group x b.1)) := by
  rw [L.factor_point, a.weight_eq f hsq e param c phase U hs onto I, MonoidHom.comp_apply]

end AmbientCoordinates
end Langlands.Endoscopy.Weighted.ShiftedClass.PinnedChart
