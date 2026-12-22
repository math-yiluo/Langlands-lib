import Langlands.Endoscopy.Weighted.DiagramLeviRealization
import Langlands.Endoscopy.Weighted.DiagramMatchingParameter
import Langlands.Endoscopy.Weighted.HyperspecialMatching

/-! # Rational diagram coordinates for a regular matching row -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField GaloisPointComparison
open Langlands.Endoscopy.Weighted.Unramified
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}

/-- Meaning of the diagram test, class indices and neutral subgroups of
the original coefficient row in the rational Levi chart. -/
structure DiagramRowModel (C : DiagramLevi (D := D) (Z := Z) (B := B) P R O)
    (M : DiagramLeviModel C) (j : P.L.rows.regular) : Prop where
  converse : ∀ x, ∀ T : DiagramFrame D,
    T.Joins O (C.target (P.L.q j.val)) (C.coordinates.geometric x) →
    ∃ k, P.L.U.diagram k (P.L.q j.val) x
  indexed : ∀ x k, P.L.U.diagram k (P.L.q j.val) x →
    ∃ i, ∃ a : P.M, P.L.P.conj a (P.L.p i) = x
  closed : ∀ δ ∈ P.locus j, ∀ a ∈ P.M, P.R.space.conj a δ ∈ P.locus j
  neutral : ∀ x k, P.L.U.diagram k (P.L.q j.val) x →
    ∃ W, IsGeometricTorusPart B (C.coordinates.geometric x) W ∧
      P.L.U.neutral (P.L.P.ad x) = (W.comap (twistRationalMap F D.G)).map M.f.toMonoidHom

/-- The rational chart identifies the entire row and its component divisors.
The two power conditions are in the groups used for the ambient unit test. -/
structure DiagramRowRealization (C : DiagramLevi (D := D) (Z := Z) (B := B) P R O)
    (M : DiagramLeviModel C) (j : P.L.rows.regular) {T : HyperspecialTwistData D.M B}
    (L : RationalLevi P T) (E : DiagramExponential D.G)
    (Z₀ : Additive (lieKernel D.G (SeparableClosure F))) : Prop where
  group : ∀ u, L.f u = (M.f u).val
  point : ∀ x, L.point (C.coordinates.geometric x) = P.L.incl x
  locus : letI := O.galois
          P.locus j = L.point '' rationalGeometricClass B
            (SeparableClosure F ≃ₐ[F] SeparableClosure F) ⊤ (B.left (E.exp Z₀) T.base)
  connected : ∀ k, ∃ δ ∈ twistedCoset B (twistRationalMap F D.G).range T.origin, ∃ W,
    L.point δ = (P.sums j).δ k ∧ IsGeometricTorusPart B δ W ∧
      (P.sums j).connected k = (W.comap (twistRationalMap F D.G)).map L.f
  torsion : ∀ y ∈ twistLocus (SeparableClosure F ≃ₐ[F] SeparableClosure F) ⊤ T.I,
    DiagramTorsion (residueChar F) (R.x (L.point (B.conj y⁻¹ T.base)))
  unipotent : ∀ u, twistRationalMap F D.G u ∈ E.exp '' E.domain →
    IsTopUnipotent (residueChar F) (L.f u)

/-- Pass from a matching parameter at the given argument to the rational
class, connected subgroups and ambient power conditions of the row. -/
def DiagramMatchingRowStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
    {Z : DiagramCentralCocycle D} {X : Type v},
    let K := SeparableClosure F
    let 𝕂 := CommAlgCat.of F K
    ∀ {B : TwistedSpace (D.G.affinePoints 𝕂) X}
      {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
      {H : Type m} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
      {R : CompactOrigin P.R H} (C : DiagramLevi (D := D) (Z := Z) (B := B) P R O)
      (M : DiagramLeviModel C) (j : P.L.rows.regular),
    WaldspurgerGroupBound F D.G → Nonempty (AmbientUnitPosition P R.i R.x) →
    DiagramRowModel C M j →
    ∀ {ε u₀ : D.H.affinePoints 𝕂} {Q : DiagramUnramified O ε}
      {s c h b g p n : DiagramPinned F K} {L : DiagramLieData s c h b g}
      {V : DiagramReferenceCoordinates D L.D s.datum}
      {W : V.Comparison Q} {U : DiagramUnramifiedCharts Q L V}
      {I : DiagramInnerData L p} {S : DiagramShiftData I n}
      {A : DiagramUnramifiedAlignment U S} {r : Differential W}
      (J : DiagramMatchingParameter A r (C.target (P.L.q j.val)) u₀),
    ∃ ℓ : RationalLevi P Q.point.twist, DiagramRowRealization C M j ℓ J.E J.Z₀


end Langlands.Endoscopy.Weighted
