import Langlands.Endoscopy.MW.EndoscopicTwist
import Langlands.Endoscopy.MW.SpaceNorm
import Langlands.Endoscopy.SimultaneousTransfer.Auxiliary

/-! # Norm data in a rational chart of the contracted product -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison SimultaneousTransfer RootCentre TwistedTransferFactor CentralFibre
universe u

attribute [local instance] SplitPinning.towerAffine

namespace SpaceNorm

/-- Keep the pinned torus diagram, replacing the target twist and target origin. -/
def rechart {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}
    (N : NormChart α θ) (β : H ≅ H) (g : rationalPoints H)
    (hc : adjointAt β g⁻¹ = Iso.refl H) : NormChart α β where
  P := N.P
  Q := N.Q
  e := N.e
  e' := g⁻¹
  a := N.a
  pinned := N.pinned
  central := hc
  ξ := N.ξ
  onto := N.onto
  kernel := N.kernel
  torusAffine := N.torusAffine
  torusFinite := N.torusFinite

variable {F : Type u} [Field F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G}
  {θ : baseChanged F (AlgebraicClosure F) H ≅ baseChanged F (AlgebraicClosure F) H}
  (N : NormChart ((baseChange (toAlgebraicClosure F)).mapIso α) θ) (S : EndoscopicSpace N.P α H)
local notation "Ω" => AlgebraicClosure F
local notation "B" => baseChange (toAlgebraicClosure F)

/-- The chart is the left chart at the chosen point, including on the
rational twisted space. Matching and relative regularity use its geometric image. -/
def AtFixed (x : S.Fixed) (β : H ≅ H) (D : NormData α β) : Prop :=
  (∃ (e : Origins N.P ((B).mapIso α)) (g : SpaceGroup Ω H)
      (hc : adjointAt ((B).mapIso β) g⁻¹ = Iso.refl (baseChanged F Ω H)),
    e.val = N.e ∧ x.val = S.pair g (classOf e) ∧ D.chart = rechart N ((B).mapIso β) g hc) ∧
  (∀ b, image N S (S.space.chart x.val b) = classImage D.chart b) ∧
  (∀ T, S.Restricts T → ∀ δ,
    (∀ a, D.Related δ a ↔ rationalExtend F Ω G a ∈ image N S (T.chart x δ).val) ∧
    (D.Strong δ ↔ ∃ a ∈ image N S (T.chart x δ).val,
      Nonempty (RegularModel ((B).mapIso α) a))) ∧
  ((∀ σ b, rationalConjugate F Ω G σ '' image N S b = image N S (S.descent σ b)) →
    ∀ σ b, rationalConjugate F Ω G σ '' classImage D.chart b =
      classImage D.chart (rationalConjugate F Ω H σ b))

end SpaceNorm
open SpaceNorm

/-- From a geometric diagram and a fixed point obtain a geometrically inner
algebraic twist and the rational norm data for simultaneous transfer. -/
def PointNormStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {θ : baseChanged F (AlgebraicClosure F) H ≅ baseChanged F (AlgebraicClosure F) H}
    (N : NormChart ((baseChange (toAlgebraicClosure F)).mapIso α) θ)
    (S : EndoscopicSpace N.P α H)
    {ξ : Subgroup.center (SpaceGroup (AlgebraicClosure F) G) →*
      Subgroup.center (SpaceGroup (AlgebraicClosure F) H)},
    FiniteGeometricOuterOrder α → N.WeylCompatibility →
    Restriction N.P N.Q (CommGroupScheme.groupHom N.ξ) ξ → S.IsInduced ξ →
    ∀ x : S.Fixed, (∃ T, S.Restricts T) ∧
      ∃ (β : H ≅ H) (D : NormData α β),
        S.AtPoint x β ∧ GeometricallyInner β ∧ AtFixed N S x β D

end Langlands.Endoscopy.MW
