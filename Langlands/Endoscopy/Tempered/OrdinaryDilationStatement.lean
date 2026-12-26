import Langlands.Endoscopy.Tempered.KernelRowsStatement
import Langlands.Endoscopy.Tempered.PacketNeighborhoodsStatement

/-! # Square dilation in the ordinary Lie comparison -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open MeasureTheory MulAction QuotientIntegration HarmonicAnalysis LieKernel LieTrace KernelRows
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

/-- The exponent of the discriminant factor on a regular orbit. -/
def KernelRows.orbitDim {F : Type} [Field F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (x : Space G) : ℕ :=
  Module.finrank F (Space G ⧸ LinearMap.ker (LieAlgebra.ad F (Space G) x))

/-- The row set is stable under square dilation and the transfer factor
without the absolute discriminant is unchanged, including off its support. -/
def KernelRows.Homogeneous {F : Type} [Field F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] (D : OrdinaryData G H) : Prop :=
  ∀ y ∈ D.rows, ∀ a : Fˣ, a ^ 2 • y ∈ D.rows ∧
    ∀ x, D.Δ (a ^ 2 • y) (a ^ 2 • x) = D.Δ y x

/-- The two measured rows of an ordinary comparison admit simultaneous
square dilations, with their own absolute discriminant exponents. -/
def OrdinaryDilationStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (K : Type) [Field K] [Algebra F K] (D : OrdinaryData G H)
    {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel H ψ)
    (hp : LieTrace.Converges P) (hq : LieTrace.Converges Q)
    (hX : ∀ i j, Regular G ((ordinarySource K D).point i j))
    (hY : ∀ i j, Regular H ((ordinaryTarget K D).point i j)) (d d' : ℕ),
    CoherentMeasures G P.dg P.measures → CoherentMeasures H Q.dg Q.measures →
    (∀ x, Regular G x → orbitDim G x = d) → (∀ y, Regular H y → orbitDim H y = d') →
    KernelRows.Homogeneous D →
    ∀ (r : OrdinaryRow K D) (a : Fˣ), ∃ r' : OrdinaryRow K D, r'.y = a ^ 2 • r.y ∧
      (rows P hp (ordinarySource K D) hX r).Rescales (rows P hp (ordinarySource K D) hX r') d a ∧
      (rows Q hq (ordinaryTarget K D) hY r).Rescales (rows Q hq (ordinaryTarget K D) hY r') d' a

end Langlands.Endoscopy.Tempered
