import Langlands.Stabilization.Global.HeckeSimpleSystems
import Langlands.Stabilization.Global.HeckeSpectralImage

/-! # Elliptic labels and the support of proper terms -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe u

/-- Proper endoscopic products at an elliptic class split the blocks disjointly.
No proper Levi induction contributes to this class at any radius. -/
def EllipticSupportStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {C : CuspidalData.{u}} {n : ℕ} {Z : HeckeStage F} (Φ : HeckeParameter Z K C n)
    (R : HeckeRanks F K C), R.Below n → Φ.Separates → Φ.Rigid →
    ∀ ψ : LinearParameters C n, Elliptic C ψ.val.val → ∀ t : ℝ,
      (∀ s r, Φ.ProductBlocks t (Φ.c ψ) s r → t = Φ.t ψ ∧ ψ.val.val = s + r ∧
        Elliptic C s ∧ Elliptic C r ∧ Disjoint s r) ∧
      ¬ Φ.LeviSource R t (Φ.c ψ) ∧
      ∀ {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
        {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
        [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi X A κ)
        [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]
        {S : Finset (FinitePlace F)} (J : HeckeJoint X S) (q : ↥(X.U.CA X.D) → Z.U.CA Z.D),
        H.Inducing Φ R J q →
        let T := J.fibre (q ∘ classOf) t (Φ.c ψ)
        H.EmptyProper J T ∧ ∀ f : X.Level S, H.remainder J T f = 0

end Langlands.Endoscopy.GlobalPacket.Exhaustion
