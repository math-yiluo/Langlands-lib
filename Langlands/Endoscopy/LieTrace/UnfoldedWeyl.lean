import Langlands.Endoscopy.LieTrace.TruncatedWeyl
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! # The compact truncation on two copies of a regular orbit -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration SimultaneousTransfer
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
  CompactlySupported
universe u

section
variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

/-- The lift averages to the cutoff on the quotient. -/
def IsCutoffLift (A : Subgroup Γ) [MeasurableSpace A] (da : Measure A)
    (U : Set (LeftQuotient A)) (b : C_c(Γ, ℝ)) : Prop :=
  ∀ x, (∫ a : A, b (a.val * x) ∂da) = U.indicator (fun _ => (1 : ℝ)) (Quotient.mk _ x)

/-- The weight on the product of two left quotients, evaluated using representatives. -/
def torusWeight (T : Subgroup Γ) [MeasurableSpace T] (dt : Measure T) (b : C_c(Γ, ℝ))
    (p : LeftQuotient T × LeftQuotient T) : ℝ :=
  ∫ t : T, b (p.1.out⁻¹ * t.val * p.2.out) ∂dt
end

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ)
  (b : C_c(rationalPoints G, ℝ)) (f f' : SchwartzBruhat (Space G))

def unfoldedPair (X : Space G) (hx : Regular G X)
    (p : LeftQuotient (torus G X) × LeftQuotient (torus G X)) : ℂ :=
  ActionOrbital.orbitFunction (rationalPoints G) X f.val p.1 *
    ActionOrbital.orbitFunction (rationalPoints G) X f'.val p.2 *
    torusWeight (torus G X) (P.measures X hx).dh b p

def unfoldedOrbital (N : P.Normalization) (X : Space G) : ℂ := by
  classical
  exact if hx : Regular G X then
    (↑(N.b X / N.a * lieDiscriminantFactor F X ^ 2) : ℂ) *
      ∫ p, unfoldedPair P b f f' X hx p ∂(P.measures X hx).ν.prod (P.measures X hx).ν
    else 0
end

/-- Unfolding holds for every continuous compactly supported lift of the cutoff. -/
def UnfoldedWeylStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ), CoherentMeasures G P.dg P.measures →
    ∀ (N : P.Normalization) (C : Cartans G) (A : Subgroup (rationalPoints G))
      (hA : ∀ a : A, ∀ X : Space G, a.val • X = X) (m : OrbitMeasure P.dg.val A)
      (U : Set (LeftQuotient A)), IsCompact U → IsOpen U →
      (∃ b : C_c(rationalPoints G, ℝ), IsCutoffLift A m.dh U b ∧ ∀ x, 0 ≤ b x) ∧
      ∀ b : C_c(rationalPoints G, ℝ), IsCutoffLift A m.dh U b → ∀ f f' : SchwartzBruhat (Space G),
        (∀ X (hx : Regular G X),
          let T := torus G X
          let dt := (P.measures X hx).dh
          let ν := (P.measures X hx).ν
          Continuous (torusWeight T dt b) ∧
          (∀ x y, Integrable (fun t : T => b (x⁻¹ * t.val * y)) dt ∧
            torusWeight T dt b (Quotient.mk _ x, Quotient.mk _ y) =
              ∫ t : T, b (x⁻¹ * t.val * y) ∂dt) ∧
          Integrable (unfoldedPair P b f f' X hx) (ν.prod ν)) ∧
        unfoldedOrbital P b f f' N = truncatedOrbital P A hA m.ν U f f' N ∧
        P.WeylSum C (unfoldedOrbital P b f f' N) (truncatedKernel P A hA m.ν U f f')

end Langlands.Endoscopy.LieTrace
