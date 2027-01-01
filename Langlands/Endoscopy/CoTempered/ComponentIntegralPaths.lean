import Langlands.Endoscopy.CoTempered.ComponentColumnTest
import Langlands.Endoscopy.CoTempered.ClassicalDiagram

/-! # The punctured comparisons for a component column -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MainDiagram
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open Filter _root_.Topology GenericIntertwining
universe u g r i o t v k a l w m n

set_option maxHeartbeats 3000000 in
/-- The two punctured comparisons follow from the upper family and
continued raw integrals with graded normalizers on the same reflection.
The scalar evidence suffices even in the character cancellation cases. -/
def ComponentIntegralPathsStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {R : J.Operators} {x : Key K} {p : B.Presentation x} {N : p.Counts}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {F : StarCommonField.{u,g,r,i,o,t,v,k,l} B S}
    {j : Fin p.t} {d : (B.packet p.residual).Occ} {X : ComponentStandardRow F p j d}
    {Q : ComponentInducing X} {s : N.Summand ((B.packet p.residual).label d)}
    (Y : ComponentSelection R N Q s), ComponentScalarEvidence Y →
    let A := Q.I.F
    let G := (B.group x).X
    ∀ [NonarchimedeanGroup G] [SecondCountableTopology G]
      (line : ℂ → Fiber.{g,r} G) (H : Charts line) (bottom : ∀ z, (line z).Bottom),
      Nonempty (UpperLine.{g,r,w} A.b line bottom) →
      ∀ {P M U : Subgroup G} {O : OuterParabolic P M U} (W : Reflection O),
        (R.lift p p.flipAll.toWeyl).rep = W.w →
        ∀ (μ : SelfDualMeasure A.F (baseExtension A.F) A.ψF)
          {h : ℕ} (T : LRep nonarchimedean (weilSubgroup A.F (baseExtension A.F)) h)
          (I : InversionFields A.ψF),
          Nonempty (IntegralLine.{g,r,m,n} W H bottom
            (A.maximalMultiplier μ T I) (A.refinedMultiplier μ T I)) →
          (∀ᶠ z in 𝓝[≠] (0 : ℂ), (line z).Upper (bottom z)) ∧
          ∃ common : ℂ → ℂ, ∀ᶠ z in 𝓝[≠] (0 : ℂ),
            common z ≠ 0 ∧ (line z).RawComparison (bottom z)
              (common z * normalizedGamma.{u,u} A.F A.E A.numerator A.ψE A.μ z)
              (common z * normalizedGamma.{u,u} A.F A.E A.denominator A.ψE A.μ z)

end Langlands.Endoscopy.CoTempered
