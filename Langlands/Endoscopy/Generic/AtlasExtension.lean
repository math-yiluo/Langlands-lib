import Langlands.Endoscopy.Generic.OrdinaryCharts
import Langlands.Endoscopy.LieKernel.OrdinaryRoots

/-! # Disintegration for stable weights without a compact bound -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace MeasureTheory WeylRows Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe o

set_option maxHeartbeats 1200000 in
/-- Extend the two disintegration identities to stable weights locally constant
at regular points if the weighted Weyl sums exist on the target and each
source test has a match. -/
def AtlasExtensionStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F}
    (P : Kernel G ψ) (Q : Kernel H ψ) (L : Cartans G) (E : Cartans H)
    (V : ∀ x, Regular G x → Reverse K D x)
    {Ω : Type o} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (m : Measure Ω) (p : Ω → OrdinaryRow K D) (A : Charts P L m) (B : Charts Q E m),
    C.CarriesRoots → OrdinaryGeometry C D → Q.IsKernel → Continuous (fun w => (p w).y) →
    OrdinaryAtlas p A B → Disintegration P Q L E V m p →
    (∀ f, ∃ g, (ordinarySource K D).values P f = (ordinaryTarget K D).values Q g) →
    ∀ b : Space H → ℂ, (∀ w, Regular H w → ∀ᶠ v in 𝓝 w, b v = b w) →
    (∀ w v, Regular H w → Regular H v → v ∈ stable H K w → b v = b w) →
    (∀ g, ∃ t, Q.WeylSum E (fun v => Q.J v g * b v) t) →
    (∀ (f : SchwartzBruhat (Space G)) t, P.WeylSum L (reverseSum P V b f) t →
      Integrable (fun w => b (p w).y * (ordinarySource K D).values P f (p w)) m ∧
      t = ∫ w, b (p w).y * (ordinarySource K D).values P f (p w) ∂m) ∧
    (∀ (g : SchwartzBruhat (Space H)) t, Q.WeylSum E (fun v => Q.J v g * b v) t →
      Integrable (fun w => b (p w).y * (ordinaryTarget K D).values Q g (p w)) m ∧
      t = ∫ w, b (p w).y * (ordinaryTarget K D).values Q g (p w) ∂m)

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.AtlasExtensionStatement
