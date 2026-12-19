import Langlands.Endoscopy.Generic.Induction
import Langlands.Endoscopy.Tempered.ConnectedRemovalStatement

/-! # The two lower generic packet inputs to removal of the scalar -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Whittaker Induction Tempered

universe g m h j i a v x z o p k l s t d e

/-- Specialization of the connected scalar removal argument of D.2.1
to the Levi and endoscopic packets of D.1.1. -/
def RemovalStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {M : Type m} [Group M] [TopologicalSpace M]
    (P : Subgroup G) (q : P →* M) (δ : SmoothCharacter ℂ P)
    (w : WhittakerDatum F G) (wₘ : WhittakerDatum F M)
    {φ φₘ : FiniteParameter F} {Sₘ : Type s} [Group Sₘ] [Fintype Sₘ]
    {Cₘ : φₘ.Components Sₘ} (Qₘ : SmoothPacket.{0,m,j,s,v,d} wₘ Cₘ)
    (u : φ.centralizer) (W : M ≃* M) (D : EndoscopicPacket.{g,h,a,t,z,e} w u),
    SmoothConjecture wₘ Qₘ → D.LowerStrong →
    IsClosed (P : Set G) → IsClosed (w.U : Set G) →
    (∃ C : Set G, IsCompact C ∧ ∀ y : G, ∃ b : P, ∃ c ∈ C, (b : G) * c = y) →
    Jacquet.Localization.IsLimitOfCompactSubgroups w.U → IsOpen (w.χ.ker : Set w.U) →
    HeredityGeometry P w.U q δ w.χ wₘ.U wₘ.χ → (∀ b, IsSmooth ((Qₘ.π b).comp q)) →
    (∀ b, Nontrivial (functionals wₘ.U wₘ.χ (Qₘ.π b)) →
      Module.finrank ℂ (functionals wₘ.U wₘ.χ (Qₘ.π b)) = 1) →
    (∀ b, Nontrivial (functionals wₘ.U wₘ.χ (Qₘ.π b)) →
      Nonempty (Representation.Equiv ((Qₘ.π b).comp W.symm.toMonoidHom) (Qₘ.π b))) →
    let R := fixedInduction P q δ Qₘ.characters W
    ∀ (hR : ∀ b, IsAdmissible (R b))
      (T : ∀ b, (R b).IntertwiningMap (R b))
      (A : ∀ b, Splitting.{g,max g v,x,i} (R b)),
      FixesGeneric T A w.U w.χ →
      ∀ {B : Type p} [Fintype B] (w' : B → WhittakerDatum F D.H),
      RegularTest.{g,h,max j i,a,x,z,o,p,k,l} μ D.ν (occurrenceFamily A)
        D.packet.characters D.matching w.U w.χ (fun r => (w' r).U) (fun r => (w' r).χ) →
      ∀ c : ℂ, Proportional D.matching (operatorSum μ R hR T)
        (D.packet.characters.weighted D.ν D.stable) c →
      c = 1 ∧
      (∀ f f', D.matching f f' → D.packet.characters.weighted D.ν D.stable f' =
        operatorSum μ R hR T f) ∧
      ∃ f : SchwartzBruhat G, f ≠ 0 ∧ operatorSum μ R hR T f = 1

end Langlands.Endoscopy.Generic
