import Langlands.BaseChange.Unitary.SimilitudeAdelicBoxProduct

/-! # Normalizing an archimedean centralizer by one adelic box -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2200
set_option maxHeartbeats 1000000

open AlgebraicGeometry CategoryTheory MeasureTheory
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.QuotientIntegration
open Langlands.GroupScheme Langlands.TraceFormula
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary
variable (k : Type) [Field k] [NumberField k]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

set_option hygiene false in local notation "X" => AdelicGroupPoints k G
set_option hygiene false in local notation "Y" => InfiniteAdelicGroupPoints k G
set_option hygiene false in local notation "V" => Langlands.Global.FinitePlace k
set_option hygiene false in local notation "Xv" => fun v : V => PlaceGroupPoints k G (Sum.inr v)
set_option hygiene false in local notation "π" => fun v : V => atPlace k G (Sum.inr v)

private local instance : MeasurableSpace Y := borel _
private local instance : BorelSpace Y := ⟨rfl⟩

/-- Choose the archimedean centralizer Haar measure so that the mass of a
compact identity neighbourhood agrees with the retained product of masses. -/
def SimilitudeCentralizerBoxNormalization (k : Type) [Field k] [NumberField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] : Prop :=
  ∀ {S : Finset V} (U : SimilitudeTensorLevel k G S) (R : Finset V) (x : X)
    (M : Measure (twistedCentralizer (MonoidHom.id X) x)) [M.IsHaarMeasure]
    (n : ∀ v, SimilitudeLocalOrbitalMeasures (MonoidHom.id _) (U.localMeasure v)),
    ∃ (A : Set Y) (ν : Measure (twistedCentralizer (MonoidHom.id Y) (infinite k G x))),
      IsCompact A ∧ ν.IsHaarMeasure ∧
      let C := similitudeCentralizerBox k G U (MonoidHom.id X) x R A (fun v => U.level v)
      0 < (M C).toReal ∧ ((M C).toReal : ℂ) = ((ν (Subtype.val ⁻¹' A)).toReal : ℂ) *
        ∏ v ∈ R, (((n v).centralizer (π v x) (Subtype.val ⁻¹' (U.level v : Set _))).toReal : ℂ)

end Langlands.BaseChange.Unitary
