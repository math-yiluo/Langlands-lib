import Langlands.Endoscopy.CoTempered.StarNormalization
import Langlands.Endoscopy.CoTempered.RawContinuation

/-! # Recovering the two raw operators from their normalized families -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Filter _root_.Topology Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart

universe u g r

/-- Remove the two scalar multipliers pointwise. At zeros and poles only
the punctured germs of the resulting families are used. -/
def Raw.unscale {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {F : Fiber.{g,r} G} (B : F.Bottom) (a b : ℂ) : Raw F :=
  ⟨a⁻¹ • F.maximal, b⁻¹ • B⟩

/-- The two actual multipliers are meromorphic, and dividing the normalized
maps by them recovers the raw maps in every chamber of convergence.
The regularity condition concerns the two composites with the inclusions. -/
def ChamberNormalizationStatement : Prop :=
  ∀ (X : StarFactors.{u}) (μ : SelfDualMeasure X.F (baseExtension X.F) X.ψF)
    {d : ℕ} (T : LRep nonarchimedean (weilSubgroup X.F (baseExtension X.F)) d)
    (I : InversionFields X.ψF),
    let a := X.maximalMultiplier μ T I
    let b := X.refinedMultiplier μ T I
    Meromorphic a ∧ Meromorphic b ∧
    ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      {F : ℂ → Fiber.{g,r} G} (H : Charts F) (B : ∀ s, (F s).Bottom),
      let J := fun s => Raw.unscale (B s) (a s) (b s)
      (H.RawRegular (fun s => ⟨(F s).maximal, B s⟩) → H.RawRegular J) ∧
      ∀ z : ℂ, ∀ᶠ s in 𝓝[≠] z,
        a s ≠ 0 ∧ b s ≠ 0 ∧ (J s).Multiplied (B s) (a s) (b s) ∧
        ∀ K : Raw (F s), K.Multiplied (B s) (a s) (b s) → K = J s

end Langlands.Endoscopy.CoTempered.MainDiagram
