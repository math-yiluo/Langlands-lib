import Langlands.Stabilization.Ordinary.Local.FibreLocalization
import Langlands.Stabilization.Ordinary.Local.StableUnitPositivity
import Langlands.Stabilization.Ordinary.Local.TorusRationalCharacters

/-! # Removing the auxiliary unramified places from the sum of defects -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.GroupScheme.TorusPointsTensorGalois Langlands.Global.AdelicFunctoriality
open Langlands.ClassFieldTheory.Global.FundamentalClass Langlands.Endoscopy.LocalDuality
open Langlands.Endoscopy.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped CategoryTheory.MonObj NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension
open scoped Classical

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

open FibreLabel TorusNorm

namespace FibreLabel

/-- Decomposition map at a selected place of the splitting field. -/
abbrev localMap {F E : Type} [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] {v : FinitePlace F} (w : FinitePlacesAbove E v) :=
  letI : w.1.asIdeal.LiesOver v.asIdeal := w.2
  decompositionHom v w.1

/-- The given scalar is the stable unit integral at a class meeting the level. -/
def UnitValue {F : Type} [Field F] [NumberField F] (v : FinitePlace F) (c : ℂ) : Prop :=
  ∃ (H : LocalTestData (Sum.inr v : Place F)) (_ : Subsingleton H.Z)
    (m : H.Measures) (h : m.Converges) (i : H.I) (t : H.Reg i)
    (R : H.Representatives i t) (f : H.Test),
    H.OpenLevel ∧ H.IsUnitTest f ∧
    (∃ y ∈ H.K i, geometricConjugate (Iso.refl (H.C i).G) t.val y) ∧
    c = m.stable h R f

end FibreLabel

/-- The finite-place reduction for a fixed nonidentity label and a
rational point bounded outside the retained and completely split places. -/
def FibrePlaceSumStatement : Prop :=
  ∀ (F E : Type) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E]
    (T : CommGroupScheme (Spec (CommRingCat.of F))),
    IsSplitTorus (baseChanged F E T).toGrp →
    let ρ := cocharacterLattice.galoisRepresentation F E T
    ∀ (Y : Submodule ℤ (cocharacterLattice (baseChanged F E T))),
      (∀ g, ∀ y ∈ Y, ρ g y ∈ Y) →
    ∀ (κ : fixedDual ρ), label ρ Y κ ≠ 1 →
    ∀ (V S : Finset (FinitePlace F)) (w : ∀ v : FinitePlace F, FinitePlacesAbove E v),
      (∀ v ∈ S, relativeRank (ρ.comp (localMap (w v))) Y = relativeRank ρ Y) →
      let active := fun v => label (ρ.comp (localMap (w v))) Y
        (Elliptic.restrictDual ρ (localMap (w v)) κ) ≠ 1
      ∀ (x : affinePoints T.toGrp (CommAlgCat.of F F)),
        (∀ u : FinitePlace E, Outside V u → ∀ ψ,
          u.valuation E (rationalCharacter F E T ψ x : E) = 1) →
      ∀ (e A B : FinitePlace F → ℂ), (∑ v ∈ S, e v) = 0 →
        (∀ v ∈ S, v ∉ V → active v → B v = e v * A v) →
        (∀ v ∈ S, v ∉ V → active v →
          (∀ ψ, (w v).1.valuation E (rationalCharacter F E T ψ x : E) = 1) →
          UnitValue v (A v) ∧ B v = 0) →
        (∀ v ∈ S, active v) ∧ (∀ v ∈ S, v ∉ V → e v = 0) ∧
          (∑ v ∈ S ∩ V, e v) = 0

end Langlands.Stabilization.Ordinary.Local
