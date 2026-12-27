import Langlands.Stabilization.Ordinary.Local.TorusRetainedTerms
import Langlands.Stabilization.Ordinary.Local.TorusPointTopology

/-! # Three-place vanishing for local functions on a torus -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Tate Langlands.Global
open Langlands.GroupScheme.TorusPointsTensorGalois Langlands.ClassFieldTheory.Local
open scoped CategoryTheory.MonObj MonoidalCategory NumberField
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

open TorusNorm

universe u z w

/-- Vanishing on the regular locus for the affine point topology, from
inversion and a sum of local functions on bounded rational points. -/
def TorusLocalVanishingStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype (E ≃ₐ[F] E)]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left],
    IsSplitTorus (baseChanged F E T).toGrp →
    ∀ (M : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)),
    let D := latticeRepresentation F E T
    ∃ t : ∀ P : FullPlace M, (M ⊗ D).ρ.invariants ≃+
        Additive (affinePoints T.toGrp (CommAlgCat.of F (P.v.adicCompletion F))),
    (∀ P : FullPlace M, letI : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2
      ∀ b, (GaloisPoint.relativeExtend F (P.v.adicCompletion F) (P.w.1.adicCompletion E)
        T.toGrp).toAdditive (t P b) = localEvaluation F E (P.v.adicCompletion F)
          (P.w.1.adicCompletion E) T P.dec M P.q b.val) ∧
    ∀ (V : Finset (FinitePlace F)) (W : Finset (FinitePlace E)) (P Q U : FullPlace M),
      P.Matches Q → P.Matches U → P.w.1 ≠ Q.w.1 → P.w.1 ≠ U.w.1 → Q.w.1 ≠ U.w.1 →
      P.v ∈ V → Q.v ∈ V → U.v ∈ V → P.w.1 ∉ W → Q.w.1 ∉ W → U.w.1 ∉ W →
      (∀ v ∈ W, v.under (𝓞 F) ∈ V) →
      ∀ (I : Type z) [Finite I] (χ : I → characterLattice (baseChanged F E T)),
      (∀ i, χ i ≠ 0) →
      letI : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2
      let K := P.v.adicCompletion F
      let L := P.w.1.adicCompletion E
      letI := affinePointsTopologicalSpace T.toGrp (CommAlgCat.of F K)
      let A := {x | ∀ i, characterValuesAt F E K L T x (χ i) ≠ 1}
      let loc := fun H : FullPlace M => GaloisPoint.extend F (H.v.adicCompletion F) T.toGrp
      let atP := fun (H : FullPlace M) y => (t P ((t H).symm (Additive.ofMul (loc H y)))).toMul
      ∀ (e : affinePoints T.toGrp (CommAlgCat.of F K) → ℂ) (J : Type w) [Fintype J]
        (f : J → affinePoints T.toGrp (CommAlgCat.of F F) → ℂ),
        ContinuousOn e A → (∀ j, IsRetainedTerm F E T W χ (f j)) →
        (∀ x ∈ A, e x + e x⁻¹ = 0) →
        (∀ y, (∀ i, rationalCharacter F E T (χ i) y ≠ 1) →
          (∀ v : FinitePlace E, Outside V v → ∀ ψ,
            v.valuation E (rationalCharacter F E T ψ y : E) = 1) →
          e (loc P y) + e (atP Q y) + e (atP U y) + ∑ j, f j y = 0) →
        ∀ x ∈ A, e x = 0

end Langlands.Stabilization.Ordinary.Local
