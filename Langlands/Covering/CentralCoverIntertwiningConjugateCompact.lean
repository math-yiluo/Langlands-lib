import Langlands.Covering.CentralCoverEisensteinSeries
import Langlands.Global.AdelicEisensteinConjugateCompactProof

/-! # Conjugating the Iwasawa compact in a covering intertwining operator -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

set_option autoImplicit false

variable {F : Type u} [Field F] [NumberField F]
  {G P Q U V M M' : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} {q : Q ⟶ G} [IsClosedImmersion p.hom.hom.left]
  [IsClosedImmersion q.hom.hom.left] {K : Subgroup (AdelicGroupPoints F G)}
  (hP : IsIwasawaCompact p K) (hQ : IsIwasawaCompact q K)
  {E : Type v} [Group E] (π : E →* AdelicGroupPoints F G)
  (σ : rationalSubgroup F G →* E)
  (iU : U ⟶ P) (l : M ⟶ P) (iV : V ⟶ Q)
  [IsClosedImmersion (iV ≫ q).hom.hom.left]
  (jV : parabolicUnipotentImage F q iV →* E) (c : M' ⟶ M) (pr : Q ⟶ M')
  (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)

/-- In the compact conjugated by \(\pi(b)^{-1}\), the original operator is recovered
from the right translated input and output by two height factors. -/
def CoverIntertwiningConjugateCompactStatement : Prop :=
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := ‹IsAffine P.X.left›;
  ∀ (b : E) (φ : E → ℂ) (lam : ComplexCharacterParameter F P) (e : E),
    let hP' := hP.conjInv (π b)
    let hQ' := hQ.conjInv (π b)
    intertwiningOperator hP hQ π σ iU l iV jV c pr w φ lam e =
      hP'.heightPower (-lam) (π b) * hQ'.heightPower (weylParameter l c pr lam) (π b) *
        intertwiningOperator hP' hQ' π σ iU l iV jV c pr w (fun x => φ (x * b⁻¹)) lam (e * b)

theorem coverIntertwiningConjugateCompact :
    CoverIntertwiningConjugateCompactStatement hP hQ π σ iU l iV jV c pr w := by
  intro b φ lam e hP' hQ'
  let j := jV.comp (Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q iV))
  have hI :
      intertwiningIntegral hP' π σ iU (iV ≫ q) j w (fun x => φ (x * b⁻¹)) lam (e * b) =
        hP'.heightPower lam (π b) * intertwiningIntegral hP π σ iU (iV ≫ q) j w φ lam e := by
    unfold intertwiningIntegral
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [intertwiningIntegrand, ← mul_assoc, parameterTwist, mul_inv_cancel_right]
    rw [map_mul, hP.heightPower_mul_conjInv (π b) hP']
    ring
  unfold intertwiningOperator
  change _ = _ * (_ * intertwiningIntegral hP' π σ iU (iV ≫ q) j w _ _ _)
  rw [hI, map_mul, hQ.heightPower_mul_conjInv (π b) hQ']
  simp only [IsIwasawaCompact.heightPower, map_neg, LinearMap.neg_apply, Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]
  rfl

end Langlands.Covering.CentralCover
