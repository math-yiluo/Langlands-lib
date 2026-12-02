import Langlands.Geometry.Building.PositiveDepth.GeneralLinearStatement
import Langlands.Geometry.Building.PositiveDepth.GeneralLinear.QuotientCount
import Langlands.Geometry.Building.PositiveDepth.GeneralLinear.CentralizerDiagonal
import Langlands.Geometry.Building.PositiveDepth.GeneralLinear.AffineRootCount
import Langlands.Geometry.Building.PositiveDepth.GeneralLinear.BasedTransport
import Langlands.Geometry.Building.ValuationBuildingIsoGeometry
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof

/-!
# Proof of the positive-depth quotient formulas for `GL_N`

The theorem `generalLinearPositiveDepth` proves all five clauses of
`GeneralLinearPositiveDepthStatement` using the minimal congruent filtration of the split
torus `𝔾_m^N` at positive depth.

The maximal split torus of `P` is conjugate to the diagonal torus (`maximalSplitTorusConjugacy`);
transporting `P` along the inner automorphism (`ParahoricBuildingData.basedTransport`) gives
data `P'` with the diagonal torus, whose centralizer is a torus. At a point `x` with transported
point `x'` and root values `c_{kl}(x') = y_k - y_l`:

* conjugation followed by the matrix of a point maps `P_{x,r}` onto the depth group `M_r` for the
  weights `y` (`map_positiveDepthGroup_basedTransport`, `map_positiveDepthGroup_eq_depthGroup`,
  `centralizerDepthDiagonal`);
* the affine roots of `P` correspond to those of `P'` with the same values at their respective
  points. Each triple `(k, l, m)` with `k ≠ l` and `m ∈ ℤ` gives one affine root of value
  `y_k - y_l + m` (`transportedRoots_basedApartmentEquiv`, `affineRoot_apply_eq`,
  `card_affineRoots_Ico`);
* at a special point all `y_k - y_l` are integers (`isSpecialPoint_transportedRoots_iff`,
  `rootValue_isInt_of_isSpecialPoint`).

`positiveDepth_card_assembly` then gives the cardinalities.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme
open Langlands.Geometry.Building.GeneralLinearParahoric

namespace Langlands.Geometry.Building

open GeneralLinearPositiveDepth

/-- **Positive-depth quotients of `GL_N`.** All clauses of `GeneralLinearPositiveDepthStatement`. -/
theorem generalLinearPositiveDepth : GeneralLinearPositiveDepthStatement.{u} := by
  intro F _ _ _ _ N P _ q
  obtain ⟨g₀, e, he⟩ := (maximalSplitTorusConjugacy F _ P.isConnectedReductive).1
    P.S (diagonalSplitTorus F N) P.i (diagTorus F N) P.isMaximalSplitTorus
    (GeneralLinear.isMaximalSplitTorus_diagonalTorus F)
  let σ : P.S ≅ diagonalSplitTorus F N :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  let f := (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)).innerIso g₀
  have hσ : P.i ≫ f.hom = CommGroupScheme.groupHom σ.hom ≫ diagTorus F N := he
  have hT : IsTorus P.centralizer.Z := isTorus_centralizer_basedTransport P σ f hσ
  let φ : rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)) →*
      GL (Fin N) F := toMatrixGL.toMonoidHom.comp (rationalPoints.map f.hom)
  have hφ : Function.Injective φ :=
    toMatrixGL.injective.comp (DatumTransport.pointsEquiv f).injective
  let A := P.basedApartmentEquiv σ f hσ
  let A' : KPApartmentData (diagTorus F N) (localFieldOrder F) :=
    (P.basedTransport σ f hσ).apartment
  have hroots : AffineRootSystem.transportedRoots A P.affineRoots = A'.affineRoots :=
    P.toValuationBuildingData.transportedRoots_basedApartmentEquiv σ f hσ
  have key : ∀ x : P.Apartment, ∃ y : Fin N → ℝ,
      (∀ (r : ℝ≥0) (hr : 0 < (r : ℝ)), (P.positiveDepthGroup x r).map φ = depthGroup y hr) ∧
      (∀ ψ ∈ P.affineRoots, ∃ k l, k ≠ l ∧ ∃ m : ℤ, ψ x = y k - y l + m) ∧
      (∀ k l, k ≠ l → ∀ m : ℤ, ∃ ψ ∈ P.affineRoots, ψ x = y k - y l + m) ∧
      (∀ r s : ℝ, r ≤ s → {ψ | ψ ∈ P.affineRoots ∧ r ≤ ψ x ∧ ψ x < s}.ncard =
        ∑ k, ∑ l, if k = l then 0 else (⌈s - (y k - y l)⌉ - ⌈r - (y k - y l)⌉).toNat) ∧
      (AffineRootSystem.IsSpecialPoint P.affineRoots x →
        ∀ k l, k ≠ l → ∃ n : ℤ, y k - y l = n) := by
    intro x
    let x' : A'.Apartment := A x
    obtain ⟨y, hy⟩ := exists_rootValue_eq_sub A' x'
    have hval' : ∀ ψ : P.Apartment →ᵃ[ℝ] ℝ,
        AffineRootSystem.affineFunctionalTransport A ψ x' = ψ x := by
      intro ψ
      rw [AffineRootSystem.affineFunctionalTransport_apply]
      exact congrArg ψ (A.symm_apply_apply x)
    refine ⟨y, fun r hr => ?_, fun ψ hψ => ?_, fun k l hkl m => ?_, fun r s hrs => ?_,
      fun hx k l hkl => ?_⟩
    · rw [show φ = toMatrixGL.toMonoidHom.comp (rationalPoints.map f.hom) from rfl,
        ← Subgroup.map_map, map_positiveDepthGroup_basedTransport P σ f hσ hT x r]
      exact map_positiveDepthGroup_eq_depthGroup P σ f hσ x' hy hr
        (centralizerDepthDiagonal P σ f hσ hr)
    · have hψ' : AffineRootSystem.affineFunctionalTransport A ψ ∈ A'.affineRoots := by
        rw [← hroots]
        exact ⟨ψ, hψ, rfl⟩
      obtain ⟨k, l, hkl, m, hm⟩ := affineRoot_apply_eq A' hψ'
      refine ⟨k, l, hkl, m, ?_⟩
      calc ψ x = AffineRootSystem.affineFunctionalTransport A ψ x' := (hval' ψ).symm
        _ = rootValue A' x' k l + m := hm x'
        _ = y k - y l + m := by rw [hy]
    · have hmem : rootFunction A' k l m ∈ AffineRootSystem.transportedRoots A P.affineRoots := by
        rw [hroots]
        exact rootFunction_mem A' hkl m
      obtain ⟨ψ, hψ, hψe⟩ := hmem
      refine ⟨ψ, hψ, ?_⟩
      calc ψ x = AffineRootSystem.affineFunctionalTransport A ψ x' := (hval' ψ).symm
        _ = rootFunction A' k l m x' := by rw [hψe]; rfl
        _ = rootValue A' x' k l + m := rootFunction_apply A' hkl m x'
        _ = y k - y l + m := by rw [hy]
    · rw [← ncard_transportedRoots A P.affineRoots x (fun v => r ≤ v ∧ v < s), hroots]
      change {ψ | ψ ∈ A'.affineRoots ∧ r ≤ ψ x' ∧ ψ x' < s}.ncard = _
      refine (card_affineRoots_Ico A' x' r s).trans ?_
      simp only [hy]
    · have hx' : AffineRootSystem.IsSpecialPoint A'.affineRoots x' := by
        rw [← hroots]
        exact (AffineRootSystem.isSpecialPoint_transportedRoots_iff A P.affineRoots x).2 hx
      obtain ⟨n, hn⟩ := rootValue_isInt_of_isSpecialPoint A' x' hx' hkl
      exact ⟨n, by rw [← hy, hn]⟩
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x hx => ?_, fun x => ?_⟩ <;>
    obtain ⟨y, hH, hval, hex, hcount, hspec⟩ := key x
  · exact (positiveDepth_card_assembly φ hφ (P.positiveDepthGroup x)
      (P.positiveDepthGroupPlus x) (positiveDepthGroupPlus_eq_iSup P x) y hH P.affineRoots
      (fun ψ => ψ x) hval hex hcount).1
  · exact (positiveDepth_card_assembly φ hφ (P.positiveDepthGroup x)
      (P.positiveDepthGroupPlus x) (positiveDepthGroupPlus_eq_iSup P x) y hH P.affineRoots
      (fun ψ => ψ x) hval hex hcount).2.1
  · exact (positiveDepth_card_assembly φ hφ (P.positiveDepthGroup x)
      (P.positiveDepthGroupPlus x) (positiveDepthGroupPlus_eq_iSup P x) y hH P.affineRoots
      (fun ψ => ψ x) hval hex hcount).2.2.1
  · exact (positiveDepth_card_assembly φ hφ (P.positiveDepthGroup x)
      (P.positiveDepthGroupPlus x) (positiveDepthGroupPlus_eq_iSup P x) y hH P.affineRoots
      (fun ψ => ψ x) hval hex hcount).2.2.2.1 (hspec hx)
  · exact (positiveDepth_card_assembly φ hφ (P.positiveDepthGroup x)
      (P.positiveDepthGroupPlus x) (positiveDepthGroupPlus_eq_iSup P x) y hH P.affineRoots
      (fun ψ => ψ x) hval hex hcount).2.2.2.2

end Langlands.Geometry.Building
