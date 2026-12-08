import Langlands.Covering.CentralCoverGeometricUnfolding
import Langlands.Global.AdelicIntertwiningClosedQuotient

/-! # Closed-quotient change of variables on a covering

Lifts of the closed unipotent stabilizer are compatible with Weyl conjugation.
Consequently the covering integrand descends to the same closed quotient as
the linear integrand, and its change of variables has the same Haar factor. -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory MeasureTheory.Measure Set Topology
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.QuotientIntegration
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

/-- Change of variables on the closed stabilizer quotient for a covering
intertwining integrand. The same change preserves integrability. -/
def CoverIntertwiningIntegralConjugationStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P U V : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine V.X.left]
    (p : P ⟶ G) (iU : U ⟶ P) (j : V ⟶ G) [IsClosedImmersion j.hom.hom.left]
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    (hi : IsClosedSubgroup (iU ≫ p)), LocallyOfFiniteType U.X.hom → IsUnipotent U →
    ∀ (hVs : Smooth V.X.hom), ConnectedSpace V.X.left → ∀ (hVu : IsUnipotent V),
    haveI : Smooth V.X.hom := hVs
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
    let Ua := parabolicUnipotentImage F p iU
    let Va := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)
    let S := intertwiningAdelicStabilizer p iU j w
    let hV := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
    let hS := (intertwiningStabilizer p iU j w
      (inferInstance : IsClosedImmersion j.hom.hom.left) hi hVu).1
    haveI : LocallyCompactSpace Va := hV.locallyCompactSpace
    haveI : LocallyCompactSpace S := hS.locallyCompactSpace
    ∀ (jU : Ua →* E) (jV : Va →* E),
      (∀ x, π (jU x) = x.val) → IsUnipotentLift π σ Va jV →
    ∀ (Φ : E → ℂ), Continuous Φ → (∀ n : Ua, ∀ e : E, Φ (jU n * e) = Φ e) →
    ∀ (a : E) (α : Va ≃ₜ* Va) (hα : ∀ x : Va, α x ∈ S ↔ x ∈ S),
      (∀ x : Va, (α x).val = π a * x.val * (π a)⁻¹) →
    ∀ e : E,
      let Γ := intertwiningRationalSubgroup F p iU j (innerAdelicPoint F G w)
      let measure := intertwiningMeasure F p iU j (innerAdelicPoint F G w)
      let wi := σ (rationalInnerPoint F G w)
      let lhs := fun q : LeftCosetSpace Γ => Φ (wi⁻¹ * jV (Quotient.out q) * (a * e))
      let rhs := fun q : LeftCosetSpace Γ => Φ (wi⁻¹ * a * jV (Quotient.out q) * e)
      (∫ q, lhs q ∂measure) =
        (((mulEquivHaarChar α / mulEquivHaarChar (subgroupAutomorphism S α hα) : ℝ≥0) : ℝ) : ℂ) *
          (∫ q, rhs q ∂measure) ∧
      (Integrable lhs measure ↔ Integrable rhs measure)

theorem coverIntertwiningIntegralConjugation : CoverIntertwiningIntegralConjugationStatement.{u, v} := by
  intro F _ _ G P U V _ _ _ p iU j _ w hi hUs hUu hVs hVc hVu E _ _ _ π σ hπ hσ
    Ua Va S hV hS jU jV hjU hjV Φ hΦ hΦU a α hα hαact e Γ measure wi lhs rhs
  let : IsClosedImmersion (iU ≫ p).hom.hom.left := hi
  let : IsAffine U.X.left := isAffine_of_isAffineHom (iU ≫ p).hom.hom.left
  let : LocallyOfFiniteType U.X.hom := hUs
  let : Smooth V.X.hom := hVs
  have : IsAffineHom V.X.hom := isAffineHom_of_isAffine _
  have : LocallyCompactSpace Va := hV.locallyCompactSpace
  have : LocallyCompactSpace S := hS.locallyCompactSpace
  have hstab (z : S) (y : E) : Φ (wi⁻¹ * jV z.val * y) = Φ (wi⁻¹ * y) := by
    let wA := innerAdelicPoint F G w
    let u : Ua := ⟨wA⁻¹ * z.val.val * wA,
      (mem_intertwiningAdelicStabilizer_iff p iU j w z.val).mp z.property⟩
    have hu : wA * u.val * wA⁻¹ = z.val.val := by dsimp only [u]; group
    have heq : wi * jU u * wi⁻¹ = jV z.val :=
      unipotentLift_conj_eq_on_intersection hπ (iU ≫ p) hUu j w
        (inferInstance : IsClosedImmersion j.hom.hom.left) (hσ (rationalInnerPoint F G w))
        hjU hjV.lift u z.val hu
    rw [← heq, show wi⁻¹ * (wi * jU u * wi⁻¹) * y = jU u * (wi⁻¹ * y) by group, hΦU]
  have hαE (n : Va) : a * jV n * a⁻¹ = jV (α n) := by
    have hc (z : (AdelicGroupPoints.map F V G j).toMonoidHom.range) :
        (MulAut.conj (π a)).toMonoidHom z.val ∈ Va := by
      change π a * z.val * (π a)⁻¹ ∈ Va
      rw [← hαact z]
      exact (α z).property
    have heq := coverUnipotentConjugation F G V j hVu inferInstance E π hπ Va jV jV
      hjV.lift hjV.lift a hc n
    refine heq.trans (congrArg jV (Subtype.ext ?_))
    exact (hαact n).symm
  let Lfun (n : Va) := Φ (wi⁻¹ * jV n * (a * e))
  let Rfun (n : Va) := Φ (wi⁻¹ * a * jV n * e)
  have hComp (x : Va) : Lfun x = Rfun (α.symm x) := by
    have hm := hαE (α.symm x)
    rw [α.apply_symm_apply] at hm
    have hmove : jV x * a = a * jV (α.symm x) := (eq_mul_of_mul_inv_eq hm).symm
    dsimp only [Lfun, Rfun]
    rw [← mul_assoc, mul_assoc (wi⁻¹), hmove, ← mul_assoc (wi⁻¹)]
  have hInvL (z : S) (x : Va) : Lfun (z.val * x) = Lfun x := by
    simpa only [Lfun, map_mul, mul_assoc] using hstab z (jV x * (a * e))
  have hInvR (z : S) (x : Va) : Rfun (z.val * x) = Rfun x := by
    let z' : S := ⟨α z.val, (hα _).mpr z.property⟩
    have hmove : a * jV z.val = jV z'.val * a := eq_mul_of_mul_inv_eq (hαE z.val)
    dsimp only [Rfun]
    rw [map_mul, show wi⁻¹ * a * (jV z.val * jV x) * e =
      wi⁻¹ * (a * jV z.val) * (jV x * e) by group, hmove]
    simpa only [mul_assoc] using hstab z' (a * (jV x * e))
  let L := LeftCosetSpace.lift S Lfun hInvL
  let R := LeftCosetSpace.lift S Rfun hInvR
  have : PolishSpace Va := hV.polishSpace
  have : BorelSpace (LeftCosetSpace S) := by
    have : T2Space (LeftCosetSpace S) := leftQuotient_t2Space S hS
    have : SecondCountableTopology (LeftCosetSpace S) :=
      (leftQuotient_isOpenQuotientMap S).secondCountableTopology
    exact LeftCosetSpace.quotient_borelSpace S
  have hLc : Continuous L := LeftCosetSpace.continuous_lift S Lfun hInvL
    (hΦ.comp ((continuous_const.mul hjV.continuous).mul continuous_const))
  have hRc : Continuous R := LeftCosetSpace.continuous_lift S Rfun hInvR
    (hΦ.comp ((continuous_const.mul hjV.continuous).mul continuous_const))
  obtain ⟨ν, hν, hScale⟩ := intertwiningClosedQuotient p iU j w hi hVs hVc hVu
  let proj := LeftCosetSpace.projectionOfLE (intertwiningRationalSubgroup_le_adelicStabilizer p iU j w)
  have hL (q : LeftCosetSpace Γ) : L (proj q) = lhs q :=
    congrArg (L ∘ proj) (Quotient.out_eq q).symm
  have hR (q : LeftCosetSpace Γ) : R (proj q) = rhs q :=
    congrArg (R ∘ proj) (Quotient.out_eq q).symm
  let beta := quotientAutomorphism S α hα
  have hLC (q : LeftCosetSpace S) : L q = R (beta.symm q) := by
    obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective S q
    exact hComp x
  have hLR (q : LeftCosetSpace S) : L (beta q) = R q := by
    rw [hLC, beta.symm_apply_apply]
  have hMap (T : LeftCosetSpace S → ℂ) (hT : Continuous T) :
      (∫ q, T (proj q) ∂measure) = ∫ q, T q ∂ν := by
    rw [← hν.map_eq]
    exact (integral_map hν.measurable.aemeasurable hT.aestronglyMeasurable).symm
  refine ⟨?_, ?_⟩
  · rw [← funext hL, ← funext hR]
    rw [hMap L hLc, hMap R hRc]
    simp_rw [hLC]
    exact (hScale α hα).2 R
  · rw [← funext hL, ← funext hR]
    have hMapInt (T : LeftCosetSpace S → ℂ) (hT : Continuous T) :
        Integrable (fun q => T (proj q)) measure ↔ Integrable T ν := by
      rw [← hν.map_eq]
      exact (integrable_map_measure hT.aestronglyMeasurable hν.measurable.aemeasurable).symm
    rw [hMapInt L hLc, hMapInt R hRc]
    have hMapL : Integrable L (Measure.map beta ν) ↔ Integrable (fun q => L (beta q)) ν :=
      integrable_map_measure hLc.aestronglyMeasurable beta.continuous.measurable.aemeasurable
    have hpos : mulEquivHaarChar (subgroupAutomorphism S α hα) / mulEquivHaarChar α ≠ 0 :=
      div_ne_zero (mulEquivHaarChar_pos _).ne' (mulEquivHaarChar_pos _).ne'
    rw [show Measure.map beta ν = _ from (hScale α hα).1,
      integrable_smul_measure (ENNReal.coe_ne_zero.mpr hpos) ENNReal.coe_ne_top] at hMapL
    simpa only [hLR] using hMapL

end Langlands.Covering.CentralCover
