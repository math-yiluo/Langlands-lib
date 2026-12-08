import Langlands.Covering.CentralCoverIntertwiningClosedQuotient
import Langlands.Global.AdelicEisensteinCentralCovariance
import Langlands.Global.AdelicIntertwiningHaarOffset

/-! # Levi translation of covering intertwining integrals

Moving a lifted Levi translate through the quotient integral contributes the
Haar character ratio and the source height character. -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.QuotientIntegration
open Langlands.Global.EisensteinConstantTerm (conjAdelic conjAdelic_coe)
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

/-- Translating the argument by a power of a lifted target Levi point
translates the input by the Weyl-conjugate lift. The scalar is the
corresponding power of the Haar ratio times the source height character. -/
def CoverIntertwiningLeviTranslationStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] [IsAffine V.X.left] [IsAffine M'.X.left]
    [LocallyOfFiniteType M'.X.hom]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (q : Q ⟶ G) (iV : V ⟶ Q) [IsClosedImmersion (iV ≫ q).hom.hom.left] (l' : M' ⟶ Q)
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M),
    IsWeylConjugation p l q l' w c →
    LeviSubgroup.IsGeometricUnipotentRadical iU → LeviSubgroup.IsGeometricUnipotentRadical iV →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
    let Ua := parabolicUnipotentImage F p iU
    let Va := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))
    ∀ (jU : Ua →* E) (jV : Va →* E), IsUnipotentLift π σ Ua jU → IsUnipotentLift π σ Va jV →
    ∀ (m : AdelicGroupPoints F M') (b : E),
      π b = map F Q G q (map F M' Q l' m) →
    ∃ κ : ℂ, κ ≠ 0 ∧
      ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) (φ : E → ℂ),
        Continuous φ → (∀ n : Ua, ∀ e : E, φ (jU n * e) = φ e) →
      ∀ (lam : ComplexCharacterParameter F P) (k : ℕ) (e : E),
      let x := map F M P l (map F M' M c m)
      let wi := σ (rationalInnerPoint F G w)
      let shifted := fun y => φ ((wi⁻¹ * b * wi) ^ k * y)
      let measure := intertwiningMeasure F p iU (iV ≫ q) (innerAdelicPoint F G w)
      intertwiningIntegral hK π σ iU (iV ≫ q) jV w φ lam (b ^ k * e) =
        (κ * parameterPower F P lam x) ^ k *
          intertwiningIntegral hK π σ iU (iV ≫ q) jV w shifted lam e ∧
      (Integrable (intertwiningIntegrand hK π σ iU (iV ≫ q) jV w φ lam (b ^ k * e)) measure ↔
        Integrable (intertwiningIntegrand hK π σ iU (iV ≫ q) jV w shifted lam e) measure)

theorem coverIntertwiningLeviTranslation : CoverIntertwiningLeviTranslationStatement.{u, v} := by
  intro F _ _ G P M U Q M' V _ _ _ _ _ _ p _ iU l q iV _ l' w c hw hU hV E _ _ _ π σ hπ hσ
    Ua Va jU jV hjU hjV m b hb
  have hi : IsClosedSubgroup (iU ≫ p) :=
    hU.1.isClosedSubgroup.comp (inferInstance : IsClosedImmersion p.hom.hom.left)
  let j := iV ≫ q
  let S := intertwiningAdelicStabilizer p iU j w
  have hVclosed : IsClosed (Va : Set (AdelicGroupPoints F G)) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let : Smooth V.X.hom := hV.1.smooth
  have hS : IsClosed (S : Set Va) :=
    (intertwiningStabilizer p iU j w (inferInstance : IsClosedImmersion j.hom.hom.left)
      hi hV.1.isUnipotent).1
  have : LocallyCompactSpace Va := hVclosed.locallyCompactSpace
  have : LocallyCompactSpace S := hS.locallyCompactSpace
  let τ := AdelicGroupPoints.map F M' Q l'
  let α (y : AdelicGroupPoints F M') := conjAdelic q iV hV.1.isNormal (τ y)
  have hα (y : AdelicGroupPoints F M') (n : Va) : α y n ∈ S ↔ n ∈ S :=
    conjAdelic_mem_intertwiningAdelicStabilizer_iff iU iV hw hU.1.isNormal hV.1.isNormal y n
  let αS (y : AdelicGroupPoints F M') := subgroupAutomorphism S (α y) (hα y)
  obtain ⟨hαmul, hαSmul, hαone, hαSone, -, -⟩ :=
    intertwiningConjugationFamily (p := p) (q := q) (w := w) iU iV hV.1.isNormal
      τ hα hVclosed hS
  change ∀ y z, α (y * z) = (α z).trans (α y) at hαmul
  change ∀ y z, αS (y * z) = (αS z).trans (αS y) at hαSmul
  change α 1 = ContinuousMulEquiv.refl Va at hαone
  change αS 1 = ContinuousMulEquiv.refl S at hαSone
  let κ (y : AdelicGroupPoints F M') : ℂ :=
    (((mulEquivHaarChar (α y) / mulEquivHaarChar (αS y) : ℝ≥0) : ℝ) : ℂ)
  have hκmul (y z : AdelicGroupPoints F M') : κ (y * z) = κ y * κ z := by
    simp only [κ, hαmul, hαSmul, mulEquivHaarChar_trans]
    push_cast
    field_simp
  have hκone : κ 1 = 1 := by
    simp only [κ, hαone, hαSone, mulEquivHaarChar_refl]
    simp
    exact mulEquivHaarChar_refl (G := Va)
  have hκpow (k : ℕ) : κ (m ^ k) = κ m ^ k := by
    induction k with
    | zero => simp [hκone]
    | succ k ih => rw [pow_succ, hκmul, ih, pow_succ]
  have hκne : κ m ≠ 0 := by
    simp only [κ]
    exact_mod_cast (div_pos (mulEquivHaarChar_pos (α m)) (mulEquivHaarChar_pos (αS m))).ne'
  refine ⟨κ m, hκne, fun K hK φ hφc hφU lam k e => ?_⟩
  intro x wi shifted measure
  let Φ := parameterTwist hK π φ lam
  have hΦc : Continuous Φ :=
    hφc.mul ((hK.continuous_heightPower lam).comp hπ.isCoveringMap.continuous)
  have hΦU (n : Ua) (y : E) : Φ (jU n * y) = Φ y := by
    simp only [Φ, parameterTwist, map_mul, hjU.lift n, hφU]
    obtain ⟨z, hz⟩ := n.property
    change map F U G (iU ≫ p) z = n.val at hz
    rw [← hz, hK.heightPower_unipotent_mul hU.1.isUnipotent]
  have hact (n : Va) : (α (m ^ k) n).val = π (b ^ k) * n.val * (π (b ^ k))⁻¹ := by
    rw [conjAdelic_coe, map_pow π, hb]
    simp only [τ, map_pow]
  have hUs : LocallyOfFiniteType U.X.hom := by let := hU.1.smooth; infer_instance
  obtain ⟨hInt, hIff⟩ := coverIntertwiningIntegralConjugation F G P U V p iU j w hi hUs
    hU.1.isUnipotent hV.1.smooth hV.1.connectedSpace hV.1.isUnipotent E π σ hπ hσ
    jU jV hjU.lift hjV Φ hΦc hΦU (b ^ k) (α (m ^ k)) (hα (m ^ k)) hact e
  have hxπ : π (wi⁻¹ * b * wi) = map F P G p x := by
    simp only [map_mul, map_inv, wi, hσ (rationalInnerPoint F G w), hb, x]
    exact (hw.adelic_comp_eq m).symm
  have hpow : (wi⁻¹ * b * wi) ^ k = wi⁻¹ * b ^ k * wi := by
    have h := ((MulAut.conj wi⁻¹).toMonoidHom).map_pow b k
    change wi⁻¹ * b ^ k * (wi⁻¹)⁻¹ = (wi⁻¹ * b * (wi⁻¹)⁻¹) ^ k at h
    simpa only [inv_inv] using h.symm
  have hpp : parameterPower F P lam (x ^ k) = parameterPower F P lam x ^ k := by
    rw [← parameterCharacter_apply, map_pow, Units.val_pow_eq_pow_val, parameterCharacter_apply]
  have hmove (q : LeftCosetSpace (intertwiningRationalSubgroup F p iU j (innerAdelicPoint F G w))) :
      Φ (wi⁻¹ * b ^ k * jV (Quotient.out q) * e) =
        parameterPower F P lam x ^ k * intertwiningIntegrand hK π σ iU j jV w shifted lam e q := by
    let y := wi⁻¹ * jV (Quotient.out q) * e
    have heq : wi⁻¹ * b ^ k * jV (Quotient.out q) * e = (wi⁻¹ * b * wi) ^ k * y := by
      rw [hpow]
      dsimp only [y]
      group
    change Φ (wi⁻¹ * b ^ k * jV (Quotient.out q) * e) =
      parameterPower F P lam x ^ k * (φ ((wi⁻¹ * b * wi) ^ k * y) * hK.heightPower lam (π y))
    rw [heq]
    dsimp only [Φ, parameterTwist]
    rw [map_mul, map_pow π, hxπ, ← map_pow (map F P G p), hK.heightPower_map_mul, hpp]
    ring
  change (∫ q, Φ (wi⁻¹ * jV (Quotient.out q) * (b ^ k * e)) ∂measure) =
      (κ m * parameterPower F P lam x) ^ k *
        (∫ q, intertwiningIntegrand hK π σ iU j jV w shifted lam e q ∂measure) ∧
    (Integrable (fun q => Φ (wi⁻¹ * jV (Quotient.out q) * (b ^ k * e))) measure ↔ _)
  have hI : (∫ q, Φ (wi⁻¹ * jV (Quotient.out q) * (b ^ k * e)) ∂measure) =
      κ (m ^ k) * (∫ q, Φ (wi⁻¹ * b ^ k * jV (Quotient.out q) * e) ∂measure) := hInt
  change Integrable (fun q => Φ (wi⁻¹ * jV (Quotient.out q) * (b ^ k * e))) measure ↔
    Integrable (fun q => Φ (wi⁻¹ * b ^ k * jV (Quotient.out q) * e)) measure at hIff
  rw [hI, hIff, funext hmove]
  constructor
  · rw [integral_const_mul, hκpow, mul_pow, mul_assoc]
  · exact integrable_const_mul_iff
      (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (Complex.exp_ne_zero _))) _

end Langlands.Covering.CentralCover
