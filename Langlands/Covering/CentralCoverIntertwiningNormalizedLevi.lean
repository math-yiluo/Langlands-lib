import Langlands.Covering.CentralCoverIntertwiningClosedQuotient
import Langlands.Global.AdelicIntertwiningLeviRestriction
import Langlands.Global.AdelicIntertwiningStabilizerModulusProof

/-! The normalized Levi restriction formula for covering intertwining operators. -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints QuotientIntegration
open Langlands.Global.EisensteinConstantTerm (conjAdelic conjAdelic_coe)
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine Q.X.left] [LocallyOfFiniteType Q.X.hom] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
  {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left] (iV : V ⟶ Q) (l' : M' ⟶ Q)
  [IsClosedImmersion (iV ≫ q).hom.hom.left] (π' : Q ⟶ M')
  (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K) (hK' : IsIwasawaCompact q K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E} (jV : parabolicUnipotentImage F q iV →* E)
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  (hjU : IsUnipotentLift π σ _ jU) (hjV : IsUnipotentLift π σ _ jV)

local notation "Vₐ" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))
local notation "Γ" => intertwiningRationalSubgroup F p iU (iV ≫ q) (innerAdelicPoint F G w)
local notation "ν" => intertwiningMeasure F p iU (iV ≫ q) (innerAdelicPoint F G w)
local notation "wi" => σ (rationalInnerPoint F G w)

/-- The normalized target restriction through a lift of a Levi point equals the integral
of the normalized inducing restriction through its Weyl-conjugate lift. The integral of
the norm of the restricted integrand has the corresponding product of norm factors. -/
def CoverIntertwiningNormalizedLeviStatement : Prop :=
  have := ‹IsTopologicalGroup E›;
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := hπ
  have := hσ
  have := hjU
  have := hjV
  IsConnectedReductive G → IsParabolicSubgroup p → LeviSubgroup.IsGeometricUnipotentRadical iU →
  IsRationalLeviSubgroup l → IsParabolicSubgroup q → LeviSubgroup.IsGeometricUnipotentRadical iV →
  IsRationalLeviSubgroup l' → IsWeylConjugation p l q l' w c → l' ≫ π' = 𝟙 M' →
  ∀ (φ : E → ℂ), Continuous φ → (∀ n : parabolicUnipotentImage F p iU, ∀ e, φ (jU n * e) = φ e) →
  ∀ (lam : ComplexCharacterParameter F P) (m : AdelicGroupPoints F M') (b : E),
    π b = map F Q G q (map F M' Q l' m) → ∀ e : E,
    let lift := jV.comp (Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q iV))
    let mP := map F M' P (c ≫ l) m
    let mQ := map F M' Q l' m
    let pQ := parameterPower F Q (-halfModulusParameter F Q) mQ
    let pP := parameterPower F P (-halfModulusParameter F P) mP
    let restr (x : LeftCosetSpace Γ) :=
      let y := wi⁻¹ * lift (Quotient.out x) * e
      (pP * φ (wi⁻¹ * b * wi * y)) * hK.heightPower lam (π y)
    let src := intertwiningIntegrand hK π σ iU (iV ≫ q) lift w φ lam (b * e)
    pQ * intertwiningOperator hK hK' π σ iU l iV jV c π' w φ lam (b * e) =
      hK'.heightPower (-weylParameter l c π' lam) (π e) * (∫ x, restr x ∂ν) ∧
    (Integrable src ν ↔ Integrable restr ν) ∧
    (∫ x, ‖restr x‖ ∂ν) = ‖pQ / parameterPower F P lam mP‖ * (∫ x, ‖src x‖ ∂ν)

set_option maxHeartbeats 2600000 in
theorem coverIntertwiningNormalizedLevi :
    CoverIntertwiningNormalizedLeviStatement iU l iV l' π' w c hK hK' jV hπ hσ hjU hjV := by
  intro hG hp hU hl hq hV hl' hw hproj φ hφc hφU lam m b hb e lift mP mQ pQ pP restr src
  let j := iV ≫ q
  let hi : IsClosedSubgroup (iU ≫ p) := hU.1.isClosedSubgroup.comp
    (inferInstance : IsClosedImmersion p.hom.hom.left)
  let hj : IsClosedSubgroup j := inferInstanceAs (IsClosedImmersion (iV ≫ q).hom.hom.left)
  let : LocallyOfFiniteType V.X.hom := IsClosedSubgroup.locallyOfFiniteType (j := j) hj
  let : IsAffineHom V.X.hom := isAffineHom_of_isAffine _
  let incl := Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q iV)
  have hlift : IsUnipotentLift π σ Vₐ lift :=
    ⟨hjV.continuous.comp (continuous_subtype_val.subtype_mk _), fun x => hjV.lift (incl x),
      fun x hx => hjV.rational (incl x) hx⟩
  let α := conjAdelic q iV hV.1.isNormal mQ
  have hα := conjAdelic_mem_intertwiningAdelicStabilizer_iff iU iV hw hU.1.isNormal hV.1.isNormal m
  have hαact (n : Vₐ) : (α n).val = π b * n.val * (π b)⁻¹ := by
    rw [hb]
    rfl
  let Φ := parameterTwist hK π φ lam
  have hΦc : Continuous Φ := hφc.mul ((hK.continuous_heightPower lam).comp hπ.isCoveringMap.continuous)
  have hΦU (n : parabolicUnipotentImage F p iU) (y : E) : Φ (jU n * y) = Φ y := by
    simp only [Φ, parameterTwist, map_mul, hjU.lift n, hφU]
    obtain ⟨z, hz⟩ := n.property
    change map F U G (iU ≫ p) z = n.val at hz
    rw [← hz, hK.heightPower_unipotent_mul hU.1.isUnipotent]
  have hUs : LocallyOfFiniteType U.X.hom := by let := hU.1.smooth; infer_instance
  let : LocallyCompactSpace Vₐ := (AdelicSubgroupPoints.isClosed_adelicPoints_range F G j).locallyCompactSpace
  let S := intertwiningAdelicStabilizer p iU j w
  let : LocallyCompactSpace S := (intertwiningStabilizer p iU j w hj hi hV.1.isUnipotent).1.locallyCompactSpace
  let κ : ℂ := (((mulEquivHaarChar α / mulEquivHaarChar (subgroupAutomorphism S α hα) : ℝ≥0) : ℝ) : ℂ)
  have hκ : κ = parameterPower F Q (halfModulusParameter F Q) mQ * pP :=
    intertwiningStabilizerModulus F G P M U Q M' V p iU l q iV l' w c hG hp hU hl hq hV hl' hw hi
      hV.1.isUnipotent hU.1.isNormal hV.1.isNormal m
  have hchg (f : E → ℂ) (hf : Continuous f)
      (hfU : ∀ n : parabolicUnipotentImage F p iU, ∀ y, f (jU n * y) = f y) :=
    coverIntertwiningIntegralConjugation F G P U V p iU j w hi hUs hU.1.isUnipotent
      hV.1.smooth hV.1.connectedSpace hV.1.isUnipotent E π σ hπ hσ jU lift hjU.lift hlift
      f hf hfU b α hα hαact e
  obtain ⟨hInt, hIff⟩ := hchg Φ hΦc hΦU
  let qchar := parameterPower F Q (halfModulusParameter F Q) mQ
  let Pchar := parameterPower F P lam mP
  have hPchar : Pchar ≠ 0 := parameterPower_ne_zero _ _
  have hpQ : pQ ≠ 0 := parameterPower_ne_zero _ _
  have hpP : pP ≠ 0 := parameterPower_ne_zero _ _
  have hqc : pQ * qchar = 1 := by
    rw [show pQ = qchar⁻¹ from parameterPower_neg (halfModulusParameter F Q) mQ,
      inv_mul_cancel₀ (parameterPower_ne_zero _ _)]
  have hscale : pQ * κ = pP := by rw [hκ, ← mul_assoc, hqc, one_mul]
  have hπconj : π (wi⁻¹ * b * wi) = map F P G p mP := by
    simp only [map_mul, map_inv, hσ (rationalInnerPoint F G w), hb, mP, map_comp_eq_map_map]
    exact (hw.adelic_comp_eq m).symm
  have hmove (x : LeftCosetSpace Γ) : Φ (wi⁻¹ * b * lift (Quotient.out x) * e) =
      (Pchar / pP) * restr x := by
    let y := wi⁻¹ * lift (Quotient.out x) * e
    have he : wi⁻¹ * b * lift (Quotient.out x) * e = (wi⁻¹ * b * wi) * y := by dsimp only [y]; group
    rw [he]
    change φ ((wi⁻¹ * b * wi) * y) * hK.heightPower lam (π ((wi⁻¹ * b * wi) * y)) =
      (Pchar / pP) * ((pP * φ ((wi⁻¹ * b * wi) * y)) * hK.heightPower lam (π y))
    rw [map_mul, hπconj, hK.heightPower_map_mul]
    change _ * (Pchar * _) = _
    field_simp
  have hWneg : parameterPower F Q (-weylParameter l c π' lam) mQ = Pchar⁻¹ := by
    rw [← map_neg, weylParameter_power, parameterPower_neg]
    congr 1
    dsimp only [mQ, mP]
    rw [← map_comp_apply_of_hom, ← Category.assoc l' π', hproj, Category.id_comp]
  change (∫ x, src x ∂ν) = κ * (∫ x, Φ (wi⁻¹ * b * lift (Quotient.out x) * e) ∂ν) at hInt
  rw [funext hmove, integral_const_mul] at hInt
  refine ⟨?_, ?_, ?_⟩
  · change pQ * (hK'.heightPower (-weylParameter l c π' lam) (π (b * e)) * (∫ x, src x ∂ν)) = _
    rw [map_mul, hb, hK'.heightPower_map_mul, hWneg, hInt]
    calc
      _ = (pQ * κ) * (Pchar⁻¹ * (Pchar / pP)) *
          (hK'.heightPower (-weylParameter l c π' lam) (π e) * (∫ x, restr x ∂ν)) := by ring
      _ = _ := by rw [hscale]; field_simp
  · change Integrable src ν ↔ Integrable (fun x => Φ (wi⁻¹ * b * lift (Quotient.out x) * e)) ν at hIff
    rw [funext hmove] at hIff
    exact hIff.trans (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (div_ne_zero hPchar hpP)) _)
  · have hnormC : Continuous (fun y => (‖Φ y‖ : ℂ)) := Complex.continuous_ofReal.comp hΦc.norm
    have hnormU (n : parabolicUnipotentImage F p iU) (y : E) :
        (‖Φ (jU n * y)‖ : ℂ) = (‖Φ y‖ : ℂ) := by rw [hΦU]
    have hnorm := (hchg _ hnormC hnormU).1
    change (∫ x, (‖src x‖ : ℂ) ∂ν) =
      κ * (∫ x, (‖Φ (wi⁻¹ * b * lift (Quotient.out x) * e)‖ : ℂ) ∂ν) at hnorm
    simp_rw [hmove, norm_mul, Complex.ofReal_mul, integral_const_mul, integral_complex_ofReal] at hnorm
    have he : (∫ x, (‖src x‖ : ℝ) ∂ν) =
        ‖κ‖ * (‖Pchar / pP‖ * (∫ x, ‖restr x‖ ∂ν)) := by
      have he := congrArg norm hnorm
      have hSrc : 0 ≤ ∫ x, ‖src x‖ ∂ν := integral_nonneg fun _ => norm_nonneg _
      have hRestr : 0 ≤ ∫ x, ‖restr x‖ ∂ν := integral_nonneg fun _ => norm_nonneg _
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (Pchar / pP)),
        abs_of_nonneg hSrc, abs_of_nonneg hRestr] using he
    change (∫ x, ‖restr x‖ ∂ν) = ‖pQ / Pchar‖ * (∫ x, ‖src x‖ ∂ν)
    rw [he, ← mul_assoc, ← mul_assoc]
    rw [← norm_mul, ← norm_mul]
    have hid : pQ / Pchar * κ * (Pchar / pP) = 1 := by
      calc
        _ = (pQ * κ) * (Pchar / pP) / Pchar := by ring
        _ = _ := by rw [hscale]; field_simp
    rw [hid, norm_one, one_mul]

end Langlands.Covering.CentralCover
