import Langlands.Shimura.Unitary.KottwitzRegularCommutantDescent
import Langlands.Shimura.Unitary.KottwitzRegularOrbitalHaar
import Langlands.Shimura.Unitary.UnitaryChartCentralizerConj

/-! # Geometric transport of regular twisted centralizer tangents -/

noncomputable section

open NumberField
open Langlands.BaseChange Langlands.Global
open Langlands.Shimura.AlgebraInvolution (changeCoefficients changeCoefficients_comp
  changeCoefficients_tmul changeCoefficients_injective changeCoefficients_involution
  changeCoefficients_scalar changeCoefficients_eq_rTensor pointsMap_apply_apply)
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzDual KottwitzUnramified Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.UnitaryFundamentalLemma (unitConjugation_mul_apply
  unitConjugation_eq_self_iff commute_unitConjugation_iff)

variable {E : Type u} {K : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E] [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A]
  [Algebra E A] [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [IsScalarTower ℚ K A]
  {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
  {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
  {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
  (D : TestDatum.{u, v, w, uU} c θ nfun j)

set_option hygiene false in
local notation "Fp" => BaseField p
set_option hygiene false in
local notation "L" => D.extension.field.Carrier
set_option hygiene false in
local notation "Ω" => PadicAlgCl p
local notation "P" R:max => (R ⊗[ℚ] A)
local notation "G" => LocalPoints σ (rationalPrimePlace p)
local notation "τ" => D.extension.frobenius.toAlgHom.restrictScalars ℚ
local notation "ι" => D.extension.embedding.restrictScalars ℚ
local notation "φ" => changeCoefficients (A := A) τ
local notation "Φ" => (geometricFrobenius p).symm.toAlgHom.restrictScalars ℚ
local notation "ΦA" => changeCoefficients (A := A) Φ
local notation "emb" => changeCoefficients (A := A) ι
local notation "base" => changeCoefficients (A := A) (baseEmbedding p)
local notation "extCoeffs" => changeCoefficients (A := A) D.extension.baseMap
local notation "Ad" => unitConjugationAlgEquiv (F := Ω)
local notation "ρ" => σ.rationalInvolution.baseChange

attribute [local instance] extensionAlgebraInst extensionScalarTowerInst

private local instance (S : PadicField.{uU} p) : CharZero S.Carrier :=
  Algebra.charZero_of_charZero (Padic p) S.Carrier

private theorem twistedTangent_commute_norm {δ : D.ExtensionPoints} {z : P L × L}
    (hz : IsCentralizerTangent τ δ z) : Commute z.1 (D.norm δ).1.1.val := by
  let unitPart : D.ExtensionPoints →* P L := pointsUnitPart L
  have hunit (x : D.ExtensionPoints) : unitPart (D.twist x) = φ (unitPart x) := rfl
  have hint (l : ℕ) (x : D.ExtensionPoints) :
      (φ : P L → P L)^[l] (unitPart x) = unitPart (D.twist^[l] x) := by
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hunit]
  have hstep (l : ℕ) : unitPart (iteratedNorm D.twist l δ) * (φ : P L → P L)^[l] z.1 =
      z.1 * unitPart (iteratedNorm D.twist l δ) := by
    induction l with
    | zero => simp [iteratedNorm]
    | succ l ih =>
      have he := congrArg (fun a : P L => (φ : P L → P L)^[l] a) hz.2.1
      change (φ : P L → P L)^[l] (unitPart δ * φ z.1) =
        (φ : P L → P L)^[l] (z.1 * unitPart δ) at he
      rw [iterate_map_mul φ, iterate_map_mul φ, hint, ← Function.iterate_succ_apply] at he
      rw [iteratedNorm_succ, map_mul, mul_assoc, he, ← mul_assoc, ih, mul_assoc]
  have hfix (a : P L) : (φ : P L → P L)^[localDegree p θ nfun * j] a = a := by
    have htmul (l : ℕ) (s : L) (x : A) :
        (φ : P L → P L)^[l] (s ⊗ₜ[ℚ] x) = ((τ : L → L)^[l] s) ⊗ₜ[ℚ] x := by
      induction l with
      | zero => rfl
      | succ l ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, changeCoefficients_tmul]
    induction a using TensorProduct.inductionOn with
    | tmul s x =>
      rw [htmul]
      exact congrArg (fun t : L => t ⊗ₜ[ℚ] x) (extensionFrobenius_iterate D s)
    | add x y hx hy => rw [iterate_map_add φ, hx, hy]
  have h := hstep (localDegree p θ nfun * j)
  rw [hfix, ← norm_eq_iteratedNorm] at h
  exact h.symm

private theorem frobenius_tangent_fixed_descends {a : P L} (ha : φ a = a) :
    ∃ b : P Fp, extCoeffs b = a := by
  rw [changeCoefficients_eq_rTensor] at ha
  obtain ⟨b, hb⟩ := rTensor_mem_range_of_fixed D.extension.baseMap.toLinearMap (τ).toLinearMap
    (fun s hs => extensionFrobenius_fixed D s hs) a ha
  exact ⟨b, by rwa [changeCoefficients_eq_rTensor]⟩

private theorem geometric_frobenius_extension : (Φ).comp ι = (ι).comp τ :=
  AlgHom.ext fun s => (D.extension.arithmetic s).symm

private theorem geometric_frobenius_base : (Φ).comp (baseEmbedding p) = baseEmbedding p :=
  AlgHom.ext fun s => (geometricFrobenius p).symm.commutes (baseFieldEquiv p s)

private theorem commutant_conj_agree {q q' x : (P Ω)ˣ}
    (he : q' * x * q'⁻¹ = q * x * q⁻¹)
    (hc : ∀ a b : P Ω, Commute a x.val → Commute b x.val → Commute a b)
    {a : P Ω} (ha : Commute a x.val) : Ad q' a = Ad q a := by
  let r := q⁻¹ * q'
  have hr : Commute r x := by
    simpa only [r, Commute, SemiconjBy, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      using congrArg (fun u => q⁻¹ * u * q') he
  have hra := hc _ _ (congrArg Units.val hr.eq) ha
  have hq' : q' = q * r := by simp [r]
  rw [hq', unitConjugation_mul_apply, (unitConjugation_eq_self_iff r a).2 hra]

private theorem ad_frobenius (q : (P Ω)ˣ) (z : P Ω) :
    ΦA (Ad q z) = Ad (Units.map (ΦA).toMonoidHom q) (ΦA z) := by
  simp only [unitConjugationAlgEquiv_apply, map_mul]
  rfl

private def geometricUnits : GeometricPoints σ p →* (P Ω)ˣ :=
  (MonoidHom.fst _ _).comp (ρ Ω).similitudes.subtype

private theorem twisted_geometric_adjoint {gamma : G} {δ : D.ExtensionPoints}
    {g : GeometricPoints σ p}
    (hg : g * baseGeometricPoints gamma * g⁻¹ = D.extensionGeometricPoints (D.norm δ))
    (hc : ∀ a b : P Ω, Commute a (base (gamma.1.1 : P Fp)) →
      Commute b (base (gamma.1.1 : P Fp)) → Commute a b)
    {z : P Ω} (hz : Commute z (base (gamma.1.1 : P Fp))) :
    Ad (D.extensionGeometricPoints δ).1.1 (ΦA (Ad g.1.1 z)) = Ad g.1.1 (ΦA z) := by
  let frob := σ.rationalInvolution.pointsMap Φ
  have hbase : frob (baseGeometricPoints gamma) = baseGeometricPoints gamma := by
    change σ.rationalInvolution.pointsMap Φ
      (σ.rationalInvolution.pointsMap (baseEmbedding p) gamma) = _
    rw [pointsMap_apply_apply, geometric_frobenius_base]
    rfl
  have hext (x : D.ExtensionPoints) :
      frob (D.extensionGeometricPoints x) = D.extensionGeometricPoints (D.twist x) := by
    unfold frob TestDatum.extensionGeometricPoints TestDatum.twist
    rw [pointsMap_apply_apply, pointsMap_apply_apply, geometric_frobenius_extension D]
  have hN : δ⁻¹ * D.norm δ * δ = D.twist (D.norm δ) := by
    rw [norm_eq_iteratedNorm]
    exact inv_mul_iteratedNorm_mul D.twist _ δ (twist_iterate_eq_self D δ)
  let d := D.extensionGeometricPoints δ
  have hk : (d * frob g) * baseGeometricPoints gamma * (d * frob g)⁻¹ =
      D.extensionGeometricPoints (D.norm δ) := by
    have hΦ := congrArg frob hg
    rw [map_mul, map_mul, map_inv, hbase, hext, ← hN, map_mul, map_mul, map_inv] at hΦ
    calc
      _ = d * (frob g * baseGeometricPoints gamma * (frob g)⁻¹) * d⁻¹ := by group
      _ = _ := by rw [hΦ]; change d * (d⁻¹ * D.extensionGeometricPoints (D.norm δ) * d) * d⁻¹ = _; group
  have hunit := congrArg geometricUnits (hk.trans hg.symm)
  simp only [map_mul, map_inv] at hunit
  have hz' : Commute (ΦA z) (base (gamma.1.1 : P Fp)) := by
    have he : (ΦA).comp base = base := by
      rw [← changeCoefficients_comp, geometric_frobenius_base]
    simpa only [← AlgHom.comp_apply, he] using hz.map ΦA
  rw [ad_frobenius, ← unitConjugation_mul_apply]
  exact commutant_conj_agree hunit hc hz'

/-- The same geometric conjugator relates the ordinary and twisted tangent spaces
of a chart-regular reference and a Frobenius norm. -/
abbrev RegularTwistedGeometricTangentTransportStatement (gamma : G) (δ : D.ExtensionPoints)
    (g : GeometricPoints σ p) : Prop :=
  have := ‹IsScalarTower E K A›;
  (∀ w, (chartEquiv c.charts (gamma.1.1 : P Fp) w).charpoly.Separable) →
  g * baseGeometricPoints gamma * g⁻¹ = D.extensionGeometricPoints (D.norm δ) →
  (∀ a : P Fp × Fp, IsCentralizerTangent (AlgHom.id ℚ Fp) gamma a →
    ∃ z : P L × L, IsCentralizerTangent τ δ z ∧
      transportTangent ι g z = transportTangent (baseEmbedding p) (1 : GeometricPoints σ p) a) ∧
  (∀ z : P L × L, IsCentralizerTangent τ δ z →
    ∃ a : P Fp × Fp, IsCentralizerTangent (AlgHom.id ℚ Fp) gamma a ∧
      transportTangent ι g z = transportTangent (baseEmbedding p) (1 : GeometricPoints σ p) a)

set_option maxHeartbeats 3000000 in
theorem regularTwistedGeometricTangentTransport {gamma : G} {δ : D.ExtensionPoints}
    {g : GeometricPoints σ p} : RegularTwistedGeometricTangentTransportStatement D gamma δ g := by
  intro hgamma hg
  let : Algebra L Ω := D.extension.embedding.toRingHom.toAlgebra
  let : IsScalarTower (Padic p) L Ω := IsScalarTower.of_algebraMap_eq fun s =>
    (D.extension.embedding.commutes s).symm
  let : IsScalarTower ℚ L Ω := IsScalarTower.of_algebraMap_eq fun s => ((ι).commutes s).symm
  let : IsGalois L Ω := IsGalois.tower_top_of_isGalois (Padic p) L Ω
  have hι : IsScalarTower.toAlgHom ℚ L Ω = ι := AlgHom.ext fun _ => rfl
  let : Algebra Fp Ω := (baseEmbedding p).toRingHom.toAlgebra
  let : IsScalarTower ℚ Fp Ω := IsScalarTower.of_algebraMap_eq fun s =>
    ((baseEmbedding p).commutes s).symm
  let q := g.1.1
  let d := (D.extensionGeometricPoints δ).1.1
  let U := (D.extendPoints gamma).1.1
  let N := (D.norm δ).1.1
  let X := base (gamma.1.1 : P Fp)
  have hext : (emb).comp extCoeffs = base := by
    rw [← changeCoefficients_comp, embedding_comp_baseMap]
  have hgeomτ (a : P L) : ΦA (emb a) = emb (φ a) := by
    rw [← AlgHom.comp_apply, ← changeCoefficients_comp, geometric_frobenius_extension D,
      changeCoefficients_comp, AlgHom.comp_apply]
  have hfixBase (a : P Fp) : ΦA (base a) = base a := by
    rw [← AlgHom.comp_apply, ← changeCoefficients_comp, geometric_frobenius_base]
  have hΓ : Units.map (emb).toMonoidHom U = (baseGeometricPoints gamma).1.1 :=
    congrArg geometricUnits (extensionGeometricPoints_extendPoints (D := D) gamma)
  have hG : Units.map (emb).toMonoidHom N = q * Units.map (emb).toMonoidHom U * q⁻¹ := by
    rw [hΓ]
    exact (congrArg geometricUnits hg).symm
  have hX : emb U.val = X := congrArg Units.val hΓ
  have hY : Ad q X = emb N.val := by rw [← hX]; exact (congrArg Units.val hG).symm
  have hc (a b : P Ω) (ha : Commute a X) (hb : Commute b X) : Commute a b := by
    have hbmap : IsScalarTower.toAlgHom ℚ Fp Ω = baseEmbedding p := AlgHom.ext fun _ => rfl
    apply commute_of_commute_changeCoefficients c hgamma <;> rw [hbmap]
    · exact ha
    · exact hb
  have hcN (a b : P Ω) (ha : Commute a (emb N.val)) (hb : Commute b (emb N.val)) :
      Commute a b := by
    rw [← hY] at ha hb
    have ha' : Commute ((Ad q).symm a) X := by
      simpa only [AlgEquiv.symm_apply_apply] using ha.map (Ad q).symm
    have hb' : Commute ((Ad q).symm b) X := by
      simpa only [AlgEquiv.symm_apply_apply] using hb.map (Ad q).symm
    simpa only [AlgEquiv.apply_symm_apply] using (hc _ _ ha' hb').map (Ad q)
  have hinj : Function.Injective (emb) := changeCoefficients_injective (A := A) (ι).injective
  have hδeq (a b : P L) : Ad d (emb a) = emb b ↔ (δ.1.1 : P L) * a = b * δ.1.1 := by
    rw [unitConjugationAlgEquiv_apply, d.mul_inv_eq_iff_eq_mul]
    change emb (δ.1.1 : P L) * emb a = emb b * emb (δ.1.1 : P L) ↔ _
    rw [← map_mul, ← map_mul, hinj.eq_iff]
  have hInvolution (a : P Fp × Fp) (z : P L × L)
      (h₁ : emb z.1 = Ad q (base a.1)) (h₂ : ι z.2 = baseEmbedding p a.2) :
      z.1 + ρ L z.1 = algebraMap L (P L) z.2 ↔
        a.1 + ρ Fp a.1 = algebraMap Fp (P Fp) a.2 := by
    let f := conjChangeCoefficients (baseEmbedding p) g
    have hf : Function.Injective f :=
      (Ad q).injective.comp (changeCoefficients_injective (A := A) (baseEmbedding p).injective)
    have h₁' : emb z.1 = f a.1 := h₁
    calc
      _ ↔ emb (z.1 + ρ L z.1) = emb (algebraMap L (P L) z.2) := hinj.eq_iff.symm
      _ ↔ f (a.1 + ρ Fp a.1) = f (algebraMap Fp (P Fp) a.2) := by
        rw [map_add emb, changeCoefficients_involution, changeCoefficients_scalar, h₁', h₂,
          map_add f, conjChangeCoefficients_algebraMap, conjChangeCoefficients_involution]
      _ ↔ _ := hf.eq_iff
  have hTransport (a : P Fp × Fp) (z : P L × L)
      (h₁ : emb z.1 = Ad q (base a.1)) (h₂ : ι z.2 = baseEmbedding p a.2) :
      transportTangent ι g z = transportTangent (baseEmbedding p) (1 : GeometricPoints σ p) a := by
    rw [transportTangent_one]
    exact Prod.ext ((Ad q).symm_apply_eq.mpr h₁) h₂
  constructor
  · intro a ha
    obtain ⟨haρ, haγ⟩ := (isCentralizerTangent_id_iff gamma a).mp ha
    have haX : Commute (base a.1) X := (show Commute a.1 (gamma.1.1 : P Fp) from haγ.symm).map base
    have haU : Commute (extCoeffs a.1) U.val :=
      (show Commute a.1 (gamma.1.1 : P Fp) from haγ.symm).map extCoeffs
    have hdescent := @regularCommutantConjugacyDescent A L Ω _ _ _ _ _ _ _ _ _ U N q
    unfold RegularCommutantConjugacyDescentStatement at hdescent
    rw [hι] at hdescent
    obtain ⟨z₁, hz₁, _⟩ := hdescent hG (by rw [hX]; exact hc) _ haU
    have hz₁' : emb z₁ = Ad q (base a.1) := by
      change emb z₁ = Ad q (emb (extCoeffs a.1)) at hz₁
      rwa [← AlgHom.comp_apply, hext] at hz₁
    let z : P L × L := (z₁, D.extension.baseMap a.2)
    have hz₂ : ι z.2 = baseEmbedding p a.2 := DFunLike.congr_fun (embedding_comp_baseMap D) a.2
    refine ⟨z, ⟨(hInvolution a z hz₁' hz₂).mpr haρ, ?_, ?_⟩, hTransport a z hz₁' hz₂⟩
    · apply (hδeq (φ z.1) z.1).mp
      rw [← hgeomτ, hz₁', twisted_geometric_adjoint D hg hc haX, hfixBase]
    · exact DFunLike.congr_fun (frobenius_comp_baseMap D) a.2
  · intro z hz
    have hzN : Commute z.1 N.val := twistedTangent_commute_norm D hz
    have hG' : Units.map (emb).toMonoidHom U = q⁻¹ * Units.map (emb).toMonoidHom N * (q⁻¹)⁻¹ := by
      rw [hG]
      group
    have hdescent := @regularCommutantConjugacyDescent A L Ω _ _ _ _ _ _ _ _ _ N U q⁻¹
    unfold RegularCommutantConjugacyDescentStatement at hdescent
    rw [hι] at hdescent
    obtain ⟨w, hw, hwU⟩ := hdescent hG' hcN z.1 hzN
    have hw' : Ad q (emb w) = emb z.1 := by
      change emb w = (Ad q).symm (emb z.1) at hw
      exact (Ad q).eq_symm_apply.mp hw
    have hwX : Commute (emb w) X := by rw [← hX]; exact hwU.map emb
    have hwfixed : φ w = w := by
      apply hinj
      rw [← hgeomτ]
      apply (Ad q).injective
      rw [← twisted_geometric_adjoint D hg hc hwX, hw', hgeomτ]
      exact (hδeq (φ z.1) z.1).mpr hz.2.1
    obtain ⟨a₁, ha₁⟩ := frobenius_tangent_fixed_descends D hwfixed
    obtain ⟨a₂, ha₂⟩ := extensionFrobenius_fixed D z.2 hz.2.2
    let a : P Fp × Fp := (a₁, a₂)
    have ha₁' : base a.1 = emb w := by
      rw [← hext, AlgHom.comp_apply]
      exact congrArg emb ha₁
    have h₁ : emb z.1 = Ad q (base a.1) := by rw [ha₁', hw']
    have h₂ : ι z.2 = baseEmbedding p a.2 := by
      rw [← embedding_comp_baseMap D, AlgHom.comp_apply]
      exact congrArg ι ha₂.symm
    refine ⟨a, (isCentralizerTangent_id_iff gamma a).mpr ⟨(hInvolution a z h₁ h₂).mp hz.1, ?_⟩,
      hTransport a z h₁ h₂⟩
    have hcomm : Commute (base (gamma.1.1 : P Fp)) (base a.1) := by
      rw [ha₁']
      exact hwX.symm
    apply changeCoefficients_injective (A := A) (baseEmbedding p).injective
    simpa only [map_mul] using hcomm.eq

end Langlands.Shimura.KottwitzLocal
