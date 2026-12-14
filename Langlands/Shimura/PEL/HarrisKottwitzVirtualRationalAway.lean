import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayDifferencesProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualNormRatio

/-! # Away parity from a rational form in a bimodule frame -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open Langlands.CentralSimple Langlands.BaseChange.Unitary
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 300000
open Langlands.GroupScheme.SU3Root VirtualAway
open Langlands.Global.PrimeToFiniteAdeleCoordinates
open scoped NumberField

private local instance (priority := high) (w : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ w) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ w

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  [Module.Finite ℚ A] {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {p : ℕ} {M : Type} [Field M] [Algebra ℚ M] (t : KottwitzTriple D p M)

local notation "σ" => D.rationalInvolution
local notation "a₀" => (σ).underlyingUnit t.rational
variable {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}

open KottwitzLocal HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
local notation "pt" => Over.mk (traitAwayPoint v).hom
local notation "Af" => PrimeToFiniteAdeles p
local notation "V" => (Af ⊗[ℚ] A)
local notation "S" => D.similitudeSubfield t.rational
local notation "κ" => LocalResidueClosure v.1
local notation "tw" => Γ((pt).left, ⊤)
local notation "starA" => (D.harrisHodgePELAlgebra C).involution

open VirtualAway
namespace VirtualReference

variable (Z : VirtualReference C P v r hAway t.rational)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (hD : D.IsDivision) (hreg : IsRegularRational D t.rational) (hm : t.HasMatchingAwayComponents)

local notation "w" => t.awayConjugator hreg hm
local notation "act" => endAction pt hAway Z.X.abelian
local notation "pell" => framedForm P Z.X.dualWitness compatibility (traitAwayPoint v).hom
  hAway Z.X.polarization
local notation "MT" => GroupScheme.Tate.primeToFiniteAdeleModule Z.X.abelian.toGrp pt hAway
local notation "MU" => TateTwist.Divisibility.primeToFiniteAdeleModule tw hAway
local notation "j" => VirtualForms.inclusion D t.rational Af
local notation "c" => VirtualChange.conjugation D t.rational hD
local notation "H" => D.harrisHodgePELFormBaseChange C Af
local notation "s" => (σ).baseChange Af

/-- An away bimodule identification in which the change `b` gives the
rational Hodge form before conjugation of the rational similitude. -/
structure RationalAwayFrame (b : VirtualChange (D := D) t.rational) where
  frame : letI := MT; V ≃ₗ[Af] Tate.RationalAway Z.X.abelian pt p
  twist : letI := MU; TateTwist.Divisibility.RationalAway tw p ≃ₗ[Af] Af
  left : ∀ a x, act (Z.X.action a) (frame x) = frame ((1 ⊗ₜ[ℚ] a) * x)
  right : ∀ a : S, ∀ x, act (Z.ρ a) (frame x) = frame (x * (1 ⊗ₜ[ℚ] (a : A)))
  pairing : ∀ x y, pell frame twist x (y * (1 ⊗ₜ[ℚ] b.value)) = (H) x y

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] [Fact p.Prime] in
private theorem component_star (l : PrimeToFinitePlace p) (x : V) :
    component l ((s) x) = (σ).baseChange (FiniteCompletion ℚ l.val) (component l x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => rw [AlgebraInvolution.baseChange_tmul, component_tmul, component_tmul,
      AlgebraInvolution.baseChange_tmul]

omit [Module.Finite ℚ A] [Fact p.Prime] in
private theorem inclusion_star :
    letI := D.similitudeSubfieldField t.rational hD
    ∀ x : Af ⊗[ℚ] S, j (Algebra.TensorProduct.map (AlgHom.id Af Af) (c) x) = (s) (j x) := by
  let := D.similitudeSubfieldField t.rational hD
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    rw [VirtualForms.inclusion_tmul, AlgebraInvolution.baseChange_tmul]
    rfl

omit [Module.Finite ℚ A] [Fact p.Prime] in
private theorem gram_ratio (b b₀ : VirtualChange (D := D) t.rational) (l : PrimeToFinitePlace p) :
    letI := D.similitudeSubfieldField t.rational hD
    ∀ (d z : (Af ⊗[ℚ] S)ˣ) (u : Vˣ), j d.val = (s) u.val * u.val →
      component l (d.val * ((1 : Af) ⊗ₜ[ℚ] b₀.val.val)) = component l
        (((1 : Af) ⊗ₜ[ℚ] b.val.val) * Algebra.TensorProduct.map (AlgHom.id Af Af) (c) z.val * z.val) →
      ∃ g : (FiniteCompletion ℚ l.val ⊗[ℚ] A)ˣ,
        (1 : FiniteCompletion ℚ l.val) ⊗ₜ[ℚ] (VirtualChange.ratio hD b b₀).value =
          (σ).baseChange _ g.val * g.val := by
  let := D.similitudeSubfieldField t.rational hD
  intro d z u hu he
  let f := Algebra.TensorProduct.map (AlgHom.id Af Af) (c)
  let a := VirtualChange.ratio hD b b₀
  let i : S →ₐ[ℚ] Af ⊗[ℚ] S := Algebra.TensorProduct.includeRight
  let k := Units.map i.toMonoidHom b₀.val
  have hak : i a.val.val * k.val = i b.val.val := by
    change i _ * i _ = _
    rw [← map_mul]
    exact congrArg i (Subtype.ext (VirtualChange.ratio_mul hD b b₀))
  have he' : component l (i a.val.val) = component l (f z.inv * d.val * z.inv) := by
    let m := k * Units.map f.toMonoidHom z * z
    apply (Units.map (component l).toMonoidHom m).isUnit.mul_right_cancel
    change _ * component l m.val = _ * component l m.val
    rw [← map_mul, ← map_mul]
    change component l (i a.val.val * (k.val * f z.val * z.val)) =
      component l (f z.inv * d.val * z.inv * (k.val * f z.val * z.val))
    change component l (d.val * k.val) = component l (i b.val.val * f z.val * z.val) at he
    rw [← mul_assoc, ← mul_assoc, hak, ← he]
    congr 1
    calc
      _ = d.val * k.val * (f z.inv * f z.val) * (z.inv * z.val) := by
        rw [← map_mul, z.inv_val, map_one, mul_one, mul_one]
      _ = _ := by ring
  let g := u * Units.map (j).toMonoidHom z⁻¹
  refine ⟨Units.map (component l).toMonoidHom g, ?_⟩
  have hh : component l (j (i a.val.val)) = component l (j (f z.inv * d.val * z.inv)) := by
    unfold VirtualForms.inclusion
    rw [component_map, component_map, he']
  change component l ((1 : Af) ⊗ₜ[ℚ] a.value) = _ at hh
  rw [component_tmul, map_one] at hh
  rw [hh, map_mul (j), map_mul (j), hu, inclusion_star]
  change _ = (σ).baseChange _ (component l g.val) * component l g.val
  rw [← component_star, ← map_mul]
  change _ = component l ((s) (u.val * j z.inv) * (u.val * j z.inv))
  rw [AlgebraInvolution.apply_mul, mul_assoc, mul_assoc, mul_assoc]

open private VirtualReference.comparison_reps VirtualReference.comparison_match from
  Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayDifferencesProof

include hD hreg hm in
/-- Conjugate to the prescribed away class, retaining Gram representatives
for the quotients by the original rational change. -/
theorem RationalAwayFrame.exists_away_gram (b₀ : VirtualChange (D := D) t.rational)
    (Q : RationalAwayFrame t Z compatibility b₀) :
    ∃ b : PrimeToFinitePlace p → VirtualChange (D := D) t.rational,
      {l | b l ≠ 1}.Finite ∧ Z.X.MatchesAway hAway compatibility t.away
        (fun l => Z.ρ (b l).val.val) ∧
      ∀ l : PrimeToFinitePlace p, ∃ g : (FiniteCompletion ℚ l.val ⊗[ℚ] A)ˣ,
        (1 : FiniteCompletion ℚ l.val) ⊗ₜ[ℚ] (VirtualChange.ratio hD (b l) b₀).value =
          (σ).baseChange _ g.val * g.val := by
  let := D.similitudeSubfieldField t.rational hD
  let : (H).IsPerfPair := VirtualForms.perfect_baseChange _ (D.harrisHodgePELForm_nondegenerate C)
  obtain ⟨d, hd, he⟩ := t.exists_awayHodge_change C hreg hm hD (H)
    (D.harrisHodgePELFormBaseChange_isAlt C Af) (D.harrisHodgePELFormBaseChange_left C Af)
    (fun a x y => by rw [harrisHodgePELFormBaseChange_right, AlgebraInvolution.baseChange_tmul])
  let u := (s).units (w)⁻¹
  have hu : j d.val = (s) u.val * u.val := by
    apply sub_eq_zero.mp
    apply (D.harrisHodgePELFormBaseChange_nondegenerate C Af).2
    intro x
    rw [map_sub, sub_eq_zero]
    have hx := he (x * (w).inv) (w).inv
    rw [mul_assoc, Units.inv_val, mul_one, one_mul, harrisHodgePELFormBaseChange_right] at hx
    rw [show (s) u.val = (w).inv from (s).apply_apply (w).inv]
    exact hx
  let k := Units.map (Algebra.TensorProduct.includeRight : S →ₐ[ℚ] Af ⊗[ℚ] S).toMonoidHom b₀.val
  have hk : Algebra.TensorProduct.map (AlgHom.id Af Af) (c) k.val = k.val := by
    change (1 : Af) ⊗ₜ[ℚ] c b₀.val.val = (1 : Af) ⊗ₜ[ℚ] b₀.val.val
    exact congrArg (fun x : S => (1 : Af) ⊗ₜ[ℚ] x) (Subtype.ext b₀.property)
  let Q' : AwayComparison t Z compatibility hD hreg hm :=
    ⟨Q.frame, Q.twist, Q.left, Q.right, d * k, by rw [Units.val_mul, map_mul, hd, hk], by
      intro x y
      rw [Units.val_mul, map_mul (j), ← mul_assoc]
      exact (Q.pairing _ _).trans (he x y)⟩
  obtain ⟨b, z, hf, hb⟩ := VirtualReference.comparison_reps t Z compatibility hD hreg hm Q'
  exact ⟨b, hf, VirtualReference.comparison_match t Z compatibility hD hreg hm Q' b z hb,
    fun l => gram_ratio t hD (b l) b₀ l d z u hu (hb l)⟩


private local instance (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

/-- The rational frame and the two remaining signs give compatible differences
of even finite parity, without changing the supplied Dieudonné realization. -/
theorem RationalAwayFrame.exists_differences (U : FrobeniusExtension.{0} p r)
    (t' : KottwitzTriple D p U.field.Carrier) (Z' : VirtualReference C P v r hAway t'.rational)
    (hdiv : D.IsDivision) (hr : IsRegularRational D t'.rational) (hm' : t'.HasMatchingAwayComponents)
    (Δ : VirtualDieudonne p (LocalResidueClosure v.1))
    (b₀ bₚ : VirtualChange (D := D) t'.rational)
    (Q : RationalAwayFrame t' Z' compatibility b₀)
    (hmatch : Z'.X.MatchesAtP U Δ t'.delta (Z'.ρ bₚ.val.val))
    (hp : bₚ.EvenAt L ℚ_[p] 1 ↔ (b₀.EvenAt L ℚ_[p] 1 ↔ b₀.EvenAt L ℝ 1)) :
    ∃ β : VirtualDifferences (D := D) t'.rational p,
      Z'.Differences compatibility U t' Δ β ∧ β.FiniteParity L := by
  obtain ⟨b, hf, ha, hg⟩ := Q.exists_away_gram t' Z' compatibility hdiv hr hm' b₀
  let β : VirtualDifferences (D := D) t'.rational p := ⟨b, bₚ, hf⟩
  exact ⟨β, ⟨ha, hmatch⟩, β.finiteParity_of_gram hdiv L hr b₀ hg hp⟩

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
