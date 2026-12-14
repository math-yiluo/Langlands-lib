import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayDifferences
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayRepresentatives
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayComparison
import Langlands.Shimura.PEL.HarrisKottwitzVirtualLocalizationField

/-! # Constructing the away differences on the supplied reference -/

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
open private VirtualAway.eval_lift from Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayTransportAction
open private adjoint_frame from Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayComparison

private local instance (priority := high) (w : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ w) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ w

section Helpers
variable {p : ℕ}
local notation "Af" => PrimeToFiniteAdeles p

private theorem representatives {T B : Type} [Field T] [Field B] [NumberField T] [NumberField B]
    [Algebra T B] [alg : Algebra ℚ B] (hp : p ≠ 0)
    (s : B →ₐ[ℚ] B) (hi : Function.Involutive s) (hne : ∃ t, s t ≠ t)
    (hT : ∀ t, s t = t ↔ ∃ x : T, algebraMap T B x = t)
    (u : (Af ⊗[ℚ] B)ˣ) (hu : Algebra.TensorProduct.map (AlgHom.id Af Af) s u.val = u.val) :
    ∃ (b : PrimeToFinitePlace p → Tˣ) (z : (Af ⊗[ℚ] B)ˣ), {w | b w ≠ 1}.Finite ∧
      ∀ w : PrimeToFinitePlace p, component w u.val = component w
        (((1 : Af) ⊗ₜ[ℚ] algebraMap T B (b w).val) * Algebra.TensorProduct.map (AlgHom.id Af Af) s z.val * z.val) := by
  have he : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst alg
  obtain ⟨r⟩ := nonempty_representatives s hi hT hp hne u hu
  exact ⟨r.localUnit, r.factor, r.finite, r.equation⟩

private theorem form_eval {S A : Type} [CommRing S] [Algebra ℚ S] [Ring A] [Algebra Af A]
    (B : LinearMap.BilinForm Af A) (j : Af ⊗[ℚ] S →ₐ[Af] A) (s : S →ₐ[ℚ] S)
    (ha : ∀ a : S, ∀ x y, B (x * j (1 ⊗ₜ[ℚ] a)) y = B x (y * j (1 ⊗ₜ[ℚ] s a)))
    (w : PrimeToFinitePlace p) (b : S) (d z : Af ⊗[ℚ] S)
    (he : component w d = component w (((1 : Af) ⊗ₜ[ℚ] b) *
      Algebra.TensorProduct.map (AlgHom.id Af Af) s z * z)) (x y : A) :
    eval p w (B (x * j z) (y * j z * j (1 ⊗ₜ[ℚ] b))) = eval p w (B x (y * j d)) := by
  let c := Algebra.TensorProduct.map (AlgHom.id Af Af) s
  have hadj (u : Af ⊗[ℚ] S) (t : A) : B (x * j u) t = B x (t * j (c u)) := by
    induction u using TensorProduct.inductionOn with
    | add a b h k => simp only [map_add, mul_add, LinearMap.add_apply, h, k]
    | tmul r a =>
      rw [show r ⊗ₜ[ℚ] a = r • ((1 : Af) ⊗ₜ[ℚ] a) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      simp only [map_smul, mul_smul_comm, LinearMap.smul_apply, ha]
      rfl
  let f : Af ⊗[ℚ] S →ₗ[Af] Af := (B x).comp (((LinearMap.mul Af A) y).comp j.toLinearMap)
  have hf : eval p w (f d) = eval p w (f (((1 : Af) ⊗ₜ[ℚ] b) * c z * z)) := by
    rw [VirtualAway.eval_lift, VirtualAway.eval_lift w f (_ * _), he]
  rw [hadj, mul_assoc y, mul_assoc y, ← map_mul, ← map_mul]
  rw [show z * ((1 : Af) ⊗ₜ[ℚ] b) * c z = ((1 : Af) ⊗ₜ[ℚ] b) * c z * z by ring]
  exact hf.symm

end Helpers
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
local notation "g" => (1 : Af) ⊗ₜ[ℚ] (a₀).val
local notation "T" => D.similitudeSubfieldFixed t.rational hD

private local instance : Algebra E S := D.similitudeSubfieldBaseAlgebra t.rational
private local instance : IsScalarTower E K S := IsScalarTower.of_algebraMap_eq fun _ => rfl

variable (Q : AwayComparison t Z compatibility hD hreg hm)

include Q in
private theorem comparison_reps :
    letI := D.similitudeSubfieldField t.rational hD
    ∃ (b : PrimeToFinitePlace p → VirtualChange (D := D) t.rational) (z : (Af ⊗[ℚ] S)ˣ),
      {v | b v ≠ 1}.Finite ∧ ∀ v : PrimeToFinitePlace p,
        component v Q.unit.val = component v (((1 : Af) ⊗ₜ[ℚ] (b v).val.val) *
          Algebra.TensorProduct.map (AlgHom.id Af Af) (c) z.val * z.val) := by
  let := D.similitudeSubfieldField t.rational hD
  let := D.finite
  let : FiniteDimensional E S := Module.Finite.trans K S
  let : NumberField S := NumberField.of_module_finite K S
  let : NumberField T := NumberField.of_module_finite E T
  let : Algebra ℚ S := (S).algebra'
  have hi : Function.Involutive (c) := (D.similitudeSubfieldInvolution t.rational hD).apply_apply
  have hn : ∃ t' : S, c t' ≠ t' := by
    by_contra! hfix
    apply cmConjugation_ne_one E K
    ext a
    apply (algebraMap K S).injective
    rw [← D.similitudeSubfieldInvolution_algebraMap t.rational hD]
    exact hfix _
  have ht (a : S) : c a = a ↔ ∃ x : T, algebraMap T S x = a := by
    let s := D.similitudeSubfieldInvolution t.rational hD
    exact ⟨fun h => ⟨⟨a, (mem_unitaryEmbeddingFixedField s _).mpr h⟩, rfl⟩,
      by rintro ⟨x, rfl⟩; exact (mem_unitaryEmbeddingFixedField s _).mp x.property⟩
  obtain ⟨b, z, hf, he⟩ := representatives (Fact.out : p.Prime).ne_zero (c) hi hn ht Q.unit Q.fixed
  refine ⟨fun v => VirtualChange.ofFixedUnit hD (b v), z, hf.subset ?_, he⟩
  intro v hv h
  apply hv
  change VirtualChange.ofFixedUnit hD (b v) = 1
  change b v = 1 at h
  rw [h]
  exact Subtype.ext (Units.ext (map_one (algebraMap T S)))

include Q in
private theorem comparison_match (b : PrimeToFinitePlace p → VirtualChange (D := D) t.rational) :
    letI := D.similitudeSubfieldField t.rational hD
    ∀ z : (Af ⊗[ℚ] S)ˣ, (∀ v : PrimeToFinitePlace p,
        component v Q.unit.val = component v (((1 : Af) ⊗ₜ[ℚ] (b v).val.val) *
          Algebra.TensorProduct.map (AlgHom.id Af Af) (c) z.val * z.val)) →
      Z.X.MatchesAway hAway compatibility t.away (fun v => Z.ρ (b v).val.val) := by
  let := D.similitudeSubfieldField t.rational hD
  let := MT
  let := MU
  intro z he
  let k := Units.map (j).toMonoidHom z
  let η := ((w).mulRightLinearEquiv Af).trans ((k.mulRightLinearEquiv Af).trans Q.frame)
  let B := pell Q.frame Q.twist
  have hj (a : S) (x y : V) : B (x * j (1 ⊗ₜ[ℚ] a)) y = B x (y * j (1 ⊗ₜ[ℚ] c a)) := by
    have hh := Z.adjoint (c a) a (D.involution.involutive a.val)
    exact adjoint_frame (k := κ) P Z.X.dualWitness compatibility (traitAwayPoint v).hom hAway
      Z.X.polarization (η := Q.frame) (τ := Q.twist) (Z.ρ a) (Z.ρ (c a)) hh (Q.right a x) (Q.right _ y)
  refine ⟨η, Q.twist, ?_, ?_, ?_⟩
  · intro a x
    change act (Z.X.action a) (Q.frame (x * (w).val * k.val)) = Q.frame (_ * (w).val * k.val)
    rw [Q.left, mul_assoc, mul_assoc]
    simp only [mul_assoc]
  · intro x
    let a : S := ⟨(a₀).val, Algebra.self_mem_adjoin_singleton _ _⟩
    have hc : k.val * (g) = (g) * k.val := by
      have eq := congrArg (j) (mul_comm z.val (1 ⊗ₜ[ℚ] a))
      rw [map_mul, map_mul] at eq
      exact eq
    change act Z.X.frobenius (Q.frame (x * (w).val * k.val)) = Q.frame (x * t.away.val.1.val * (w).val * k.val)
    rw [← Z.generator, Q.right]
    change Q.frame (x * (w).val * k.val * (g)) = _
    rw [mul_assoc, hc, ← mul_assoc, mul_assoc x, t.awayConjugator_mul hreg hm, ← mul_assoc]
    rfl
  · intro l x y
    have hh := form_eval B (j) (c) hj l (b l).val.val Q.unit.val z.val (he l) (x * (w).val) (y * (w).val)
    refine Eq.trans ?_ (hh.trans (congrArg (eval p l) (Q.pairing x y)))
    dsimp only [VirtualDatum.changeForm]
    rw [change_form]
    have H := Q.right (b l).val.val (y * (w).val * k.val)
    change act (Z.ρ (b l).val.val) (η y) = _ at H
    rw [H]
    rfl

end VirtualReference
theorem harrisKottwitzVirtualAwayDifferences
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A] {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀))
    {p : ℕ} [Fact p.Prime] (P : Prerequisites.{0})
    (v : FinitePlacesAbove K (rationalPrimePlace p)) {r : ℕ}
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    {M : Type} [Field M] [Algebra ℚ M] (t : KottwitzTriple D p M)
    (Z : VirtualReference C P v r hAway t.rational) :
    HarrisKottwitzVirtualAwayDifferencesStatement D C P v hAway compatibility t Z := by
  intro hD hreg hm
  obtain ⟨Q⟩ := VirtualReference.nonempty_awayComparison t Z compatibility hD hreg hm
  obtain ⟨b, z, hf, he⟩ := VirtualReference.comparison_reps t Z compatibility hD hreg hm Q
  exact ⟨b, hf, VirtualReference.comparison_match t Z compatibility hD hreg hm Q b z he⟩

end Langlands.Shimura.PEL.KottwitzPointCount
