import Langlands.Endoscopy.ECR.SpecialLoss
import Langlands.Endoscopy.ECR.GradedJacquet

/-! # Paired single losses and their integral powers on induced products -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open Aubert Aubert.SegmentEndDerivation Aubert.LanglandsHeadDuality EndpointProduct
open PadicField.TopologicalData GradedDerivative MvPolynomial
universe v w

private theorem power_constant {A : Type*} [AddCommGroup A] (D : Module.End ℤ A) (k : ℕ) :
    power (d := 0) (V := fun _ => A) (fun _ => D) k 0 0 = D ^ k := by
  induction k with
  | zero => rw [power_self,pow_zero]; rfl
  | succ k h =>
    rw [show power (d := 0) (V := fun _ => A) (fun _ => D) (k+1) 0 0 =
      (power (d := 0) (V := fun _ => A) (fun _ => D) k 0 0).comp D from
      power_succ (d := 0) (V := fun _ => A) (fun _ => D) k 0 0, h, pow_succ]
    rfl

variable {p : ℕ} [Fact p.Prime] (E : PadicField.{v} p) (T : E.TopologicalData)
    (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter E.Carrier _ T.topology)
    (hx : BinaryProductExactnessStatement.{v,w} E T) (hl : GradedInductionRingLawsStatement E T hx)
    (Δ : T.Segment.{max v w,v})

local notation "S" => segmentSpecialPolynomialEvaluation E T hx hl
local notation "R" => supportDeletion E T ψ hx hl Δ.base
local notation "L" => dualDeletion E T ψ hx hl Δ.last

/-- First take the Aubert conjugate of the loss at the last member, then the
ordinary support loss at the base. -/
def pairedLoss : letI := T.topology
    Module.End ℤ (GradedGrothendieckGroup.{v,w} E T) :=
  letI := T.topology
  (R).comp L

local notation "P" => pairedLoss E T ψ hx hl Δ

theorem pairedLoss_special (x : MvPolynomial T.Segment.{max v w,v} ℤ) : letI := T.topology
    P (S x) = S (polynomialStep Δ x) := by
  let := T.topology
  rw [pairedLoss,LinearMap.comp_apply,dualDeletion_special,supportDeletion_special,polynomialStep_apply]

theorem pairedLoss_mul (x y : GradedGrothendieckGroup.{v,w} E T) : letI := T.topology
    letI := gradedInductionRing E T hx hl
    P (x*y) = x * P y + y * P x + L x * R y + R x * L y := by
  let := T.topology
  let := gradedInductionRing E T hx hl
  simp only [pairedLoss,LinearMap.comp_apply,dualDeletion_mul,map_add,supportDeletion_mul]
  ring

theorem pairedLoss_powers (h : 1 < Δ.length) (a : T.Multisegment.{max v w,v}) (k : ℕ)
    (ha : ∀ Γ ∈ a, Γ.last ≠ Δ.last ∧ Γ.base ≠ Δ.base) : letI := T.topology
    let x := S (variablesOf (a + k • ({Δ} : T.Multisegment.{max v w,v})))
    let y := S (variablesOf (a + k • interiorOf Δ h))
    (P ^ k) x = (k.factorial ^ 2) • y ∧ ∀ j, k < j → (P ^ j) x = 0 := by
  let := T.topology
  let := gradedInductionRing E T hx hl
  let U := (S).toAddMonoidHom.toIntLinearMap
  obtain ⟨l,r⟩ := variablesOf_miss a Δ ha
  obtain ⟨x,hx',hy,H⟩ := (factor_ends Δ h).expansion
    (V := fun _ => GradedGrothendieckGroup.{v,w} E T) (d := 0) (fun _ => P) (fun _ => U)
    l r (fun _ z => pairedLoss_special E T ψ hx hl Δ z) k 0 0
  have ht := H.top (k := k) (n := 0) (by simp) (by simp) (by simp)
  have hz (j : ℕ) (hj : k < j) := H.above (n := 0) (by simp) (by simp) (by simp) hj 0
  dsimp only
  rw [variablesOf_add,variablesOf_add,variablesOf_nsmul,variablesOf_nsmul,variablesOf_interior,
    show variablesOf ({Δ} : T.Multisegment.{max v w,v}) = X Δ by simp [variablesOf]]
  rw [hx',hy,power_constant] at ht
  refine ⟨ht, fun j hj => ?_⟩
  specialize hz j hj
  rw [hx',power_constant] at hz
  exact hz

theorem evaluation_induced {n : ℕ} (B : T.SegmentProductDatum.{max v w,v} n) (hb : B.HasSegmentHeads)
    (hf : letI := T.topology; B.induced.HasFiniteLength) : letI := T.topology
    S (variablesOf B.multisegment) =
      gradedInclusion E T n (GeneralLinear.finiteLengthClass n E.Carrier B.induced hf) := by
  let := T.topology
  let := gradedInductionRing E T hx hl
  have hX : ∀ Γ : T.Segment.{max v w,v}, S (X Γ) = gradedSegmentSpecial E T Γ :=
    fun Γ => MvPolynomial.eval₂Hom_X' _ _ _
  rw [gradedInclusion_induced_eq_prod_gradedSegmentSpecial E T hx hl B hb hf]
  simp only [variablesOf,SegmentProductDatum.multisegment,Multiset.map_coe,Multiset.prod_coe,
    List.map_ofFn,List.prod_ofFn,Function.comp_apply,map_prod,hX]

/-- The multiplicity and vanishing for integral powers of paired loss on the
actual normalized induced classes, with no comparison hypothesis. -/
theorem pairedLoss_induced {n m : ℕ} (h : 1 < Δ.length) (a : T.Multisegment.{max v w,v}) (k : ℕ)
    (ha : ∀ Γ ∈ a, Γ.last ≠ Δ.last ∧ Γ.base ≠ Δ.base)
    (B : T.SegmentProductDatum.{max v w,v} n) (hb : B.HasSegmentHeads)
    (C : T.SegmentProductDatum.{max v w,v} m) (hc : C.HasSegmentHeads)
    (hf : letI := T.topology; B.induced.HasFiniteLength)
    (hg : letI := T.topology; C.induced.HasFiniteLength)
    (hs : B.multisegment = a + k • ({Δ} : T.Multisegment.{max v w,v}))
    (ht : C.multisegment = a + k • interiorOf Δ h) : letI := T.topology
    let x := gradedInclusion E T n (GeneralLinear.finiteLengthClass n E.Carrier B.induced hf)
    let y := gradedInclusion E T m (GeneralLinear.finiteLengthClass m E.Carrier C.induced hg)
    (P ^ k) x = (k.factorial ^ 2) • y ∧ ∀ j, k < j → (P ^ j) x = 0 := by
  let := T.topology
  dsimp only
  rw [← evaluation_induced E T hx hl B hb hf,← evaluation_induced E T hx hl C hc hg,hs,ht]
  exact pairedLoss_powers E T ψ hx hl Δ h a k ha

end Langlands.Endoscopy.ECR.SymmetricBlocks
