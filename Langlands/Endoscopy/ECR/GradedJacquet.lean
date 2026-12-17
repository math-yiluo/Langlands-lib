import Langlands.Endoscopy.ECR.SegmentGenerator

/-! # Graded symmetric Jacquet projection and segment multiplication -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open Aubert Aubert.SegmentEndDerivation EndpointProduct MvPolynomial DirectSum
open PadicField.TopologicalData GeneralLinear OrdinarySelection TwistedExtension
open scoped DirectSum
universe u v w r s

/-- Apply homogeneous maps after restricting the input to an injective sequence of ranks. -/
def gradedRestriction {V : ℕ → Type s} [∀ n, AddCommGroup (V n)]
    (f : ℕ → ℕ) (hf : Function.Injective f) (D : ∀ j, V (f j) →ₗ[ℤ] V j) :
    Module.End ℤ (⨁ n, V n) :=
  (DirectSum.lmap (M := fun j => V (f j)) (N := V) D).comp
    (show (⨁ n, V n) →ₗ[ℤ] (⨁ j, V (f j)) from
    { toFun := DFinsupp.comapDomain f hf
      map_add' := DFinsupp.comapDomain_add f hf
      map_smul' := fun c x => DFinsupp.comapDomain_smul f hf c x })

theorem component_gradedRestriction {V : ℕ → Type s} [∀ n, AddCommGroup (V n)]
    (f : ℕ → ℕ) (hf : Function.Injective f) (D : ∀ j, V (f j) →ₗ[ℤ] V j)
    (x : ⨁ n, V n) (j : ℕ) :
    component ℤ ℕ V j (gradedRestriction f hf D x) = D j (component ℤ ℕ V (f j) x) := rfl

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {d p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    {R : Type r} [AddCommGroup R] [Module ℂ R] (τ : Representation ℂ (GeneralLinear d E.Carrier) R)
    (hs : IsSupercuspidal τ) (hi : τ.IsIrreducible) (hd : 0 < d)

local notation "𝒟" => ({} : E.TopologicalData)
local notation "μ" => gradedMultiplication E 𝒟 (binaryProductExactness E 𝒟)

/-- The ordinary symmetric Jacquet projection on the sum of all GL ranks. -/
def gradedOrdinary : Module.End ℤ (GradedGrothendieckGroup.{v,w} E 𝒟) :=
  gradedRestriction (V := Classes.{v,max v w} E) (fun j => d+j+d)
    (by intro i j h; dsimp at h; omega) (ordinaryDerivative (E := E) σ τ hd)

theorem component_gradedOrdinary (x : GradedGrothendieckGroup.{v,w} E 𝒟) (j : ℕ) :
    component ℤ ℕ (Classes.{v,max v w} E) j (gradedOrdinary (E := E) σ τ hd x) =
      ordinaryDerivative (E := E) σ τ hd j (component ℤ ℕ (Classes.{v,max v w} E) (d+j+d) x) := rfl

/-- Linear form of the evaluation by segment special quotients. -/
def gradedSpecial : MvPolynomial (𝒟).Segment.{max v w,v} ℤ →ₗ[ℤ] GradedGrothendieckGroup.{v,w} E 𝒟 := by
  let hx := binaryProductExactness.{v,w} E 𝒟
  let hl := gradedInductionRingLaws E 𝒟 hx
  letI := gradedInductionRing E 𝒟 hx hl
  exact (segmentSpecialPolynomialEvaluation E 𝒟 hx hl).toAddMonoidHom.toIntLinearMap

local notation "S" => gradedSpecial (E := E)
local notation "J" => gradedOrdinary (E := E) σ τ hd

theorem gradedSpecial_mul (x y : MvPolynomial (𝒟).Segment.{max v w,v} ℤ) : S (x*y) = μ (S x) (S y) := by
  let hx := binaryProductExactness.{v,w} E 𝒟
  let hl := gradedInductionRingLaws E 𝒟 hx
  let := gradedInductionRing E 𝒟 hx hl
  exact map_mul (segmentSpecialPolynomialEvaluation E 𝒟 hx hl) x y

theorem gradedOrdinary_iff (Δ : (𝒟).Segment.{max v w,v}) (x : MvPolynomial (𝒟).Segment.{max v w,v} ℤ) :
    J (S x) = S (polynomialStep Δ x) ↔
    ∀ j, ordinaryDerivative (E := E) σ τ hd j (specialAt 𝒟 (d+j+d) x) =
      specialAt 𝒟 j (polynomialStep Δ x) := by
  exact ext_component_iff ℤ (M := Classes.{v,max v w} E) (f := J (S x)) (g := S (polynomialStep Δ x))

/-- The two mixed terms in the projection of a product with a segment. -/
def mixedEnds (Δ Γ : (𝒟).Segment.{max v w,v}) (x : MvPolynomial (𝒟).Segment.{max v w,v} ℤ) :
    GradedGrothendieckGroup.{v,w} E 𝒟 :=
  μ (S (endDerivation Δ.last x)) (S (baseDerivation Δ.base (X Γ))) +
  μ (S (baseDerivation Δ.base x)) (S (endDerivation Δ.last (X Γ)))

include hσ hc hs hi in
/-- It suffices to compute the projection of induction with one more special quotient. -/
theorem ordinary_of_mul_X (Δ : (𝒟).Segment.{max v w,v}) (hl : 1 < Δ.length)
    (hit : Endpoints (E := E) σ τ Δ)
    (hm : ∀ (x : MvPolynomial (𝒟).Segment.{max v w,v} ℤ) Γ,
      J (μ (S x) (S (X Γ))) = μ (S x) (J (S (X Γ))) + μ (S (X Γ)) (J (S x)) + mixedEnds Δ Γ x)
    (j : ℕ) (x : MvPolynomial (𝒟).Segment.{max v w,v} ℤ) :
    ordinaryDerivative (E := E) σ τ hd j (specialAt 𝒟 (d+j+d) x) =
      specialAt 𝒟 j (baseDerivation Δ.base (endDerivation Δ.last x)) := by
  refine (gradedOrdinary_iff σ τ hd Δ x).mp ?_ j
  induction x using MvPolynomial.induction_on with
  | C a =>
    have h1 := (gradedOrdinary_iff σ τ hd Δ 1).mpr (ordinary_specialAt_one σ τ hd Δ)
    rw [show C a = a • (1 : MvPolynomial (𝒟).Segment.{max v w,v} ℤ) by
      rw [zsmul_eq_mul,mul_one]; exact map_intCast C a, map_zsmul,map_zsmul,map_zsmul,map_zsmul,h1]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | mul_X x Γ h =>
    have hΓ := (gradedOrdinary_iff σ τ hd Δ (X Γ)).mpr
      (ordinary_specialAt_X σ hσ hc τ hs hi hd Δ hl hit Γ)
    rw [gradedSpecial_mul,hm,h,hΓ,polynomialStep_mul,mixedEnds]
    simp only [map_add,gradedSpecial_mul,add_assoc]

end Langlands.Endoscopy.ECR.SymmetricBlocks
