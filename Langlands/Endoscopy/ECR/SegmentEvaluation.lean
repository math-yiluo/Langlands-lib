import Langlands.Endoscopy.ECR.SegmentPolynomialEnds
import Langlands.Endoscopy.ECR.EndpointComparison
import Langlands.Representation.Aubert.LanglandsHeadDuality
import Langlands.Representation.Aubert.GradedInductionRingLawsProof
import Langlands.Representation.Aubert.BinaryProductExactnessProof
import Langlands.Representation.Classification.SegmentSocleInversionReduction

/-! # Evaluating endpoint polynomials on products of special quotients -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open Aubert Aubert.LanglandsHeadDuality Aubert.SegmentEndDerivation EndpointProduct
open GeneralLinear PadicField.TopologicalData MvPolynomial
open SmoothRep.FiniteLengthGrothendieckGroup
universe u v w r
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} {T : E.TopologicalData} {n m d : ℕ}

/-- The monomial of a multisegment, with repetitions. -/
def variablesOf (a : T.Multisegment.{w,v}) : MvPolynomial T.Segment.{w,v} ℤ :=
  (a.map X).prod

theorem variablesOf_add (a b : T.Multisegment.{w,v}) :
    variablesOf (a+b) = variablesOf a * variablesOf b := by simp [variablesOf]

theorem variablesOf_nsmul (a : T.Multisegment.{w,v}) (k : ℕ) :
    variablesOf (k • a) = variablesOf a ^ k := by
  induction k with
  | zero => simp [variablesOf]
  | succ k ih => rw [succ_nsmul,variablesOf_add,ih,pow_succ]

theorem variablesOf_miss (a : T.Multisegment.{w,v}) (Δ : T.Segment.{w,v})
    (h : ∀ Γ ∈ a, Γ.last ≠ Δ.last ∧ Γ.base ≠ Δ.base) :
    endDerivation Δ.last (variablesOf a) = 0 ∧ baseDerivation Δ.base (variablesOf a) = 0 := by
  induction a using Multiset.induction_on with
  | empty => simp [variablesOf]
  | @cons Γ a ih =>
    obtain ⟨hl,hr⟩ := h Γ (Multiset.mem_cons_self _ _)
    obtain ⟨l,r⟩ := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    rw [show variablesOf (Γ ::ₘ a) = X Γ * variablesOf a by simp [variablesOf],
      Derivation.leibniz,Derivation.leibniz,l,r,endDerivation_X_of_ne hl,baseDerivation_X_of_ne hr]
    simp

/-- Delete both ends and omit the empty segment. -/
def interiorOf (Δ : T.Segment.{w,v}) (h : 1 < Δ.length) : T.Multisegment.{w,v} :=
  if ht : 1 < (Δ.dropLastNonempty h).length then {dropBase (Δ.dropLastNonempty h) ht} else 0

theorem variablesOf_interior (Δ : T.Segment.{w,v}) (h : 1 < Δ.length) :
    variablesOf (interiorOf Δ h) = factor Δ h false false := by
  rw [factor,baseTail,interiorOf]
  split <;> simp [variablesOf]

theorem degree_interior (Δ : T.Segment.{w,v}) (h : 1 < Δ.length) :
    Δ.degree = (interiorOf Δ h).degree + 2*Δ.rank := by
  rw [interiorOf]
  split
  · simp only [Multisegment.degree,Multiset.map_singleton,Multiset.sum_singleton]
    change Δ.length * Δ.rank = (Δ.length - 1 - 1) * Δ.rank + 2*Δ.rank
    rw [← Nat.add_mul,show Δ.length - 1 - 1 + 2 = Δ.length by omega]
  · simp only [Segment.dropLastNonempty_length] at *
    simp [Multisegment.degree,Segment.degree,show Δ.length = 2 by omega]

private theorem degree_sum_copies (a b : T.Multisegment.{w,v}) (k : ℕ) :
    (a + k • b).degree = a.degree + k * b.degree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul,← add_assoc,Nat.succ_mul,← add_assoc,← ih]
    simp [Multisegment.degree]

/-- Evaluate segment variables at special quotients and take the rank `j` component. -/
def specialAt (T : E.TopologicalData) (j : ℕ) : letI := T.topology
    MvPolynomial T.Segment.{max v w,v} ℤ →ₗ[ℤ] Classes.{v,max v w} E j := by
  letI := T.topology
  let hx := binaryProductExactness.{v,w} E T
  let hl := gradedInductionRingLaws E T hx
  letI := gradedInductionRing E T hx hl
  exact (DirectSum.component ℤ ℕ (Classes.{v,max v w} E) j).comp
    (segmentSpecialPolynomialEvaluation E T hx hl).toAddMonoidHom.toIntLinearMap

theorem specialAt_induced (B : T.SegmentProductDatum.{max v w,v} n) (hb : B.HasSegmentHeads)
    (hf : letI := T.topology; B.induced.HasFiniteLength) : letI := T.topology
    specialAt T n (variablesOf B.multisegment) = ofRepresentation B.induced hf := by
  let := T.topology
  let hx := binaryProductExactness.{v,w} E T
  let hl := gradedInductionRingLaws E T hx
  let := gradedInductionRing E T hx hl
  have hX : ∀ Δ : T.Segment.{max v w,v},
      segmentSpecialPolynomialEvaluation E T hx hl (X Δ) = gradedSegmentSpecial E T Δ :=
    fun Δ => MvPolynomial.eval₂Hom_X' _ _ _
  have he : segmentSpecialPolynomialEvaluation E T hx hl (variablesOf B.multisegment) =
      gradedInclusion E T n (GeneralLinear.finiteLengthClass n E.Carrier B.induced hf) := by
    rw [gradedInclusion_induced_eq_prod_gradedSegmentSpecial E T hx hl B hb hf]
    simp only [variablesOf,SegmentProductDatum.multisegment,Multiset.map_coe,Multiset.prod_coe,
      List.map_ofFn,List.prod_ofFn,Function.comp_apply,map_prod,hX]
  change DirectSum.component ℤ ℕ (Classes.{v,max v w} E) n
    (segmentSpecialPolynomialEvaluation E T hx hl (variablesOf B.multisegment)) = _
  rw [he,gradedInclusion,DirectSum.component.lof_self]
  rfl

variable [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    {R : Type r} [AddCommGroup R] [Module ℂ R] (τ : Representation ℂ (GeneralLinear d E.Carrier) R)
    (hd : 0 < d)
local notation "𝒟" => ({} : E.TopologicalData)

/-- The ordinary endpoint expansion on actual products, assuming that the
projection of one symmetric Jacquet restriction agrees with polynomial differentiation. -/
theorem expansion_of_segment_products (Δ : (𝒟).Segment.{max v w,v}) (hl : 1 < Δ.length)
    (hr : Δ.rank = d) (a : (𝒟).Multisegment.{max v w,v}) (k : ℕ)
    (ha : ∀ Γ ∈ a, Γ.last ≠ Δ.last ∧ Γ.base ≠ Δ.base)
    (B : (𝒟).SegmentProductDatum.{max v w,v} n) (hb : B.HasSegmentHeads)
    (C : (𝒟).SegmentProductDatum.{max v w,v} m) (hc : C.HasSegmentHeads)
    (hf : B.induced.HasFiniteLength) (hg : C.induced.HasFiniteLength)
    (hs : B.multisegment = a + k • ({Δ} : (𝒟).Multisegment.{max v w,v}))
    (ht : C.multisegment = a + k • interiorOf Δ hl)
    (hp : ∀ j z, ordinaryDerivative (E := E) σ τ hd j (specialAt 𝒟 (d+j+d) z) =
      specialAt 𝒟 j (baseDerivation Δ.base (endDerivation Δ.last z))) :
    EndpointExpansion σ τ hd k (ofRepresentation B.induced hf) (ofRepresentation C.induced hg) := by
  have hn : n = m + 2*d*k := by
    rw [← B.multisegment_degree,← C.multisegment_degree,hs,ht,degree_sum_copies,degree_sum_copies,
      show ({Δ} : (𝒟).Multisegment.{max v w,v}).degree = Δ.degree by simp [Multisegment.degree],
      degree_interior Δ hl,hr]
    ring
  obtain ⟨l,r⟩ := variablesOf_miss a Δ ha
  refine ⟨hn,?_⟩
  rw [← specialAt_induced B hb hf,← specialAt_induced C hc hg,hs,ht,
    variablesOf_add,variablesOf_add,variablesOf_nsmul,variablesOf_nsmul,variablesOf_interior,
    show variablesOf ({Δ} : (𝒟).Multisegment.{max v w,v}) = X Δ by simp [variablesOf]]
  exact (factor_ends Δ hl).expansion (V := Classes.{v,max v w} E) (d := d)
    (ordinaryDerivative (E := E) σ τ hd) (specialAt 𝒟) l r hp k m n

end Langlands.Endoscopy.ECR.SymmetricBlocks
