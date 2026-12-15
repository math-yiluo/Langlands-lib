import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittEmbedding
import Langlands.Shimura.PEL.HarrisKottwitzVirtualNormTower

/-! # The section order of a returned Frobenius frame -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [Algebra L K]
open scoped TensorProduct
open KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified CentralSimple

namespace WittQuadratic
variable [IsCMField L] [Algebra.IsQuadraticExtension ℚ L] {τ : L →+* ℂ}
    {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    {r : ℕ} {U : FrobeniusExtension.{0} p r}
    {C : WittClosure p k} {θ : ℂ →+* PadicAlgCl p} (Q : WittQuadratic C θ τ)
    {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {B : GeometricChart c θ}
local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A
local notation "F" => FractionRing (WittVector p k)
local notation "σ" => WittVector.FractionRing.frobenius p k
local notation "φ" => AlgebraInvolution.changeCoefficients (U.frobenius.restrictScalars ℚ).toAlgHom
local notation "Φ" => harrisCMSection E (algebraMap L K) τ
local notation "R" => D.rationalInvolution
private local instance (X : PadicField.{0} p) : CharZero X.Carrier :=
  Algebra.charZero_of_charZero (Padic p) X.Carrier
private local instance : CharZero F := charZero_of_injective_ringHom
  (DieudonneModule.padicToWittFraction p k).injective

variable (D U) (i : VirtualWitt.PeriodicEmbedding p k U.frobenius r)

/-- Additive order at the selected component in the rational Witt field. -/
def sectionOrder (x : V) : ℤ := wittOrder p k (sectionNorm D i.embedding Q.embedding x)

local notation "ord" => Q.sectionOrder D U i
local notation "N" => sectionNorm D i.embedding Q.embedding
local notation "N'" => sectionNorm D i.embedding Q.other

omit [IsScalarTower ℚ K A] [IsCMField L] in
private theorem norm_ne (w : Vˣ) : N w.val ≠ 0 := (w.isUnit.map (N)).ne_zero

omit [IsScalarTower ℚ K A] [IsCMField L] in
private theorem sectionOrder_inv (w : Vˣ) : ord w.inv = -ord w.val := by
  have h := wittOrder_mul p k (Q.norm_ne D U i w⁻¹) (Q.norm_ne D U i w)
  rw [← map_mul, Units.inv_mul, map_one, wittOrder, map_one, WithZero.log_one, neg_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private theorem order_conjugate (w : Vˣ) :
    N ((R).baseChange J w.val) = N' w.val := by
  refine sectionNorm_involution D i.embedding Q.embedding (IsCMField.complexConj L).toRingEquiv
    (fun a => ?_) _
  let s := Classical.arbitrary (K →+* ℂ)
  apply s.injective
  rw [embedding_cmConjugation]
  exact (IsCMField.complexEmbedding_complexConj L (s.comp (algebraMap L K)) a).symm

omit [IsScalarTower ℚ K A] [IsCMField L] in
private theorem norm_frob (α : L →+* F) (h : (σ).toRingHom.comp α = Q.embedding) (x : V) :
    N (φ x) = (σ) (sectionNorm D i.embedding α x) := by
  have he : i.embedding.comp U.frobenius.toRingHom = (σ).toRingHom.comp i.embedding :=
    RingHom.ext i.equivariant
  change N (AlgebraInvolution.changeCoefficients U.frobenius.toRingHom.toRatAlgHom x) =
    (σ).toRingHom (sectionNorm D i.embedding α x)
  rw [sectionNorm_left, sectionNorm_map, he, h]

variable {D U} {δ : D.rationalInvolution.Points U.field.Carrier} {nfun : (K →+* ℂ) → ℕ}
    (hi : ∀ x, C.map (U.embedding x) = algebraMap (FractionRing (WittVector p k)) (AlgebraicClosure (FractionRing (WittVector p k))) (i.embedding x))
    (h : HasVirtualCocharacter U B nfun δ) (he : Even (Module.finrank ℚ E * n))
local notation "H" => (∑ s, (nfun (Φ s) : ℤ))

include hi h he in
theorem order_delta : ∃ z : ℤ, (frobeniusPerm L p θ τ = τ → z = 0) ∧
    ord δ.1.1.val = H + 2*z := by
  obtain ⟨z, hz, hv⟩ := HasVirtualCocharacter.sectionDeterminant_valuation (τ₀ := τ) U B h he
  refine ⟨z, hz, (C.order_of_eq (y := N δ.1.1.val) ?_ _ hv).2⟩
  have hι : C.map.comp U.embedding.toRingHom =
      (algebraMap F (AlgebraicClosure F)).comp i.embedding := RingHom.ext hi
  have hτ : C.map.comp (θ.comp τ) = (algebraMap F (AlgebraicClosure F)).comp Q.embedding :=
    RingHom.ext fun x => (Q.embedding_spec x).symm
  rw [← sectionNorm_eq_sectionDeterminant, sectionNorm_map, sectionNorm_map, hι, hτ]

include hi h he in
/-- The change of frame has zero effect on the selected Frobenius order
in the split case. In the inert case it accounts for the parity of the
norm of the change of pairing. -/
theorem returned_order (w : Vˣ) :
    (frobeniusPerm L p θ τ = τ → ord (virtualPhi U δ w.inv * w.val) = -H) ∧
    (frobeniusPerm L p θ τ ≠ τ → Even (ord (virtualPhi U δ w.inv * w.val) + H +
      ord (w.inv * (R).baseChange J w.inv))) := by
  obtain ⟨z, hz, hd⟩ := Q.order_delta i hi h he
  have hdinv : ord δ.1.1.inv = -(H + 2*z) := (Q.sectionOrder_inv D U i δ.1.1).trans (congrArg Neg.neg hd)
  have hwinv := Q.sectionOrder_inv D U i w
  have hret : ord (virtualPhi U δ w.inv * w.val) =
      ord (φ w.inv) + ord δ.1.1.inv + ord w.val := by
    have hn : N (φ w.inv) ≠ 0 := ((w⁻¹).isUnit.map (φ)).map (N) |>.ne_zero
    have hd' : N δ.1.1.inv ≠ 0 := Q.norm_ne D U i δ.1.1⁻¹
    change wittOrder p k (N (φ w.inv * δ.1.1.inv * w.val)) = _
    rw [map_mul, map_mul, wittOrder_mul _ _ (mul_ne_zero hn hd') (Q.norm_ne D U i w),
      wittOrder_mul _ _ hn hd']
    rfl
  rw [hret, hdinv]
  constructor
  · intro hs
    have hf : ord (φ w.inv) = ord w.inv := by
      unfold sectionOrder
      rw [Q.norm_frob D U i _ (Q.frobenius_embedding hs), wittOrder_frobenius]
    rw [hf, hwinv, hz hs]; ring
  · intro hs
    have hf : ord (φ w.inv) = ord ((R).baseChange J w.inv) := by
      unfold sectionOrder
      rw [Q.norm_frob D U i _ (Q.frobenius_other hs), wittOrder_frobenius]
      exact congrArg (wittOrder p k) (Q.order_conjugate D U i w⁻¹).symm
    have hpair : ord (w.inv * (R).baseChange J w.inv) = ord w.inv + ord ((R).baseChange J w.inv) := by
      have hn : N ((R).baseChange J w.inv) ≠ 0 := by
        exact (Q.order_conjugate D U i w⁻¹).symm ▸ ((w⁻¹).isUnit.map (N')).ne_zero
      unfold sectionOrder
      rw [map_mul]
      exact wittOrder_mul _ _ (Q.norm_ne D U i w⁻¹) hn
    rw [hf, hpair, hwinv]
    exact ⟨ord ((R).baseChange J w.inv) - z, by ring⟩

end WittQuadratic
end Langlands.Shimura.PEL.KottwitzPointCount
