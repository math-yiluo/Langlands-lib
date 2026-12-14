import Langlands.Shimura.PEL.HarrisKottwitzVirtualDescendedPairing
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPComparisonUnit

/-! # The local correction in a polarized virtual frame -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open scoped TensorProduct
open KottwitzLocal
open AlgebraInvolution hiding map_mul
namespace VirtualWitt
open VirtualDatum

section Adjoint
variable {J L V S : Type} [Field J] [Field L] [Algebra J L]
    [AddCommGroup V] [Module J V] [AddCommGroup S] [Module L S]
    {τ : J ≃+* J} {φ : V → V} {n : ℕ} {a b : J}
    {η : V →ₗ[J] Module.Dual L S} {F : Module.Dual L S →ₗ[L] S}

private theorem Descended.adjoint (D : Descended τ φ n a b η F)
    (P Q : S →ₗ[L] S) (h : ∀ l, P (F l) = F (l.comp Q))
    {x y x' y' : V} (hx : ∀ z, η x' z = η x (P z)) (hy : ∀ z, η y' z = η y (Q z)) :
    D.B x' y = D.B x y' := by
  have hy' : η y' = (η y).comp Q := LinearMap.ext hy
  apply (algebraMap J L).injective
  apply mul_left_cancel₀ D.d.ne_zero
  rw [← D.pairing, ← D.pairing, hx, h, hy']

end Adjoint

variable
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {p : ℕ} [Fact p.Prime] {r : ℕ}
private local instance (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

variable (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)) (U : FrobeniusExtension.{0} p r)
    (t : KottwitzTriple D p U.field.Carrier)
local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A
local notation "R" => D.rationalInvolution
local notation "H" => D.harrisHodgePELFormBaseChange C J
local notation "τ" => U.frobenius.restrictScalars ℚ
local notation "μ" => (((R).multiplier t.rational).val : J)
local notation "ν" => Points.multiplier (R) J

variable [Module.Finite ℚ A] {k : Type} [Field k] [CharP k p] [PerfectRing k p] [IsAlgClosed k]
local notation "QW" => FractionRing (WittVector p k)
local notation "σ" => WittVector.FractionRing.frobenius p k
local notation "e" => unramified U k
local notation "m" => (ν t.delta).val
local notation "Φ" => virtualPhi U t.delta
variable (hm : t.HasMatchingNorm (U.frobenius.restrictScalars ℚ) r (U.embedding.restrictScalars ℚ))
    (hv : (PadicAlgCl.valued p).v (U.embedding (Points.multiplier D.rationalInvolution
      U.field.Carrier t.delta).val) = (PadicAlgCl.valued p).v p)
variable {P : Prerequisites.{0}} {B : AbelianScheme (Spec (CommRingCat.of k))}
    {Y : DualWitness B} (Δ : VirtualDieudonne p k)
    (i : (Y.dual P).pDivisibleGroup p ≅ (B.pDivisibleGroup p).dual Δ.exactness)
    (lam : Hom0 B (Y.dual P)) (action : A →ₐ[ℚ] End0 B) (π : End0 B)
    (ρ : D.similitudeSubfield t.rational →+* End0 B) (hD : D.IsDivision)
local notation "starA" => (D.harrisHodgePELAlgebra C).involution
local notation "g" => (R).underlyingUnit t.rational
local notation "w" => t.normConjugator U hm
local notation "F" => D.similitudeSubfield t.rational
local notation "j" => VirtualForms.inclusion D t.rational J
local notation "M" => Δ.realization.obj (B.pDivisibleGroup p)
local notation "S" => (M).RationalSpace
local notation "T" => operators U t.delta Δ action π
local notation "P₀" => frameOperator (Δ := Δ) i lam
local notation "c" => VirtualChange.conjugation D t.rational hD

omit [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
private theorem left_extend (B : LinearMap.BilinForm J V)
    (hl : ∀ (a : A) (x y : V), B ((1 ⊗ₜ[ℚ] a) * x) y = B x ((1 ⊗ₜ[ℚ] (starA) a) * y))
    (z x y : V) : B (z * x) y = B x ((D.harrisHodgePELAlgebra C).rationalInvolution.baseChange J z * y) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, add_mul, LinearMap.add_apply, ha, hb]
  | tmul r a =>
    rw [AlgebraInvolution.baseChange_tmul]
    change B ((r ⊗ₜ[ℚ] a) * x) y = B x ((r ⊗ₜ[ℚ] (starA) a) * y)
    have he (b : A) : r ⊗ₜ[ℚ] b = r • ((1 : J) ⊗ₜ[ℚ] b) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, he ((starA) a), smul_mul_assoc, smul_mul_assoc, map_smul, LinearMap.smul_apply, map_smul, hl]

/-- The polarization after a local change, evaluated on the original frame. -/
def HasLocalComparison : Prop :=
  letI := (e).embedding.toAlgebra
  letI := D.similitudeSubfieldField t.rational hD
  ∀ η : (T).space, Function.Injective η.val → Submodule.span QW (Set.range η.val) = ⊤ →
    (∀ x z, η.val ((T).Φ x) ((T).F z) = (T).σ (η.val x z)) →
    ∃ (d : QWˣ) (z : (ℚ_[p] ⊗[ℚ] F)ˣ),
      Algebra.TensorProduct.map (AlgHom.id ℚ_[p] ℚ_[p]) (c) z.val = z.val ∧
      ∀ x y, η.val x (localPullAction Δ ρ z.val (P₀ (η.val y))) = d.val * (e).embedding (H x y)

include hm in
omit [IsScalarTower E K A] in
private theorem translated_local :
    letI := (e).embedding.toAlgebra
    letI := D.similitudeSubfieldField t.rational hD
    ∀ η : (T).space, (∀ a : F, ∀ x z, returned (w) η.val (x * (1 ⊗ₜ[ℚ] (a : A))) z =
      returned (w) η.val x (Δ.pull p k B B (ρ a).asHom z)) →
    ∀ (u : ℚ_[p] ⊗[ℚ] F) x z, η.val (translatedAction (w) (j) (enlarge J u) x) z =
      η.val x (localPullAction Δ ρ u z) := by
  let := (e).embedding.toAlgebra
  let := D.similitudeSubfieldField t.rational hD
  intro η hr u x z
  induction u using TensorProduct.inductionOn with
  | add a b ha hb =>
    unfold translatedAction at *
    simp only [map_add, mul_add, add_mul, LinearMap.add_apply, ha, hb]
  | tmul a b =>
    have he : enlarge J (a ⊗ₜ[ℚ] b) = algebraMap ℚ_[p] J a • ((1 : J) ⊗ₜ[ℚ] b) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl
    have hb := translatedAction_apply (w) (j) (η := η.val) b (Δ.pull p k B B (ρ b).asHom) (hr b) x z
    unfold translatedAction at *
    rw [he, map_smul, mul_smul_comm, smul_mul_assoc, map_smul, ← IsScalarTower.algebraMap_smul QW,
      LinearMap.smul_apply, hb, localPullAction_tmul, LinearMap.smul_apply, map_smul]
    exact congrArg (· • _) ((e).scalars a)

include hm hv in
theorem hasLocalComparison (hreg : IsRegularRational D t.rational)
    (hi : IsWeilDual B Y Δ i) (hlam : Y.IsRationalPolarization P lam)
    (hπ : Y.rationalPullback P Y π.asHom lam = ((R).multiplier t.rational).val • lam)
    (halt : AlternatingFrame (Δ := Δ) i lam)
    (hc : ∀ a : K, ρ (algebraMap K (F) a) = action (algebraMap K A a))
    (hg : ρ ⟨(g).val, Algebra.self_mem_adjoin_singleton _ _⟩ = π)
    (hl : ∀ a, comp0 _ _ _ (action a).asHom lam =
      comp0 _ _ _ lam (Y.rationalMap P Y (action ((starA) a)).asHom))
    (hr : ∀ x y : F, (R) (x : A) = (y : A) → comp0 _ _ _ (ρ x).asHom lam =
      comp0 _ _ _ lam (Y.rationalMap P Y (ρ y).asHom)) :
    HasLocalComparison C U t Δ i lam action π ρ hD := by
  let := (e).embedding.toAlgebra
  let := D.similitudeSubfieldField t.rational hD
  intro η hin hs hT
  obtain ⟨q⟩ := nonempty_polarization C U t hm hv Δ i lam action π hi hlam hπ η hin hs hT
  let := q.perfect
  have hη := returned_right U t hD hm Δ action π ρ hc hg η
  have hal : q.B.IsAlt := descended_alt η.val (P₀) q.d q.B q.pairing halt
  have hleft (a : A) (x y : V) : q.B ((1 ⊗ₜ[ℚ] a) * x) y = q.B x ((1 ⊗ₜ[ℚ] (starA) a) * y) :=
    q.adjoint _ _ (frameOperator_adjoint i lam hi _ _ (hl a))
      (η.property.1 a x) (η.property.1 _ y)
  have hright (a : F) (x y : V) : returnedForm (w) q.B (x * (1 ⊗ₜ[ℚ] (a : A))) y =
      returnedForm (w) q.B x (y * (1 ⊗ₜ[ℚ] (R) (a : A))) := by
    rw [returnedForm_apply, returnedForm_apply]
    exact q.adjoint _ _ (frameOperator_adjoint i lam hi _ _ (hr a ((c) a) rfl))
      (hη a x) (hη ((c) a) y)
  have hcomm (a : F) := translatedAction_commute (w) (j) (η := η.val) (T).Φ a
    (Δ.pull p k B B (ρ a).asHom) (T).F (T).σ hin (T).ontoF (hη a)
    (fun z => (Δ.realization.rationalMap_intertwines
      (virtualTowerMap p k (X := B) (Y := B) (ρ a).asHom) z).symm) hT
  obtain ⟨z, hz, he⟩ := exists_local_unit C U t hm hD hreg q.B hal (left_extend C U q.B hleft)
    hright q.law.step hcomm
  refine ⟨q.d, z, hz, fun x y => ?_⟩
  rw [← translated_local U t hm Δ action π ρ hD η hη, q.pairing, ← hal.neg_eq, he,
    (D.harrisHodgePELFormBaseChange_isAlt C J).neg_eq]
  rfl

end VirtualWitt
end Langlands.Shimura.PEL.KottwitzPointCount
