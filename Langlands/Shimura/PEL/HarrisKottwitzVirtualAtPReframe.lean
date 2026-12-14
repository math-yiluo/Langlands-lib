import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPComparison
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPRepresentative
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPTransport

/-! # From a local comparison to an actual rational change of form -/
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
open AlgebraInvolution hiding map_mul map_one
namespace VirtualWitt
open VirtualDatum
open private VirtualDatum.frameOperator_eq from Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPFrame

section LocalAction
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    {P : Prerequisites.{0}} {B : AbelianScheme (Spec (CommRingCat.of k))}
    {Y : DualWitness B} (Δ : VirtualDieudonne p k)
    (i : (Y.dual P).pDivisibleGroup p ≅ (B.pDivisibleGroup p).dual Δ.exactness)
    (lam : Hom0 B (Y.dual P)) {F : Type} [CommRing F] [Algebra ℚ F]
    (ρ : F →+* End0 B) (c : F →ₐ[ℚ] F)
local notation "QW" => FractionRing (WittVector p k)
local notation "M" => Δ.realization.obj (B.pDivisibleGroup p)

/-- The factorization by a norm writes the local operator as a pullback
of the rationally changed polarization. -/
theorem local_operator (hi : IsWeilDual B Y Δ i)
    (h : ∀ b, comp0 _ _ _ (ρ (c b)).asHom lam = comp0 _ _ _ lam (Y.rationalMap P Y (ρ b).asHom))
    (b : F) (z : (ℚ_[p] ⊗[ℚ] F)ˣ) :
    letI := Δ.charP
    letI := Δ.perfect
    let u := localReframe Δ ρ z
    ∀ φ : Module.Dual QW (M).RationalSpace,
      u (frameOperator i (comp0 _ _ _ (ρ b).asHom lam) (u.dualMap φ)) =
        localPullAction Δ ρ ((1 ⊗ₜ[ℚ] b) * Algebra.TensorProduct.map (AlgHom.id ℚ_[p] ℚ_[p]) c z.val * z.val)
          (frameOperator i lam φ) := by
  let := Δ.charP
  let := Δ.perfect
  intro u φ
  have ht (ψ : Module.Dual QW (M).RationalSpace) :
      frameOperator i (comp0 _ _ _ (ρ b).asHom lam) ψ =
        localPullAction Δ ρ (1 ⊗ₜ[ℚ] b) (frameOperator i lam ψ) := by
    rw [localPullAction_tmul, map_one, one_smul]
    unfold frameOperator
    rw [Δ.pull_comp]
    rfl
  change localPullAction Δ ρ z.val (frameOperator i _ (φ.comp (localPullAction Δ ρ z.val))) = _
  rw [ht, localPullAction_adjoint Δ ρ i lam c hi h, mul_comm _ z.val, map_mul, map_mul,
    Module.End.mul_apply, Module.End.mul_apply]

end LocalAction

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
variable {k : Type} [Field k] [CharP k p] [PerfectRing k p] [IsAlgClosed k]
local notation "QW" => FractionRing (WittVector p k)
local notation "σ" => WittVector.FractionRing.frobenius p k
local notation "e" => unramified U k
variable {P : Prerequisites.{0}} {B : AbelianScheme (Spec (CommRingCat.of k))}
    {Y : DualWitness B} (Δ : VirtualDieudonne p k)
    (i : (Y.dual P).pDivisibleGroup p ≅ (B.pDivisibleGroup p).dual Δ.exactness)
    (lam : Hom0 B (Y.dual P)) (action : A →ₐ[ℚ] End0 B) (π : End0 B)
    (ρ : D.similitudeSubfield t.rational →+* End0 B) (hD : D.IsDivision)
local notation "F" => D.similitudeSubfield t.rational
local notation "M" => Δ.realization.obj (B.pDivisibleGroup p)
local notation "S" => (M).RationalSpace
local notation "T" => operators U t.delta Δ action π
local notation "P₀" => frameOperator (Δ := Δ) i lam
local notation "c" => VirtualChange.conjugation D t.rational hD

/-- An injective spanning comparison satisfying the one-step Frobenius law. -/
def HasFrobeniusFrame : Prop :=
  letI := (e).embedding.toAlgebra
  ∃ η : (T).space, Function.Injective η.val ∧ Submodule.span QW (Set.range η.val) = ⊤ ∧
    ∀ x z, η.val ((T).Φ x) ((T).F z) = (T).σ (η.val x z)

theorem exists_virtual_frame (hi : IsWeilDual B Y Δ i)
    (hr : ∀ x y : F, (R) (x : A) = (y : A) → comp0 _ _ _ (ρ x).asHom lam =
      comp0 _ _ _ lam (Y.rationalMap P Y (ρ y).asHom))
    (ha : ∀ b a, comp0 _ _ _ (action a).asHom (ρ b).asHom = comp0 _ _ _ (ρ b).asHom (action a).asHom)
    (hπ : ∀ b, comp0 _ _ _ π.asHom (ρ b).asHom = comp0 _ _ _ (ρ b).asHom π.asHom)
    (hc : HasLocalComparison C U t Δ i lam action π ρ hD)
    (hf : HasFrobeniusFrame U t Δ action π) :
    ∃ b : VirtualChange (D := D) t.rational, IsVirtualFrame (C := C) U B Y Δ t.delta action π
      (comp0 _ _ _ (ρ b.val.val).asHom lam) := by
  let := (e).embedding.toAlgebra
  let := D.similitudeSubfieldField t.rational hD
  obtain ⟨η, hin, hs, hF⟩ := hf
  obtain ⟨d, a, hfix, he⟩ := hc η hin hs hF
  obtain ⟨b, z, hz⟩ := VirtualChange.representedAtP (p := p) (γ := t.rational) hD a hfix
  let u := localReframe Δ ρ z
  let ξ := u.dualMap.toLinearMap.toAddMonoidHom.comp η.val.toAddMonoidHom
  refine ⟨b, i, (e).embedding, ξ, d, hi, (e).scalars, (e).equivariant, (e).periodic,
    u.dualMap.injective.comp hin, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Submodule.span QW (Set.range (u.dualMap.toLinearMap ∘ η.val)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, hs, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr u.dualMap.surjective
  · intro l x
    change u.dualMap (η.val (l • x)) = _
    rw [map_smul, ← IsScalarTower.algebraMap_smul QW, map_smul]
    rfl
  · intro x y s
    exact (η.property.1 x y (u s)).trans (congrArg (η.val y)
      (localPullAction_commute Δ ρ z.val (action x).asHom (fun t => ha t x) s))
  · intro x s
    change η.val _ (u ((M).rationalFrobenius s)) = _
    have h : u ((M).rationalFrobenius s) = (M).rationalFrobenius (u s) :=
      localPullAction_frobenius Δ ρ z.val s
    rw [h]
    exact hF x (u s)
  · intro x s
    change η.val _ (u (Δ.pull p k B B π.asHom s)) = _
    have h : u (Δ.pull p k B B π.asHom s) = Δ.pull p k B B π.asHom (u s) :=
      (localPullAction_commute Δ ρ z.val π.asHom hπ s).symm
    rw [h]
    exact η.property.2 x (u s)
  · intro y
    obtain ⟨l, f, hl⟩ := exists_scaled_dual QW (ξ y)
    have h (s : (M).X) : algebraMap (WittVector p k) QW (f s) = l.val * ξ y (1 ⊗ₜ[WittVector p k] s) := by
      have hh := DFunLike.congr_fun hl (1 ⊗ₜ[WittVector p k] s)
      change f s • (1 : QW) = _ at hh
      rw [Algebra.smul_def, mul_one] at hh
      exact hh
    refine ⟨l, f, h, fun x => ?_⟩
    let lam' := comp0 _ _ _ (ρ b.val.val).asHom lam
    change η.val x (u (Δ.pull p k B (Y.dual P) lam' (1 ⊗ₜ[WittVector p k] weilDualLift (Δ := Δ) i f))) = _
    rw [VirtualDatum.frameOperator_eq i lam' (ξ y) l f h, map_smul, map_smul]
    have hu := local_operator Δ i lam ρ (c) hi (fun b => hr _ b (D.involution.involutive b.val))
      b.val.val z (η.val y)
    rw [← hz] at hu
    change l.val • η.val x (u (frameOperator i lam' (u.dualMap (η.val y)))) = _
    rw [hu, he, smul_eq_mul, mul_assoc]

end VirtualWitt
end Langlands.Shimura.PEL.KottwitzPointCount
