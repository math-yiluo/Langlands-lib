import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPReference
import Langlands.Shimura.PEL.HarrisKottwitzVirtualFramePullback

/-! # A rational local change with its comparison frame -/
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

/-- A linear frame satisfying the action, descent, Frobenius and comparison
laws, with the fixed unramified embedding. -/
structure PairedFrame where
  η : letI := (e).embedding.toAlgebra
      (T).space
  d : QWˣ
  injective : Function.Injective η.val
  span : Submodule.span QW (Set.range η.val) = ⊤
  frobenius : letI := (e).embedding.toAlgebra
              ∀ x z, η.val ((T).Φ x) ((T).F z) = (T).σ (η.val x z)
  pairing : ∀ x y, framePairing (Δ := Δ) i lam (η.val x) (η.val y) = d.val * (e).embedding (H x y)

omit [IsScalarTower ℚ K A] in
theorem PairedFrame.isVirtualFrame (hi : IsWeilDual B Y Δ i)
    (q : PairedFrame C U t Δ i lam action π) :
    IsVirtualFrame (C := C) U B Y Δ t.delta action π lam := by
  let := (e).embedding.toAlgebra
  let ξ := q.η.val
  refine ⟨i, (e).embedding, ξ.toAddMonoidHom, q.d, hi, (e).scalars, (e).equivariant,
    (e).periodic, q.injective, q.span, ?_, q.η.property.1, q.frobenius, q.η.property.2, ?_⟩
  · intro a x
    change ξ (a • x) = _
    rw [map_smul, ← IsScalarTower.algebraMap_smul QW]
    rfl
  · intro y
    obtain ⟨l, f, hl⟩ := exists_scaled_dual QW (ξ y)
    have h (s : (M).X) : algebraMap (WittVector p k) QW (f s) = l.val * ξ y (1 ⊗ₜ[WittVector p k] s) := by
      have hh := DFunLike.congr_fun hl (1 ⊗ₜ[WittVector p k] s)
      change f s • (1 : QW) = _ at hh
      rw [Algebra.smul_def, mul_one] at hh
      exact hh
    refine ⟨l, f, h, fun x => ?_⟩
    change ξ x (Δ.pull p k B (Y.dual P) lam (1 ⊗ₜ[WittVector p k] weilDualLift (Δ := Δ) i f)) = _
    rw [VirtualDatum.frameOperator_eq i lam (ξ y) l f h, map_smul, smul_eq_mul, mul_assoc]
    exact congrArg (l.val * ·) (q.pairing x y)

theorem exists_pairedFrame (hi : IsWeilDual B Y Δ i)
    (hr : ∀ x y : F, (R) (x : A) = (y : A) → comp0 _ _ _ (ρ x).asHom lam =
      comp0 _ _ _ lam (Y.rationalMap P Y (ρ y).asHom))
    (ha : ∀ b a, comp0 _ _ _ (action a).asHom (ρ b).asHom = comp0 _ _ _ (ρ b).asHom (action a).asHom)
    (hπ : ∀ b, comp0 _ _ _ π.asHom (ρ b).asHom = comp0 _ _ _ (ρ b).asHom π.asHom)
    (hc : HasLocalComparison C U t Δ i lam action π ρ hD)
    (hf : HasFrobeniusFrame U t Δ action π) :
    ∃ b : VirtualChange (D := D) t.rational, Nonempty (PairedFrame C U t Δ i
      (comp0 _ _ _ (ρ b.val.val).asHom lam) action π) := by
  let := (e).embedding.toAlgebra
  let := D.similitudeSubfieldField t.rational hD
  obtain ⟨η, hin, hs, hF⟩ := hf
  obtain ⟨d, a, hfix, he⟩ := hc η hin hs hF
  obtain ⟨b, z, hz⟩ := VirtualChange.representedAtP (p := p) (γ := t.rational) hD a hfix
  let u := localReframe Δ ρ z
  let ξ := (u.dualMap.toLinearMap.restrictScalars J).comp η.val
  have hξ : ξ ∈ (T).space := by
    constructor
    · intro x y s
      exact (η.property.1 x y (u s)).trans (congrArg (η.val y)
        (localPullAction_commute Δ ρ z.val (action x).asHom (fun t => ha t x) s))
    · intro x s
      change η.val _ (u (Δ.pull p k B B π.asHom s)) = _
      have h : u (Δ.pull p k B B π.asHom s) = Δ.pull p k B B π.asHom (u s) :=
        (localPullAction_commute Δ ρ z.val π.asHom hπ s).symm
      rw [h]
      exact η.property.2 x (u s)
  refine ⟨b, ⟨⟨⟨ξ, hξ⟩, d, u.dualMap.injective.comp hin, ?_, ?_, ?_⟩⟩⟩
  · change Submodule.span QW (Set.range (u.dualMap.toLinearMap ∘ η.val)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, hs, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr u.dualMap.surjective
  · intro x s
    change η.val _ (u ((M).rationalFrobenius s)) = _
    have h : u ((M).rationalFrobenius s) = (M).rationalFrobenius (u s) :=
      localPullAction_frobenius Δ ρ z.val s
    rw [h]
    exact hF x (u s)
  · intro x y
    let lam' := comp0 _ _ _ (ρ b.val.val).asHom lam
    have hu := local_operator Δ i lam ρ (c) hi (fun b => hr _ b (D.involution.involutive b.val))
      b.val.val z (η.val y)
    rw [← hz] at hu
    change η.val x (u (frameOperator i lam' (u.dualMap (η.val y)))) = _
    rw [hu, he]

end VirtualWitt

namespace VirtualReference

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
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
local notation "κ" => LocalResidueClosure v.1
open Langlands.CentralSimple VirtualWitt

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable [Module.Finite ℚ A] (U : FrobeniusExtension.{0} p r)
    (t : KottwitzTriple D p U.field.Carrier)
    (hm : t.HasMatchingNorm (U.frobenius.restrictScalars ℚ) r (U.embedding.restrictScalars ℚ))
private local instance : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))

variable (Z : VirtualReference C P v r hAway t.rational)
    (Δ : VirtualDieudonne p (LocalResidueClosure v.1))
open VirtualDatum
open AlgebraInvolution
include hm in
theorem exists_atP_pairedFrame (hD : D.IsDivision) (hreg : IsRegularRational D t.rational)
    (hv : (PadicAlgCl.valued p).v (U.embedding (Points.multiplier D.rationalInvolution
      U.field.Carrier t.delta).val) = (PadicAlgCl.valued p).v p)
    (halt : AlternatingFrame (P := P) (B := Z.X.abelian) (Y := Z.X.dualWitness) (Δ := Δ)
      (weilTowerIso P Z.X.dualWitness Δ) Z.X.polarization)
    (hF : letI := Δ.charP
          letI := Δ.perfect
          HasFrobeniusFrame (B := Z.X.abelian) U t Δ Z.X.action Z.X.frobenius) :
    letI := Δ.charP
    letI := Δ.perfect
    ∃ b : VirtualChange (D := D) t.rational, Nonempty (PairedFrame C U t Δ
      (weilTowerIso P Z.X.dualWitness Δ) (Z.X.changeForm (Z.ρ b.val.val)) Z.X.action Z.X.frobenius) := by
  let := Δ.charP
  let := Δ.perfect
  let i := weilTowerIso P Z.X.dualWitness Δ
  have hi := isWeilDual_weilTowerIso P Z.X.dualWitness Δ
  have hπ : Z.X.dualWitness.rationalPullback P Z.X.dualWitness Z.X.frobenius.asHom
      Z.X.polarization = (D.rationalInvolution.multiplier t.rational).val • Z.X.polarization := by
    rw [← Z.multiplier]
    exact Z.X.polarized
  have hc := hasLocalComparison (P := P) (B := Z.X.abelian) (Y := Z.X.dualWitness)
    C U t hm hv Δ i Z.X.polarization Z.X.action Z.X.frobenius
    Z.ρ hD hreg hi Z.X.isPolarization hπ halt Z.centre Z.generator Z.X.rosati Z.adjoint
  have hinter (x : D.similitudeSubfield t.rational) := (Z.commutant (Z.ρ x)).mp ⟨x, rfl⟩
  exact exists_pairedFrame (P := P) (B := Z.X.abelian) (Y := Z.X.dualWitness)
    C U t Δ i Z.X.polarization Z.X.action Z.X.frobenius Z.ρ hD hi
    Z.adjoint (fun b a => (hinter b).2 a) (fun b => (hinter b).1) hc hF

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
