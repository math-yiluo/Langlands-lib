import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPFrame

/-! # Fixed rational frames of a polarized virtual object -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

open Langlands.GroupScheme.Cartier Langlands.GroupScheme.Cartier.FiniteDual
open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation KottwitzLocal
open scoped TensorProduct

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}

variable {h : RationalProfiniteIntegerAdeleComparison}
  (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})

local notation "Af" => PrimeToFiniteAdeles p
local notation "κ" => LocalResidueClosure v.1
local notation "pt" => Over.mk (traitAwayPoint v).hom
local notation "R" => D.rationalInvolution

namespace VirtualDatum

variable (X : VirtualDatum C P v r)

local notation "act" => Tate.rationalHomMap pt (fun m => m.Coprime p)
local notation "weil" => awayAdelicWeilAlongHom0BilinearMap P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability X.dualWitness.hasDual
  X.dualWitness.geometry X.dualWitness.inverseBundle X.dualWitness.evaluation compatibility
  pt X.polarization hAway

/-- An adelic comparison with a fixed trivialization of the twist. -/
structure AwayComparison (γ : (R).PrimeToPoints p) where
  η : letI := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp pt hAway
      (Af ⊗[ℚ] A) ≃ₗ[Af] Tate.RationalAway X.abelian pt p
  s : letI := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((pt).left, ⊤) hAway
      TateTwist.Divisibility.RationalAway Γ((pt).left, ⊤) p ≃ₗ[Af] Af
  action : ∀ a x, act (X.action a).asHom (η x) = η ((1 ⊗ₜ[ℚ] a) * x)
  frobenius : ∀ x, act X.frobenius.asHom (η x) = η (x * (γ.val.1 : Af ⊗[ℚ] A))
  pairing : ∀ x y, s (weil (η x) (η y)) = D.harrisHodgePELFormBaseChange C Af x y

variable {X hAway compatibility}

theorem changeForm_one : X.changeForm 1 = X.polarization := by
  change comp0 _ _ _ (id0 X.abelian) X.polarization = _
  rw [id0_comp0]

theorem MatchesAway.comparison {γ : (R).PrimeToPoints p}
    (hm : X.MatchesAway hAway compatibility γ (fun _ => 1)) :
    Nonempty (X.AwayComparison hAway compatibility γ) := by
  obtain ⟨η, s, ha, hf, hp⟩ := hm
  refine ⟨η, s, ha, hf, fun x y => ?_⟩
  apply RestrictedProduct.ext
  intro w
  have hw := hp w x y
  simp only [changeForm_one] at hw
  exact hw

theorem AwayComparison.matches {γ : (R).PrimeToPoints p}
    (e : X.AwayComparison hAway compatibility γ) :
    X.MatchesAway hAway compatibility γ (fun _ => 1) := by
  refine ⟨e.η, e.s, e.action, e.frobenius, fun w x y => ?_⟩
  simp only [changeForm_one, e.pairing]

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable {d : ℕ} (U : FrobeniusExtension.{0} p d)
section
variable {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  (B : AbelianScheme (Spec (CommRingCat.of k))) (Y : DualWitness B)
  (Δ : VirtualDieudonne p k)
local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A
local notation "G" => B.pDivisibleGroup p
local notation "Gd" => (Y.dual P).pDivisibleGroup p
local notation "W" => WittVector p k
local notation "QW" => FractionRing W
local notation "M" => Δ.realization.obj G
local notation "S" => (M).RationalSpace
local notation "σ" => WittVector.FractionRing.frobenius p k
local notation "pullX" => Δ.pull p k B B

set_option synthInstance.maxHeartbeats 300000

/-- A comparison on the rational dual Dieudonné module. The extension degree
controls the fixed field and descent, even when it is presented differently
from the period of the virtual datum. -/
structure CrystalFrame (δ : (R).Points J) (action₀ : A →ₐ[ℚ] End0 B)
    (π : End0 B) (μ : Hom0 B (Y.dual P)) where
  i : Gd ≅ (G).dual Δ.exactness
  ι : J →+* QW
  η : V →+ Module.Dual QW S
  scale : QWˣ
  weilDual : IsWeilDual B Y Δ i
  scalars : ∀ a : ℚ_[p], ι (algebraMap ℚ_[p] J a) = DieudonneModule.padicToWittFraction p k a
  sigma : ∀ a, ι (U.frobenius a) = σ (ι a)
  fixed : ∀ z, z ∈ ι.range ↔ σ^[d] z = z
  inj : Function.Injective η
  span : Submodule.span QW (Set.range η) = ⊤
  smul : ∀ (a : J) x, η (a • x) = ι a • η x
  action : ∀ (a : A) (x : V) (z : S), η ((1 ⊗ₜ[ℚ] a) * x) z = η x (pullX (action₀ a).asHom z)
  phi : ∀ (x : V) (z : S), η (virtualPhi U δ x) ((M).rationalFrobenius z) = σ (η x z)
  descent : ∀ (x : V) (z : S), η ((virtualPhi U δ)^[d] x) (pullX π.asHom z) = η x z
  pairing : ∀ x y, η x (frameOperator i μ (η y)) =
              (scale : QW) * ι (D.harrisHodgePELFormBaseChange C J x y)

open private frameOperator_eq from Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPFrame

variable {U B Y Δ} {action₀ : A →ₐ[ℚ] End0 B}
    {π : End0 B} {μ : Hom0 B (Y.dual P)}

theorem IsVirtualFrame.comparison {δ : D.rationalInvolution.Points U.field.Carrier}
    (hm : IsVirtualFrame (C := C) U B Y Δ δ action₀ π μ) :
    Nonempty (CrystalFrame (C := C) U B Y Δ δ action₀ π μ) := by
  obtain ⟨i, ι, η, c, hi, hι, hσ, hr, hinj, hspan, hlin, ha, hf, hp, hμ⟩ := hm
  refine ⟨i, ι, η, c, hi, hι, hσ, hr, hinj, hspan, hlin, ha, hf, hp, fun x y => ?_⟩
  obtain ⟨b, m, hb, he⟩ := hμ y
  apply mul_left_cancel₀ b.ne_zero
  rw [← smul_eq_mul, ← map_smul, ← frameOperator_eq i μ _ b m hb, ← mul_assoc]
  exact he x

theorem CrystalFrame.matches {δ : D.rationalInvolution.Points U.field.Carrier}
    (e : CrystalFrame (C := C) U B Y Δ δ action₀ π μ) :
    IsVirtualFrame (C := C) U B Y Δ δ action₀ π μ := by
  refine ⟨e.i, e.ι, e.η, e.scale, e.weilDual, e.scalars, e.sigma, e.fixed, e.inj,
    e.span, e.smul, e.action, e.phi, e.descent, fun y => ?_⟩
  obtain ⟨a, l, hl⟩ := exists_scaled_dual QW (e.η y)
  have he : ∀ z, algebraMap W QW (l z) = (a : QW) * e.η y (1 ⊗ₜ[W] z) := by
    intro z
    have hh := DFunLike.congr_fun hl (1 ⊗ₜ[W] z)
    change l z • (1 : QW) = _ at hh
    rw [Algebra.smul_def, mul_one] at hh
    exact hh
  refine ⟨a, l, he, fun x => ?_⟩
  change e.η x (Δ.pull p k B (Y.dual P) μ
    (1 ⊗ₜ[W] weilDualLift e.i l)) = _
  rw [frameOperator_eq e.i μ _ a l he, map_smul, e.pairing, smul_eq_mul, mul_assoc]

end

local notation "J" => U.field.Carrier

/-- The chosen crystalline frame of the unchanged polarization. -/
abbrev CrystalComparison (X : VirtualDatum C P v r) (Δ : VirtualDieudonne p κ)
    (δ : (R).Points J) :=
  letI := Δ.charP
  letI := Δ.perfect
  CrystalFrame (C := C) U X.abelian X.dualWitness Δ δ X.action X.frobenius X.polarization

theorem MatchesAtP.comparison {U₀ : FrobeniusExtension.{0} p r}
    {Δ : VirtualDieudonne p (LocalResidueClosure v.1)}
    {δ : D.rationalInvolution.Points U₀.field.Carrier}
    (hm : X.MatchesAtP U₀ Δ δ 1) :
    Nonempty (CrystalComparison U₀ X Δ δ) := by
  let := Δ.charP
  let := Δ.perfect
  unfold MatchesAtP at hm
  rw [changeForm_one] at hm
  exact IsVirtualFrame.comparison hm

theorem CrystalComparison.matches {U₀ : FrobeniusExtension.{0} p r}
    {Δ : VirtualDieudonne p (LocalResidueClosure v.1)}
    {δ : D.rationalInvolution.Points U₀.field.Carrier}
    (e : CrystalComparison U₀ X Δ δ) : X.MatchesAtP U₀ Δ δ 1 := by
  let := Δ.charP
  let := Δ.perfect
  unfold MatchesAtP
  rw [changeForm_one]
  exact CrystalFrame.matches e

end VirtualDatum
end Langlands.Shimura.PEL.KottwitzPointCount
