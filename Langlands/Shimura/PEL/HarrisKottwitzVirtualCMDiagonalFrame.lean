import Langlands.Shimura.PEL.HarrisKottwitzVirtualPairedFrame
import Langlands.Shimura.PEL.HarrisKottwitzVirtualProjectedFrobenius
import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMProjected

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 50000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open scoped TensorProduct
open KottwitzLocal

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
    [Module.Finite ℚ A]
private local instance (R : PadicField.{0} p) : CharZero R.Carrier :=
  Algebra.charZero_of_charZero (Padic p) R.Carrier
variable (U : FrobeniusExtension.{0} p r) (t : KottwitzTriple D p U.field.Carrier)
    (hm : t.HasMatchingNorm (U.frobenius.restrictScalars ℚ) r (U.embedding.restrictScalars ℚ))
    {Z : VirtualReference C P v r hAway t.rational} {hD : D.IsDivision}
    {I : RationalIdempotentImage (Z.diagonalEnd hD)}
local notation "κ" => LocalResidueClosure v.1
local notation "F" => D.similitudeSubfield t.rational
local notation "J" => U.field.Carrier
local notation "w" => t.normConjugator U hm

open VirtualWitt VirtualDatum
namespace DiagonalIsogeny
variable {B : AbelianScheme (Spec (.of (LocalResidueClosure v.1)))}
    {α : (D.similitudeSubfield t.rational) →+* End0 B}
    (e : Z.DiagonalIsogeny hD I B α)
    [CharP (LocalResidueClosure v.1) p] [PerfectRing (LocalResidueClosure v.1) p]
    [IsAlgClosed (LocalResidueClosure v.1)]
    (Δ : VirtualDieudonne p (LocalResidueClosure v.1))
    {b : VirtualChange (D := D) t.rational}
    (q : PairedFrame C U t Δ (weilTowerIso P Z.X.dualWitness Δ)
      (Z.X.changeForm (Z.ρ b.val.val)) Z.X.action Z.X.frobenius)
local notation "X" => Z.X.abelian
local notation "QW" => FractionRing (WittVector p κ)
local notation "S" => (Δ.realization.obj ((X).pDivisibleGroup p)).RationalSpace
local notation "T" => (Δ.realization.obj (B.pDivisibleGroup p)).RationalSpace
local notation "f" => dualRepresentation Δ (X) (AlgHom.id ℚ (End0 (X)))
local notation "η" => returned (w) q.η.val
local notation "j" => VirtualForms.inclusion D t.rational J
local notation "ε" => (unramified U κ).embedding
local notation "H" => D.harrisHodgePELFormBaseChange C J
private local instance : Algebra J QW := (ε).toAlgebra

/-- The paired frame returned to the original coordinates and projected to
an isogenous model of the diagonal factor. -/
def cmFrame : (J ⊗[ℚ] F) →ₗ[J] Module.Dual QW T := e.projected Δ (η)

omit [IsScalarTower ℚ K A] in
private theorem cmLeft (a : A) (x : J ⊗[ℚ] A) :
    f (Z.X.action a) ((η) x) = (η) ((1 ⊗ₜ[ℚ] a) * x) := by
  apply LinearMap.ext
  intro y
  exact (returned_left (w) q.η.val (1 ⊗ₜ[ℚ] a) (Δ.pull p κ (X) (X) (Z.X.action a).asHom)
    (q.η.property.1 a) x y).symm

private theorem cmRight (hd : D.IsDivision) (a : F) (x : J ⊗[ℚ] A) :
    f (Z.ρ a) ((η) x) = (η) (x * (1 ⊗ₜ[ℚ] (a : A))) := by
  apply LinearMap.ext
  intro y
  exact (returned_right U t hd hm Δ Z.X.action Z.X.frobenius Z.ρ Z.centre Z.generator q.η a x y).symm

local notation "ξ" => e.cmFrame U t hm Δ q

/-- The right action restricts to the action on the diagonal summand. -/
theorem cmFrame_action (a : F) (z : J ⊗[ℚ] F) (y : T) :
    (ξ) (z * (1 ⊗ₜ[ℚ] a)) y = (ξ) z (Δ.pull p κ B B (α a).asHom y) :=
  e.projected_action Δ (η) (cmRight U t hm Δ q hD) a z y

theorem cmFrame_separates (hreg : IsRegularRational D t.rational) (y : T)
    (hy : ∀ a : F, (ξ) (1 ⊗ₜ[ℚ] a) y = 0) : y = 0 := by
  apply e.projected_separates Δ (η) (cmLeft U t hm Δ q) (cmRight U t hm Δ q hD) hreg
    (returned_injective (w) q.η.val q.injective) _ y hy
  rw [returned_range, q.span]

theorem cmFrame_frobenius (a : ReturnedFactors U t hm) (m : F) (y : T) :
    (ξ) (a.frob.val * (1 ⊗ₜ[ℚ] m)) ((Δ.realization.obj (B.pDivisibleGroup p)).rationalFrobenius y) =
      WittVector.FractionRing.frobenius p κ ((ξ) (1 ⊗ₜ[ℚ] m) y) :=
  a.projected_frobenius U t hm Δ e.project hD q.η.val q.frobenius m y

theorem cmFrame_translate (a : A) (x : J ⊗[ℚ] F) :
    ((ξ) x).comp (Δ.pull p κ B (X) (e.translated a)) =
      q.η.val ((1 ⊗ₜ[ℚ] a) * j x * (w).inv) := by
  have hu := (congrArg (Δ.pull p κ B (X)) (e.embed_translate a)).trans
    (Δ.pull_comp e.embed (Z.X.action a).asHom)
  refine (congrArg (fun g => ((ξ) x).comp g) hu).trans (Eq.trans ?_
    ((cmLeft U t hm Δ q a (j x)).trans (returned_apply (w) q.η.val _)))
  apply LinearMap.ext
  intro y
  exact e.projected_embed Δ (η) (cmLeft U t hm Δ q) (cmRight U t hm Δ q hD) x
    (Δ.pull p κ (X) (X) (Z.X.action a).asHom y)

variable (W : DualWitness B)
local notation "i" => weilTowerIso P W Δ
local notation "μ" => Z.X.changeForm (Z.ρ b.val.val)

theorem cmFrame_pullback (a : A) (x y : J ⊗[ℚ] F) :
    framePairing (Δ := Δ) (i) (W.rationalPullback P Z.X.dualWitness (e.translated a) (μ))
      ((ξ) x) ((ξ) y) = q.d.val * ε (H ((1 ⊗ₜ[ℚ] a) * j x * (w).inv) ((1 ⊗ₜ[ℚ] a) * j y * (w).inv)) := by
  have h₁ := framePairing_pullback _ _ (isWeilDual_weilTowerIso P W Δ)
    (isWeilDual_weilTowerIso P Z.X.dualWitness Δ) (e.translated a) (μ) ((ξ) x) ((ξ) y)
  have h₂ := congrArg₂ (framePairing (Δ := Δ) (weilTowerIso P Z.X.dualWitness Δ) (μ))
    (e.cmFrame_translate U t hm Δ q a x) (e.cmFrame_translate U t hm Δ q a y)
  exact h₁.trans (h₂.trans (q.pairing _ _))

omit [Module.Finite ℚ A] [CharP (LocalResidueClosure v.1) p] [PerfectRing (LocalResidueClosure v.1) p]
  [IsAlgClosed (LocalResidueClosure v.1)] in
private theorem translated_change (a : A) (z : F) :
    W.rationalPullback P Z.X.dualWitness (e.translated a) (Z.X.changeForm (Z.ρ z)) =
      comp0 _ _ _ (α z).asHom
        (W.rationalPullback P Z.X.dualWitness (e.translated a) Z.X.polarization) := by
  let g := W.rationalMap P Z.X.dualWitness (e.translated a)
  have ht := (comp0_assoc (e.translated a) (Z.ρ z).asHom Z.X.polarization).symm.trans
    ((congrArg (fun l => comp0 _ _ _ l Z.X.polarization) (e.translated_equivariant a z).symm).trans
      (comp0_assoc (α z).asHom (e.translated a) Z.X.polarization))
  exact (congrArg (fun l => comp0 _ _ _ l g) ht).trans
    (comp0_assoc (α z).asHom (comp0 _ _ _ (e.translated a) Z.X.polarization) g)

private theorem cmFrame_comp (z : F) (lam : Hom0 B (W.dual P)) (x y : J ⊗[ℚ] F) :
    framePairing (Δ := Δ) (i) (comp0 _ _ _ (α z).asHom lam) ((ξ) x) ((ξ) y) =
    framePairing (Δ := Δ) (i) lam ((ξ) (x * (1 ⊗ₜ[ℚ] z))) ((ξ) y) := by
  let u := extendDualLift QW (weilDualLift (Δ := Δ) (i)) ((ξ) y)
  have he := DFunLike.congr_fun (Δ.pull_comp (α z).asHom lam) u
  exact (congrArg ((ξ) x) he).trans
    (e.cmFrame_action U t hm Δ q z x (frameOperator (Δ := Δ) (i) lam ((ξ) y))).symm

/-- If the original translated pullback has factor `c` relative to `lam`,
the rational change introduces the additional factor `b` in the first input. -/
theorem cmFrame_factor (a : A) (c : F) (lam : Hom0 B (W.dual P))
    (hc : W.rationalPullback P Z.X.dualWitness (e.translated a) Z.X.polarization =
      comp0 _ _ _ (α c).asHom lam) (x y : J ⊗[ℚ] F) :
    framePairing (Δ := Δ) (i) lam ((ξ) (x * (1 ⊗ₜ[ℚ] (b.val.val * c)))) ((ξ) y) =
      q.d.val * ε (H ((1 ⊗ₜ[ℚ] a) * j x * (w).inv) ((1 ⊗ₜ[ℚ] a) * j y * (w).inv)) := by
  have he := (e.translated_change U t W a b.val.val).trans
    (congrArg (comp0 _ _ _ (α b.val.val).asHom) hc)
  have ht : x * (1 ⊗ₜ[ℚ] b.val.val) * (1 ⊗ₜ[ℚ] c) = x * (1 ⊗ₜ[ℚ] (b.val.val * c)) := by
    rw [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  refine Eq.trans (Eq.symm ?_) (e.cmFrame_pullback U t hm Δ q W a x y)
  refine (congrArg (fun l => framePairing (Δ := Δ) (i) l ((ξ) x) ((ξ) y)) he).trans ?_
  refine (e.cmFrame_comp U t hm Δ q W b.val.val _ x y).trans ?_
  refine (e.cmFrame_comp U t hm Δ q W c lam _ y).trans ?_
  exact congrArg (fun z => framePairing (Δ := Δ) (i) lam ((ξ) z) ((ξ) y)) ht

end DiagonalIsogeny
end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
