import Langlands.Shimura.PEL.HarrisKottwitzCrystalTransition
import Langlands.Shimura.PEL.HarrisKottwitzTupleFrame
import Langlands.Shimura.PEL.HarrisKottwitzMarkingAtPTransport
import Langlands.Shimura.PEL.HarrisKottwitzVirtualFramePullback

/-! # Comparing a transported crystal with an integral tuple frame -/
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
    {r : ℕ}
open scoped Langlands.PrimeLocalIntegers
open Langlands.TraceFormula

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable {U : FrobeniusExtension.{0} p r}
local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A
local notation "R" => D.rationalInvolution
local notation "τ" => (U.frobenius.restrictScalars ℚ).toAlgHom
local notation "θ" => (R).pointsMap τ
open VirtualDatum CrystalPeriod
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 300000
attribute [local instance] invF invF'

variable {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    {Δ : VirtualDieudonne p k} {δ : D.rationalInvolution.Points U.field.Carrier}
local notation "QW" => FractionRing (WittVector p k)
local notation "σ" => WittVector.FractionRing.frobenius p k
local notation "H" => D.harrisHodgePELFormBaseChange C J

namespace VirtualDatum

variable {Y : AbelianScheme (Spec (CommRingCat.of k))} {Z : DualWitness Y}
    {α : A →ₐ[ℚ] End0 Y} {π : End0 Y} {ν : Hom0 Y (Z.dual P)}

/-- Normalize the Weil identification while retaining the embedding, map and scale. -/
def CrystalFrame.asPaired (c : CrystalFrame (C := C) U Y Z Δ δ α π ν) :
    PairedFrame C U Z Δ δ α π ν where
  ι := c.ι
  η := c.η
  scale := c.scale
  extends_padic := c.scalars
  sigma := c.sigma
  fixed := c.fixed
  injective := c.inj
  span := c.span
  scalar := c.smul
  left := c.action
  frobenius := c.phi
  period := c.descent
  pairing := by
    rw [← c.weilDual.eq_weilTowerIso]
    exact c.pairing

namespace PairedFrame
variable (c : PairedFrame C U Z Δ δ α π ν)
local notation "M" => Δ.realization.obj (Y.pDivisibleGroup p)
local notation "F" => crystalF M
local notation "π₁" => Δ.pull p k Y Y π.asHom

omit [PerfectRing k p] in
private theorem coordinates_phi (x : V) :
    c.η (virtualPhi U δ x) = dualF F (c.η x) := by
  apply LinearMap.ext
  intro z
  let := Δ.perfect
  obtain ⟨w, rfl⟩ := (F).surjective z
  rw [dualF_eval]
  exact c.frobenius x w

variable [Algebra U.field.Carrier (FractionRing (WittVector p k))]
  (hJ : ∀ a : U.field.Carrier, (WittVector.FractionRing.frobenius p k)^[r]
      (algebraMap U.field.Carrier (FractionRing (WittVector p k)) a) =
        algebraMap U.field.Carrier (FractionRing (WittVector p k)) a)

/-- The frame descends to the period dual by its own Frobenius and period laws. -/
def fixedCoordinates (hι : c.ι = algebraMap J QW) : V →ₗ[J] fixedDual F π₁ r hJ where
  toFun x := ⟨c.η x, by
    have he : Function.Semiconj c.η (virtualPhi U δ) (dualF F) := c.coordinates_phi
    change ((dualF F)^[r] (c.η x)).comp (π₁) = _
    rw [← he.iterate_right r x]
    exact LinearMap.ext (c.period x)⟩
  map_add' x y := Subtype.ext (map_add c.η x y)
  map_smul' a x := by
    apply Subtype.ext
    change c.η (a • x) = a • c.η x
    rw [c.scalar, hι, IsScalarTower.algebraMap_smul]

end PairedFrame
end VirtualDatum

namespace CrystalPeriod.TupleFrame

variable [IsScalarTower ℚ K A] [Algebra U.field.Carrier (FractionRing (WittVector p k))]
    {Dat : HarrisKottwitzPrimeLocalDatum D C p} {f : PrimeLocalRingOfIntegers K p →+* k}
    {X : HarrisKottwitzPrimeLocalTuple Dat P (Spec.map (CommRingCat.ofHom f))}
    {π : End0 X.abelian}
    {hJ : ∀ a : U.field.Carrier, (WittVector.FractionRing.frobenius p k)^[r]
      (algebraMap U.field.Carrier (FractionRing (WittVector p k)) a) =
        algebraMap U.field.Carrier (FractionRing (WittVector p k)) a}
    (B : TupleFrame X Δ U π hJ)
local notation "μ" => homPToHom0 p _ _ X.polarization
local notation "i₀" => weilTowerIso P X.dualWitness Δ
local notation "M" => Δ.realization.obj (X.abelian.pDivisibleGroup p)
local notation "F" => crystalF M

variable (q : ℚˣ) (c : PairedFrame C U X.dualWitness Δ δ X.rationalAction π
      ((q : ℚ) • homPToHom0 p _ _ X.polarization))
    (hι : c.ι = algebraMap U.field.Carrier (FractionRing (WittVector p k)))

/-- Write the pulled-back crystalline coordinates in the basis of the integral frame. -/
def changeOfCoordinates : V ≃ₗ[J] V := by
  let e : V →ₗ[J] V := B.frame.symm.toLinearMap.comp (c.fixedCoordinates hJ hι)
  have hinj : Function.Injective e := by
    intro x y hxy
    exact c.injective (congrArg Subtype.val (B.frame.symm.injective hxy))
  let : FiniteDimensional K A := D.finite
  let : FiniteDimensional ℚ A := Module.Finite.trans K A
  let : FiniteDimensional J V := Module.Finite.of_basis ((Module.finBasis ℚ A).baseChange J)
  exact LinearEquiv.ofBijective e ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

theorem changeOfCoordinates_apply (x : V) :
    (B.frame (B.changeOfCoordinates q c hι x)).val = c.η x :=
  congrArg Subtype.val (B.frame.apply_symm_apply (c.fixedCoordinates hJ hι x))

variable (a : (FractionRing (WittVector p k))ˣ)
    (ha : ∀ x y, (B.frame x).val (frameOperator (Δ := Δ) (weilTowerIso P X.dualWitness Δ)
      (homPToHom0 p _ _ X.polarization) (B.frame y).val) =
      a.val * algebraMap U.field.Carrier (FractionRing (WittVector p k))
        (D.harrisHodgePELFormBaseChange C U.field.Carrier x y))

/-- The same right translation matches the actual functionals and conjugates
one twisted Frobenius point to the other. -/
def pairedConjugator :
    {g : (R).Points J // (∀ x, (B.frame (x * g.val.1.val)).val = c.η x) ∧
      g⁻¹ * δ * (θ) g = B.point} := by
  let e := B.changeOfCoordinates q c hι
  have he (x : V) : (B.frame (e x)).val = c.η x := B.changeOfCoordinates_apply q c hι x
  have hl (b : A) (x : V) : e ((1 ⊗ₜ[ℚ] b) * x) = (1 ⊗ₜ[ℚ] b) * e x := by
    apply B.frame.injective
    apply Subtype.ext
    rw [he, B.left, he]
    exact LinearMap.ext (c.left b x)
  have hφ (x : V) : e (virtualPhi U δ x) = virtualPhi U B.point (e x) := by
    apply B.frame.injective
    apply Subtype.ext
    rw [he, B.phi, he, c.coordinates_phi]
  let : CharZero QW := charZero_of_injective_ringHom c.ι.injective
  let b := Units.map (algebraMap ℚ QW) q * a
  have hb (x y : V) : b.val * c.ι ((H) (e x) (e y)) = c.scale.val * c.ι ((H) x y) := by
    rw [← c.pairing, ← he, ← he]
    have hs := framePairing_smul (Δ := Δ) (i₀) μ (q : ℚ) (B.frame (e x)).val (B.frame (e y)).val
    unfold framePairing at hs
    rw [hs, ha, hι]
    change (((q : ℚ) : QW) * a.val) * _ = _
    rw [mul_assoc]
  let g := transitionConjugator (C := C) c.ι e hl hφ b c.scale hb
  exact ⟨g.val, fun x => by rw [← g.property.1 x, he], g.property.2⟩

variable {Y : AbelianScheme (Spec (CommRingCat.of k))} {Z : DualWitness Y}
    {α : A →ₐ[ℚ] End0 Y} {π' : End0 Y} {ν : Hom0 Y (Z.dual P)}
    (c₀ : CrystalFrame (C := C) U Y Z Δ δ α π' ν)
    (e : Rationalization.of X.abelian ≅ Rationalization.of Y)
    (he : ∀ b, comp0 _ _ _ (α b).asHom e.inv =
      comp0 _ _ _ e.inv (X.rationalAction b).asHom)
    (hπ : comp0 _ _ _ π'.asHom e.inv = comp0 _ _ _ e.inv π.asHom)
    (hq : X.dualWitness.rationalPullback P Z e.hom ν =
      (q : ℚ) • homPToHom0 p _ _ X.polarization)

/-- Compare a marked rational crystal with the source tuple using the prescribed
coefficient embedding. Integrality on the source is exactly membership of the
right translate in the reference lattice. -/
def conjugator (h₀ : c₀.ι = algebraMap J QW) :
    {g : (R).Points J // g⁻¹ * δ * (θ) g = B.point ∧
      ∀ x : V, (∀ w : (M).X, c₀.η x (Δ.pull p k Y X.abelian e.inv
        (1 ⊗ₜ[WittVector p k] w)) ∈ (algebraMap (WittVector p k) QW).range) ↔
        x * g.val.1.val ∈ periodReference U Dat} := by
  let f₀ := c₀.asPaired.pullback (action := X.rationalAction) (π := π) e he hπ hq.symm
  let g := B.pairedConjugator q f₀ h₀ a ha
  refine ⟨g.val, g.property.2, fun x => ?_⟩
  rw [B.integral, g.property.1]
  rfl

end CrystalPeriod.TupleFrame
end Langlands.Shimura.PEL.KottwitzPointCount
