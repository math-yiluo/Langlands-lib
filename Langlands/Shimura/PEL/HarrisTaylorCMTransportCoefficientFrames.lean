import Langlands.Shimura.PEL.HarrisTaylorCMScaledLevels
import Langlands.Shimura.PEL.HarrisTaylorCMBettiTransport

/-! # Integral Betti frames of the Harris lattice at finite-adelic representatives -/

noncomputable section

open CategoryTheory Opposite NumberField _root_.Algebra
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open Langlands.Global Langlands.Shimura.Coefficients Langlands.Shimura.CompactOpenLevel
open Langlands.Coefficients.AdicSystem

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n) [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ)

local notation "Rcoef" => HarrisCoefficientIntegers K p
local notation "B" => (K ⊗[ℚ] FiniteCompletion ℚ p)
local notation "CoeffSpace" => (B ⊗[K] W)
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "Λ(" U ")" => harrisLattice ρ p (inverseOpposite (U).obj)
local notation "act" => ρ.harrisAdelic p
local notation "ℓ" => harrisCoefficientPrime p
local notation "Iℓ" => harrisCoefficientScalarIdeal K p ℓ

/-- The integral coefficient lattice in the Betti frame of the representative with finite
coordinate `g`. -/
def cmHarrisBettiFrameLattice (U : SmallCMLevel D) (g : Gf) : Submodule Rcoef CoeffSpace :=
  (Λ(U)).map ((act g).toLinearMap.restrictScalars Rcoef)

theorem mem_cmHarrisBettiFrameLattice (U : SmallCMLevel D) (g : Gf) (v : CoeffSpace) :
    v ∈ cmHarrisBettiFrameLattice D ρ p U g ↔ act g⁻¹ v ∈ Λ(U) := by
  rw [cmHarrisBettiFrameLattice, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change act g⁻¹ (act g x) ∈ Λ(U)
    simpa only [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      LinearEquiv.coe_one, id_eq] using hx
  · intro h
    refine ⟨act g⁻¹ v, h, ?_⟩
    change act g (act g⁻¹ v) = v
    rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, LinearEquiv.coe_one, id_eq]

/-- Multiplication of the finite coordinate by an element of the level preserves the
Betti-frame lattice. -/
theorem cmHarrisBettiFrameLattice_mul_level (U : SmallCMLevel D) (g k : Gf)
    (hk : k ∈ (inverseOpposite U.obj).subgroup) :
    cmHarrisBettiFrameLattice D ρ p U (g * k) = cmHarrisBettiFrameLattice D ρ p U g := by
  ext v
  rw [mem_cmHarrisBettiFrameLattice, mem_cmHarrisBettiFrameLattice, mul_inv_rev, map_mul,
    LinearEquiv.mul_apply]
  constructor
  · intro hv
    have h := harrisLattice_stable ρ p (inverseOpposite U.obj) ⟨k, hk⟩ _ hv
    change act k (act k⁻¹ (act g⁻¹ v)) ∈ Λ(U) at h
    simpa only [← LinearEquiv.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel, one_mul]
      using h
  · exact harrisLattice_stable ρ p (inverseOpposite U.obj)
      ⟨k⁻¹, (inverseOpposite U.obj).subgroup.inv_mem hk⟩ _

/-- On the rational diagonal the change of frame uses the same representation as Betti
cohomology, extended to the full completed coefficient algebra. -/
theorem cmHarrisAdelic_diagonal (γ : D.rationalInvolution.similitudes) :
    act (D.rationalInvolution.finiteAdelicDiagonal γ) =
      (cmHarrisRationalAction D ρ γ).baseChange K B W W := by
  change ρ.finiteAdelicVia p (S := B) Algebra.TensorProduct.includeRight
      (D.rationalInvolution.finiteAdelicDiagonal γ) =
    (ρ.rationalAction (D.rationalInvolution.diagonalPoints K γ)).baseChange K B W W
  exact ρ.finiteAdelicVia_diagonal p (S := B) Algebra.TensorProduct.includeRight γ

/-- The Betti-frame change is an integral isomorphism from the original lattice. -/
def cmHarrisIntegralFrame (U : SmallCMLevel D) (g : Gf) :
    Λ(U) ≃ₗ[Rcoef] cmHarrisBettiFrameLattice D ρ p U g :=
  ((act g).restrictScalars Rcoef).submoduleMap (Λ(U))

@[simp] theorem cmHarrisIntegralFrame_coe (U : SmallCMLevel D) (g : Gf) (x : Λ(U)) :
    (cmHarrisIntegralFrame D ρ p U g x : CoeffSpace) = act g x := rfl

/-- The frame comparison holds for every principal-power torsion quotient of the lattice. -/
def cmHarrisTorsionFrame (U : SmallCMLevel D) (g : Gf) (k : ℕ) :
    ((cmHarrisTorsionSystem D ρ p U ℓ).obj (op k)).V ≃ₗ[Rcoef]
      (powerReduction Iℓ k).obj (ModuleCat.of Rcoef (cmHarrisBettiFrameLattice D ρ p U g)) :=
  principalPowerReductionEquiv (M := Λ(U)) (N := cmHarrisBettiFrameLattice D ρ p U g)
    (cmHarrisIntegralFrame D ρ p U g) (ℓ : Rcoef) k

@[simp] theorem cmHarrisTorsionFrame_mk (U : SmallCMLevel D) (g : Gf)
    (k : ℕ) (x : Λ(U)) :
    cmHarrisTorsionFrame D ρ p U g k (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (cmHarrisIntegralFrame D ρ p U g x) := rfl

variable {X Y : CMScaledLevel D ρ p} (f : X ⟶ Y)

local notation "a" => smallCMArrowElement D (CMScaledLevel.Hom.hom f)
local notation "e" => Y.scale - X.scale

/-- In the Betti frames the scaled transporter is multiplication by `ℓ^e`, between the
lattices over `g * a` and `g`. -/
theorem cmHarrisIntegralFrame_transport_coe (g : Gf) (x : Λ(Y.level)) :
    (cmHarrisIntegralFrame D ρ p X.level g (cmHarrisLatticeTransport D ρ p f x) : CoeffSpace) =
      (ℓ ^ e) • (cmHarrisIntegralFrame D ρ p Y.level (g * a) x : CoeffSpace) := by
  rw [cmHarrisIntegralFrame_coe, cmHarrisLatticeTransport_coe, cmHarrisIntegralFrame_coe,
    map_nsmul, map_mul, LinearEquiv.mul_apply]

/-- Scalar multiplication in the Betti frame maps the two actual transported lattices in
the direction of pullback. -/
def cmHarrisBettiFrameTransport (g : Gf) :
    cmHarrisBettiFrameLattice D ρ p Y.level (g * a) →ₗ[Rcoef]
      cmHarrisBettiFrameLattice D ρ p X.level g :=
  ((ℓ ^ e) • LinearMap.id).restrict (fun v hv => by
    obtain ⟨x, hx⟩ := (cmHarrisIntegralFrame D ρ p Y.level (g * a)).surjective ⟨v, hv⟩
    change (ℓ ^ e) • v ∈ cmHarrisBettiFrameLattice D ρ p X.level g
    have hx' : (cmHarrisIntegralFrame D ρ p Y.level (g * a) x : CoeffSpace) = v :=
      congrArg Subtype.val hx
    rw [← hx', ← cmHarrisIntegralFrame_transport_coe D ρ p f g x]
    exact (cmHarrisIntegralFrame D ρ p X.level g (cmHarrisLatticeTransport D ρ p f x)).2)

/-- The integral and Betti-frame maps commute with the change of frame. -/
theorem cmHarrisIntegralFrame_transport (g : Gf) (x : Λ(Y.level)) :
    cmHarrisIntegralFrame D ρ p X.level g (cmHarrisLatticeTransport D ρ p f x) =
      cmHarrisBettiFrameTransport D ρ p f g (cmHarrisIntegralFrame D ρ p Y.level (g * a) x) :=
  Subtype.ext (cmHarrisIntegralFrame_transport_coe D ρ p f g x)

/-- The same square holds for the actual torsion transport, including reduction of the
stage. -/
theorem cmHarrisTorsionFrame_transport (g : Gf) {k' k : ℕ} (h : k' ≤ k)
    (x : ((cmHarrisTorsionSystem D ρ p Y.level ℓ).obj (op k)).V) :
    cmHarrisTorsionFrame D ρ p X.level g k' ((cmHarrisTorsionTransport D ρ p f h).hom x) =
      (((powerReduction Iℓ k).map
          (ModuleCat.ofHom (R := Rcoef) (X := cmHarrisBettiFrameLattice D ρ p Y.level (g * a))
            (Y := cmHarrisBettiFrameLattice D ρ p X.level g) (cmHarrisBettiFrameTransport D ρ p f g)) ≫
        (transition Iℓ h).app _).hom (cmHarrisTorsionFrame D ρ p Y.level (g * a) k x)) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [cmHarrisTorsionTransport_mk, cmHarrisTorsionFrame_mk, cmHarrisTorsionFrame_mk,
    cmHarrisIntegralFrame_transport]
  rfl

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
