import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPFrame
import Langlands.AbelianScheme.PDivisibleGroupPrimeLocal

/-! # The self-dual Witt lattice of a prime-to-p polarization -/

open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Shimura.PEL.KottwitzPointCount

section
variable {O : Type} [CommRing O] (L : Type) [Field L] [Algebra O L]
    [IsFractionRing O L] {V : Type} [AddCommGroup V] [Module O V]

/-- A functional on the rationalization is integral precisely when it takes
integral values on the original module. -/
theorem dual_baseChange_iff (φ : Module.Dual L (L ⊗[O] V)) :
    (∃ l : Module.Dual O V, Module.Dual.baseChange L l = φ) ↔
    ∀ x : V, φ (1 ⊗ₜ[O] x) ∈ (algebraMap O L).range := by
  constructor
  · rintro ⟨l,rfl⟩ x
    refine ⟨l x, ?_⟩
    change _ = l x • (1 : L)
    rw [Algebra.smul_def, mul_one]
  · intro h
    choose l hl using h
    have hi := IsFractionRing.injective O L
    let f : Module.Dual O V :=
      { toFun := l
        map_add' := fun x y => hi (by rw [hl, map_add, hl, hl, TensorProduct.tmul_add, map_add])
        map_smul' := fun a x => hi (by
          change algebraMap O L (l (a • x)) = algebraMap O L (a * l x)
          rw [hl, map_mul, hl, TensorProduct.tmul_smul, ← algebraMap_smul L, map_smul, smul_eq_mul]) }
    refine ⟨f, (TensorProduct.isBaseChange O V L).algHom_ext _ _ ?_⟩
    intro x
    change l x • (1 : L) = φ (1 ⊗ₜ[O] x)
    rw [Algebra.smul_def, mul_one, hl]
end

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    {P : Prerequisites.{0}} {B : AbelianScheme (Spec (CommRingCat.of k))}
    {Y : DualWitness B} {Δ : VirtualDieudonne p k}
local notation "R₀" => CommRingCat.of k
local notation "G" => B.pDivisibleGroup p
local notation "Gd" => (Y.dual P).pDivisibleGroup p
local notation "W" => WittVector p k
local notation "M" => Δ.realization.obj G
local notation "QW" => FractionRing (WittVector p k)

namespace VirtualDieudonne
variable (Δ) {X Z : AbelianScheme (Spec (CommRingCat.of k))}
local notation "F" => primeLocalPDivisibleGroupFunctor R₀ p
local notation "loc" => CoefficientExtension.of (R := PrimeLocalIntegers p)

/-- Pullback on the Witt lattice defined by the localized kernel tower. -/
def integralPull (f : HomP p X Z) :=
  letI := Δ.charP
  letI := Δ.perfect
  (Δ.realization.mapHom (X.pDivisibleGroup p) (Z.pDivisibleGroup p)
    ((F).map (f : loc X ⟶ loc Z))).val

theorem pull_homP (f : HomP p X Z) :
    letI := Δ.charP
    letI := Δ.perfect
    Δ.pull p k X Z (homPToHom0 p X Z f) = (Δ.integralPull f).baseChange QW := by
  let := Δ.charP
  let := Δ.perfect
  unfold pull virtualTowerMap
  erw [rationalPDivisibleGroupFunctor_map_primeToPRationalization, Δ.realization.rationalMap_ofHom]
  rfl

/-- A localized isomorphism induces an integral isomorphism. -/
def integralEquiv (f : HomP p X Z) (hf : IsPrimeToPQuasiIsogeny p f) :
    letI := Δ.charP
    letI := Δ.perfect
    (Δ.realization.obj (Z.pDivisibleGroup p)).X ≃ₗ[W] (Δ.realization.obj (X.pDivisibleGroup p)).X := by
  let := Δ.charP
  let := Δ.perfect
  let e := (F).mapIso (asIso (f : loc X ⟶ loc Z))
  exact { toLinearMap := Δ.integralPull f
          invFun := (Δ.realization.mapHom _ _ e.inv).val
          left_inv := fun x => by
            have h := Δ.realization.map_comp _ _ _ e.inv e.hom
            rw [e.inv_hom_id, Δ.realization.map_id] at h
            exact DFunLike.congr_fun h.symm x
          right_inv := fun x => by
            have h := Δ.realization.map_comp _ _ _ e.hom e.inv
            rw [e.hom_inv_id, Δ.realization.map_id] at h
            exact DFunLike.congr_fun h.symm x }
/-- The dual pull action of a prime-local map preserves integral functionals. -/
theorem dual_pull_homP (f : HomP p X Z) :
    letI := Δ.charP
    letI := Δ.perfect
    ∀ l : Module.Dual W (Δ.realization.obj (X.pDivisibleGroup p)).X,
      (Module.Dual.baseChange QW l).comp (Δ.pull p k X Z (homPToHom0 p X Z f)) =
        Module.Dual.baseChange QW (l.comp (Δ.integralPull f)) := by
  let := Δ.charP
  let := Δ.perfect
  intro l
  rw [Δ.pull_homP]
  apply (TensorProduct.isBaseChange W _ QW).algHom_ext
  intro z
  rfl

end VirtualDieudonne

namespace VirtualDatum

/-- The integral operator underlying the polarization form on the dual space. -/
def integralFrameOperator (i : Gd ≅ (G).dual Δ.exactness) (μ : HomP p B (Y.dual P)) (h : Y.IsPrimeToPPolarization P p μ) :
    letI := Δ.charP
    letI := Δ.perfect
    Module.Dual W (M).X ≃ₗ[W] (M).X := by
  let := Δ.charP
  let := Δ.perfect
  exact (weilDualLift (Δ := Δ) i).trans (Δ.integralEquiv μ h.1)

theorem frameOperator_baseChange (i : Gd ≅ (G).dual Δ.exactness) (μ : HomP p B (Y.dual P))
    (hμ : Y.IsPrimeToPPolarization P p μ) :
    letI := Δ.charP
    letI := Δ.perfect
    ∀ l : Module.Dual W (M).X, frameOperator (Δ := Δ) i (homPToHom0 p _ _ μ)
      (Module.Dual.baseChange QW l) = 1 ⊗ₜ[W] integralFrameOperator (Δ := Δ) i μ hμ l := by
  let := Δ.charP
  let := Δ.perfect
  intro l
  rw [frameOperator, LinearMap.comp_apply, LinearEquiv.coe_coe, extendDualLift_baseChange,
    Δ.pull_homP, LinearMap.baseChange_tmul]
  rfl

theorem frameOperator_selfDual (i : Gd ≅ (G).dual Δ.exactness) (μ : HomP p B (Y.dual P))
    (hμ : Y.IsPrimeToPPolarization P p μ) :
    letI := Δ.charP
    letI := Δ.perfect
    ∀ φ : Module.Dual QW (M).RationalSpace,
      (∃ l : Module.Dual W (M).X, Module.Dual.baseChange QW l = φ) ↔
      ∀ m : Module.Dual W (M).X, φ (frameOperator (Δ := Δ) i (homPToHom0 p _ _ μ)
        (Module.Dual.baseChange QW m)) ∈ (algebraMap W QW).range := by
  let := Δ.charP
  let := Δ.perfect
  intro φ
  rw [dual_baseChange_iff]
  simp only [frameOperator_baseChange (Δ := Δ) i μ hμ]
  exact (integralFrameOperator (Δ := Δ) i μ hμ).surjective.forall

end VirtualDatum
end Langlands.Shimura.PEL.KottwitzPointCount
