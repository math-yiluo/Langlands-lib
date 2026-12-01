import Langlands.Shimura.PEL.HarrisTaylorCMLevelTransport
import Langlands.Shimura.Coefficients.HarrisLatticeLevelInclusion
import Langlands.Shimura.PEL.HarrisTaylorCMCoefficientLatticeComparison
import Langlands.Shimura.Coefficients.EtaleTransportReverse

/-! # Reverse coefficient maps for the inclusion of CM levels -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- The ordinary element of the inclusion transporter is the identity. -/
@[simp] theorem smallCMArrowElement_inclusion {V U : SmallCMLevel D}
    (hVU : V.obj.subgroup ≤ U.obj.subgroup) :
    smallCMArrowElement D (smallCMInclusion D hVU) = 1 := by
  change (MulOpposite.unop (1 : D.rationalInvolution.FiniteAdelicPointsᵐᵒᵖ))⁻¹ = 1
  simp

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ)

local notation "ℓ" => harrisCoefficientPrime p
local notation "Iℓ" => harrisCoefficientScalarIdeal K p (harrisCoefficientPrime p)

/-- The morphism `⟨V, s⟩ ⟶ ⟨U, s + e⟩` of scaled levels given by the inclusion `V ≤ U` and an
admissible exponent `e` of it. -/
def cmScaledInclusion {V U : SmallCMLevel D} (hVU : V.obj.subgroup ≤ U.obj.subgroup) (s e : ℕ)
    (he : CMHarrisLatticeScaled D ρ p (smallCMInclusion D hVU) e) :
    (⟨V, s⟩ : CMScaledLevel D ρ p) ⟶ ⟨U, s + e⟩ :=
  ⟨smallCMInclusion D hVU, Nat.le_add_right s e, by
    rw [show s + e - s = e by omega]
    exact he⟩

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
@[simp] theorem cmScaledInclusion_hom {V U : SmallCMLevel D}
    (hVU : V.obj.subgroup ≤ U.obj.subgroup) (s e : ℕ)
    (he : CMHarrisLatticeScaled D ρ p (smallCMInclusion D hVU) e) :
    CMScaledLevel.Hom.hom (cmScaledInclusion D ρ p hVU s e he) = smallCMInclusion D hVU := rfl

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- The lattice map of the inclusion with exponent `e` is multiplication by `ℓ ^ e`. -/
theorem cmHarrisLatticeTransport_cmScaledInclusion {V U : SmallCMLevel D}
    (hVU : V.obj.subgroup ≤ U.obj.subgroup) (s e : ℕ)
    (he : CMHarrisLatticeScaled D ρ p (smallCMInclusion D hVU) e)
    (x : harrisLattice ρ p (CompactOpenLevel.inverseOpposite U.obj)) :
    (cmHarrisLatticeTransport D ρ p (cmScaledInclusion D ρ p hVU s e he) x :
        (K ⊗[ℚ] FiniteCompletion ℚ p) ⊗[K] W) =
      (ℓ ^ e) • (x : (K ⊗[ℚ] FiniteCompletion ℚ p) ⊗[K] W) := by
  rw [cmHarrisLatticeTransport_coe, cmScaledInclusion_hom, smallCMArrowElement_inclusion,
    map_one]
  change (ℓ ^ (s + e - s)) • (x : (K ⊗[ℚ] FiniteCompletion ℚ p) ⊗[K] W) = _
  rw [Nat.add_sub_cancel_left]

/-- The reduction at stage `k` of the inclusion `ℒ_V ⊆ ℒ_U` of Harris lattices, for small CM
levels `V ≤ U`. -/
def cmHarrisTorsionInclusion {V U : SmallCMLevel D} (hVU : V.obj.subgroup ≤ U.obj.subgroup)
    (k : ℕ) :
    ((cmHarrisTorsionSystem D ρ p V ℓ).obj (op k)).V ⟶
      ((cmHarrisTorsionSystem D ρ p U ℓ).obj (op k)).V :=
  (Langlands.Coefficients.AdicSystem.powerReduction Iℓ k).map
    (ModuleCat.ofHom (harrisLatticeInclusion ρ p (CompactOpenLevel.inverseOpposite U.obj)
      (CompactOpenLevel.inverseOpposite V.obj) (CompactOpenLevel.inverseOpposite_mono hVU)))

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
@[simp] theorem cmHarrisTorsionInclusion_mk {V U : SmallCMLevel D}
    (hVU : V.obj.subgroup ≤ U.obj.subgroup) (k : ℕ)
    (x : harrisLattice ρ p (CompactOpenLevel.inverseOpposite V.obj)) :
    (cmHarrisTorsionInclusion D ρ p hVU k).hom (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (harrisLatticeInclusion ρ p (CompactOpenLevel.inverseOpposite U.obj)
        (CompactOpenLevel.inverseOpposite V.obj) (CompactOpenLevel.inverseOpposite_mono hVU) x) :=
  rfl

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- The torsion map of the inclusion with exponent `e`, followed by the reduction of the lattice
inclusion, is `ℓ ^ e`. -/
theorem cmHarrisTorsionTransport_comp_inclusion {V U : SmallCMLevel D}
    (hVU : V.obj.subgroup ≤ U.obj.subgroup) (s e : ℕ)
    (he : CMHarrisLatticeScaled D ρ p (smallCMInclusion D hVU) e) (k : ℕ) :
    cmHarrisTorsionTransport D ρ p (cmScaledInclusion D ρ p hVU s e he) (le_refl k) ≫
        cmHarrisTorsionInclusion D ρ p hVU k = (ℓ ^ e) • 𝟙 _ := by
  ext x
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change (cmHarrisTorsionInclusion D ρ p hVU k).hom
      ((cmHarrisTorsionTransport D ρ p (cmScaledInclusion D ρ p hVU s e he) (le_refl k)).hom
        (Submodule.Quotient.mk a)) = (ℓ ^ e) • Submodule.Quotient.mk a
  rw [cmHarrisTorsionTransport_mk, cmHarrisTorsionInclusion_mk, ← Submodule.Quotient.mk_smul]
  congr 1
  apply Subtype.ext
  rw [harrisLatticeInclusion_coe, cmHarrisLatticeTransport_cmScaledInclusion]
  rfl

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- The reduction of the lattice inclusion, followed by the torsion map of the inclusion with
exponent `e`, is `ℓ ^ e`. -/
theorem cmHarrisTorsionInclusion_comp_transport {V U : SmallCMLevel D}
    (hVU : V.obj.subgroup ≤ U.obj.subgroup) (s e : ℕ)
    (he : CMHarrisLatticeScaled D ρ p (smallCMInclusion D hVU) e) (k : ℕ) :
    cmHarrisTorsionInclusion D ρ p hVU k ≫
        cmHarrisTorsionTransport D ρ p (cmScaledInclusion D ρ p hVU s e he) (le_refl k) =
      (ℓ ^ e) • 𝟙 _ := by
  ext x
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change (cmHarrisTorsionTransport D ρ p (cmScaledInclusion D ρ p hVU s e he) (le_refl k)).hom
      ((cmHarrisTorsionInclusion D ρ p hVU k).hom (Submodule.Quotient.mk a)) =
    (ℓ ^ e) • Submodule.Quotient.mk a
  refine (congrArg (cmHarrisTorsionTransport D ρ p (cmScaledInclusion D ρ p hVU s e he)
    (le_refl k)).hom (cmHarrisTorsionInclusion_mk D ρ p hVU k a)).trans ?_
  refine (cmHarrisTorsionTransport_mk D ρ p _ (le_refl k) _).trans ?_
  rw [← Submodule.Quotient.mk_smul]
  congr 1
  apply Subtype.ext
  rw [cmHarrisLatticeTransport_cmScaledInclusion, harrisLatticeInclusion_coe]
  rfl

local notation "hℓ" => harrisCoefficientPrime_ne_zero p
local notation "coeffLevel" U:max k:max => cmHarrisCoefficientLevel D ρ p U ℓ hℓ k

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- The opposite-level element of a member of `V`, viewed in `U` through the inclusion, is its
translate by the inclusion transporter. -/
theorem inverseOppositeEquiv_transporterConj_inclusion {V U : SmallCMLevel D}
    (hVU : V.obj.subgroup ≤ U.obj.subgroup) (v : V.obj.subgroup) :
    CompactOpenLevel.inverseOppositeEquiv U.obj (smallCMTransporterConj D (smallCMInclusion D hVU) v) =
      Subgroup.inclusion (CompactOpenLevel.inverseOpposite_mono hVU)
        (CompactOpenLevel.inverseOppositeEquiv V.obj v) := by
  apply Subtype.ext
  have h1 : (smallCMInclusion D hVU).hom.element = 1 := by
    have := smallCMArrowElement_inclusion D hVU
    change (MulOpposite.unop (smallCMInclusion D hVU).hom.element)⁻¹ = 1 at this
    rw [inv_eq_one] at this
    exact MulOpposite.unop_injective this
  simp only [CompactOpenLevel.inverseOppositeEquiv_coe, smallCMTransporterConj_coe, h1,
    inv_one, one_mul, mul_one, Subgroup.coe_inclusion]

/-- The reduction of the lattice inclusion `ℒ_V ⊆ ℒ_U` at stage `k`, as an equivariant map for
the residual group of a common level `T` of the transport along the inclusion `V ≤ U`. -/
def cmHarrisTorsionInclusionHom {V U : SmallCMLevel D} (hVU : V.obj.subgroup ≤ U.obj.subgroup)
    (k : ℕ) (T : SmallCMLevel D) [(T.obj.subgroup.subgroupOf V.obj.subgroup).Normal]
    (hTV' : T.obj.subgroup ≤ (coeffLevel V k).obj.subgroup)
    (hTU' : ∀ x ∈ T.obj.subgroup, (smallCMInclusion D hVU).hom.element⁻¹ * x *
      (smallCMInclusion D hVU).hom.element ∈ (coeffLevel U k).obj.subgroup) :
    (Action.res (ModuleCat (HarrisCoefficientIntegers K p))
        (smallCMResidualQuotientMap D V (coeffLevel V k) T hTV')).obj
        ((cmHarrisCoefficientDiagram D ρ p V ℓ hℓ).action (op k)) ⟶
      (Action.res (ModuleCat (HarrisCoefficientIntegers K p))
        (smallCMTransporterResidualMap D (smallCMInclusion D hVU) T (coeffLevel U k) hTU')).obj
        ((cmHarrisCoefficientDiagram D ρ p U ℓ hℓ).action (op k)) where
  hom := cmHarrisTorsionInclusion D ρ p hVU k
  comm g := by
    induction g using QuotientGroup.induction_on with
    | H v =>
      ext x
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk (harrisLatticeInclusion ρ p
          (CompactOpenLevel.inverseOpposite U.obj) (CompactOpenLevel.inverseOpposite V.obj)
          (CompactOpenLevel.inverseOpposite_mono hVU)
          (((harrisLatticeAction ρ p (CompactOpenLevel.inverseOpposite V.obj)).ρ
            (CompactOpenLevel.inverseOppositeEquiv V.obj v)).asHom.hom a)) =
        Submodule.Quotient.mk (((harrisLatticeAction ρ p (CompactOpenLevel.inverseOpposite U.obj)).ρ
            (CompactOpenLevel.inverseOppositeEquiv U.obj
              (smallCMTransporterConj D (smallCMInclusion D hVU) v))).asHom.hom
          (harrisLatticeInclusion ρ p (CompactOpenLevel.inverseOpposite U.obj)
            (CompactOpenLevel.inverseOpposite V.obj) (CompactOpenLevel.inverseOpposite_mono hVU) a))
      rw [inverseOppositeEquiv_transporterConj_inclusion, harrisLatticeInclusion_action]

@[simp] theorem cmHarrisTorsionInclusionHom_hom {V U : SmallCMLevel D}
    (hVU : V.obj.subgroup ≤ U.obj.subgroup)
    (k : ℕ) (T : SmallCMLevel D) [(T.obj.subgroup.subgroupOf V.obj.subgroup).Normal]
    (hTV' : T.obj.subgroup ≤ (coeffLevel V k).obj.subgroup)
    (hTU' : ∀ x ∈ T.obj.subgroup, (smallCMInclusion D hVU).hom.element⁻¹ * x *
      (smallCMInclusion D hVU).hom.element ∈ (coeffLevel U k).obj.subgroup) :
    (cmHarrisTorsionInclusionHom D ρ p hVU k T hTV' hTU').hom =
      cmHarrisTorsionInclusion D ρ p hVU k := rfl

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
