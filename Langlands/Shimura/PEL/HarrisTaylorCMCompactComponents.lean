import Langlands.Group.LeftQuotient
import Langlands.Shimura.PEL.HarrisTaylorCMComponentLattices
import Langlands.Shimura.Unitary.HarrisUnitaryPair
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Contractible

/-! # Compact connected components of the Harris CM level -/

noncomputable section

open NumberField _root_.Algebra
open scoped Classical

set_option autoImplicit false

namespace Langlands.Shimura

section Domain

variable {n : ℕ} {I : Type} [DecidableEq I] {d : I}

local notation "j" => AlgebraInvolution.unitaryInclusion (harrisArchimedeanInvolution n I d)
local notation "X" => HarrisRealGroup n I d ⧸ harrisKInfinity n I d

/-- The norm-one domain maps to the Harris similitude domain by inclusion of the real groups. -/
def harrisUnitaryDomainInclusion : HarrisUnitaryDomain n I d → X :=
  Quotient.map' j fun x y h => by
    rw [QuotientGroup.leftRel_apply, ← map_inv, ← map_mul]
    exact QuotientGroup.leftRel_apply.mp h

/-- The inclusion of the norm-one domain is equivariant for the norm-one group. -/
theorem harrisUnitaryDomainInclusion_smul (x : HarrisUnitaryGroup n I d)
    (y : HarrisUnitaryDomain n I d) :
    harrisUnitaryDomainInclusion (x • y) = j x • harrisUnitaryDomainInclusion y := by
  induction y using QuotientGroup.induction_on with
  | H y =>
    change QuotientGroup.mk (j (x * y)) = QuotientGroup.mk (j x * j y)
    rw [map_mul]

/-- The inclusion is continuous for the homogeneous quotient topologies. -/
theorem continuous_harrisUnitaryDomainInclusion :
    Continuous (harrisUnitaryDomainInclusion (n := n) (I := I) (d := d)) := by
  apply Continuous.quotient_map'
  exact (continuous_subtype_val.prodMk continuous_const).subtype_mk _

end Domain

namespace PEL.HarrisTaylorCMWeilLevel

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  (U : SmallCMLevel D)

local notation "Gℝ" => HarrisRealGroup n (E →+* ℝ) C.distinguished
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "X₁" => HarrisUnitaryDomain n (E →+* ℝ) C.distinguished
local notation "X" => Gℝ ⧸ harrisKInfinity n (E →+* ℝ) C.distinguished
local notation "Kf" => CompactOpenLevel.subgroup (CompactOpenLevel.inverseOpposite U.obj)

/-- The orbit quotient `Δ(t,g) \ (G¹ / K_c)` of the norm-one domain of this component. -/
abbrev CMHarrisComponentQuotient (t : Gℝ) (g : Gf) : Type :=
  Quotient (MulAction.orbitRel (↥(cmHarrisComponentLattice D C U t g)) X₁)

/-- A point of the norm-one domain gives the level class represented by `(t • y,g)`. -/
def cmHarrisComponentPoint (t : Gℝ) (g : Gf) (y : X₁) : cmHarrisComplexPoints D C U :=
  cmHarrisComplexProjection D C U
    (t • (harrisUnitaryDomainInclusion y : X), g)

/-- The component map descends to the orbit quotient by the actual component lattice. -/
def cmHarrisComponentProjection (t : Gℝ) (g : Gf) : CMHarrisComponentQuotient D C U t g →
    cmHarrisComplexPoints D C U :=
  Quotient.lift (cmHarrisComponentPoint D C U t g) fun y z hyz => by
    obtain ⟨δ, hδ⟩ := MulAction.orbitRel_apply.mp hyz
    obtain ⟨γ, hγ⟩ := δ.property
    symm
    apply (LevelSpace.mk_eq_mk (ι := D.rationalInvolution.finiteAdelicDiagonal) Kf _ _).mpr
    have hcomp := ((mem_cmHarrisRationalComponentGroup D U g γ.val).mp γ.property).1
    refine ⟨γ.val, (g⁻¹ * D.rationalInvolution.finiteAdelicDiagonal γ.val * g)⁻¹,
      (Kf).inv_mem hcomp, ?_, ?_⟩
    · change t • (harrisUnitaryDomainInclusion y : X) =
        C.rationalMap γ.val • (t • (harrisUnitaryDomainInclusion z : X))
      rw [← hδ]
      change t • (harrisUnitaryDomainInclusion (δ.val • z) : X) = _
      rw [harrisUnitaryDomainInclusion_smul, ← hγ, cmHarrisRealComponentMap_inclusion,
        ← mul_smul, ← mul_smul]
      congr 1
      group
    · change g = _ * g * _
      group

@[simp]
theorem cmHarrisComponentProjection_mk (t : Gℝ) (g : Gf) (y : X₁) :
    cmHarrisComponentProjection D C U t g (Quotient.mk'' y) =
      cmHarrisComponentPoint D C U t g y :=
  rfl

/-- Continuity of the component chart map before the compactness comparison. -/
theorem continuous_cmHarrisComponentProjection (t : Gℝ) (g : Gf) :
    Continuous (cmHarrisComponentProjection D C U t g) := by
  have h : Continuous fun y : X₁ => (t • harrisUnitaryDomainInclusion y : X) :=
    continuous_harrisUnitaryDomainInclusion.const_smul t
  apply Continuous.quotient_lift
  exact (continuous_cmHarrisComplexProjection D C U).comp (h.prodMk continuous_const)

/-- A finite collection of connected-component charts of the complex level, with the
uniform lattice and covering properties on their actual domains. -/
structure CMHarrisCompactComponents where
  index : Type
  finite_index : Finite index
  archimedean : index → Gℝ
  finiteAdelic : index → Gf
  contractible : ContractibleSpace X₁
  discrete : ∀ a, DiscreteTopology (cmHarrisComponentLattice D C U (archimedean a) (finiteAdelic a))
  compact : ∀ a, CompactSpace (Langlands.QuotientIntegration.LeftQuotient
    (cmHarrisComponentLattice D C U (archimedean a) (finiteAdelic a)))
  covering : ∀ a, IsCoveringMap (Quotient.mk'' :
    X₁ → CMHarrisComponentQuotient D C U (archimedean a) (finiteAdelic a))
  chart : (Σ a, CMHarrisComponentQuotient D C U (archimedean a) (finiteAdelic a)) ≃ₜ
    cmHarrisComplexPoints D C U
  chart_apply : ∀ a q, chart ⟨a, q⟩ = cmHarrisComponentProjection D C U
    (archimedean a) (finiteAdelic a) q

/-- For a division algebra, the complex level is a finite disjoint union of compact
norm-one locally symmetric spaces, with their actual rational stabilizers. -/
def CMHarrisCompactComponentsStatement : Prop :=
  (∀ a : A, a ≠ 0 → IsUnit a) → Nonempty (CMHarrisCompactComponents D C U)

end PEL.HarrisTaylorCMWeilLevel
end Langlands.Shimura
