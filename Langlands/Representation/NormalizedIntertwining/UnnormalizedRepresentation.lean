import Langlands.Representation.NormalizedIntertwining.UnnormalizedParameters
import Langlands.Representation.Tensor.FiniteProperties
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Smooth.IrreducibleRealization
import Langlands.Representation.CompactCoefficient.GroupTransport

/-!
# The inducing representations of `I(π, s)` as unramified twists

The inducing representation `π_1[s_1] ⊗ ⋯ ⊗ π_m[s_m]` of `I(π, s)`, transported to the block
diagonal matrix subgroup `M` (`embeddedInducing`), has the same carrier for every `s`, and its
action is the action at `s = 0` twisted by the unramified character
`m ↦ ∏_i |det m_i|^{s_i}`, the image `Φ(χ_s)` of the parameter point `χ_s` under the
block-determinant parameter map. When every `π_i` is irreducible and admissible, the
representation at `s = 0` is irreducible and admissible, hence of finite length.
-/

noncomputable section

open CategoryTheory

namespace Langlands.NormalizedIntertwining.Unnormalized

open GeneralLinear Plancherel

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance representationFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance representationFieldTopologicalRing : IsTopologicalRing F.Carrier :=
  isTopologicalRing F.canonicalTopologicalData
local instance representationGLNonarchimedean (n : ℕ) :
    NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean n

variable {N : ℕ} (B : BlockShape N)

/-- The action of `embeddedInducing π s` on the block tensor `π_1 ⊗ ⋯ ⊗ π_m`, its carrier. -/
def inducingAction (π : Blocks.{uF, uV} F.canonicalTopologicalData B) (s : Fin B.length → ℂ) :
    Representation ℂ (B.leviSubgroup F.Carrier) (BlockTensor F.canonicalTopologicalData B π) :=
  (embeddedInducing F.canonicalTopologicalData B π s).representation

/-- On pure tensors, `m = diag(g_1, …, g_m)` acts by `∏_i |det g_i|^{s_i}` times
`π_1(g_1) ⊗ ⋯ ⊗ π_m(g_m)`. -/
theorem inducingAction_tprod (π : Blocks.{uF, uV} F.canonicalTopologicalData B)
    (s : Fin B.length → ℂ) (m : B.leviSubgroup F.Carrier) (v : ∀ i, (π i : Type uV)) :
    inducingAction F B π s m (PiTensorProduct.tprod ℂ v) =
      (∏ i, ((F.canonicalTopologicalData.determinantComplexPower (B.size i) (s i)
        ((B.leviEquiv F.Carrier).symm m i) : ℂˣ) : ℂ)) •
        PiTensorProduct.tprod ℂ (fun i =>
          (π i).representation ((B.leviEquiv F.Carrier).symm m i) (v i)) := by
  have h : inducingAction F B π s m (PiTensorProduct.tprod ℂ v) =
      FiniteTensor.external
        (fun i => (twistedBlocks F.canonicalTopologicalData B π s i).representation)
        ((B.leviEquiv F.Carrier).symm m) (PiTensorProduct.tprod ℂ v) := rfl
  rw [h]
  refine (FiniteTensor.external_tprod
    (fun i => (twistedBlocks F.canonicalTopologicalData B π s i).representation)
    ((B.leviEquiv F.Carrier).symm m) v).trans ?_
  rw [← MultilinearMap.map_smul_univ]
  rfl

/-- The action of `embeddedInducing π s` is the action of `embeddedInducing π 0` twisted by
the unramified character `Φ(χ_s) : m ↦ ∏_i |det m_i|^{s_i}`. -/
theorem inducingAction_eq_twist (π : Blocks.{uF, uV} F.canonicalTopologicalData B)
    (s : Fin B.length → ℂ) :
    inducingAction F B π s = Langlands.twist
      (parameterMap F B (parameterPoint F.canonicalTopologicalData s)).val.toMonoidHom
      (inducingAction F B π 0) := by
  apply MonoidHom.ext
  intro m
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  change inducingAction F B π s m (PiTensorProduct.tprod ℂ v) =
    (((parameterMap F B (parameterPoint F.canonicalTopologicalData s)).val m : ℂˣ) : ℂ) •
      inducingAction F B π 0 m (PiTensorProduct.tprod ℂ v)
  rw [inducingAction_tprod, inducingAction_tprod, smul_smul, parameterMap_parameterPoint_apply,
    Units.coe_prod, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.zero_apply, F.canonicalTopologicalData.determinantComplexPower_zero,
    MonoidHom.one_apply, Units.val_one, mul_one]
  rfl

/-- The identity of the carrier `π_1 ⊗ ⋯ ⊗ π_m`, as an equivalence from `embeddedInducing π s`
to the twist of `embeddedInducing π 0` by `Φ(χ_s)`. -/
def embeddedInducingTwistEquiv
    (π : Blocks.{uF, uV} F.canonicalTopologicalData B) (s : Fin B.length → ℂ) :
    (embeddedInducing F.canonicalTopologicalData B π s).representation.Equiv
      ((embeddedInducing F.canonicalTopologicalData B π 0).twist
        (parameterMap F B (parameterPoint F.canonicalTopologicalData s)).val.toMonoidHom
        (unramifiedCharacter_isOpen_ker (leviNorms F B)
          (parameterMap F B (parameterPoint F.canonicalTopologicalData s)))).representation :=
  show (inducingAction F B π s).Equiv (Langlands.twist
      (parameterMap F B (parameterPoint F.canonicalTopologicalData s)).val.toMonoidHom
      (inducingAction F B π 0)) from
    equivOfRepresentationEq (inducingAction_eq_twist F B π s)

variable {F B}

/-- If every `π_i` is irreducible and admissible, then `embeddedInducing π 0` is irreducible. -/
theorem embeddedInducing_zero_isIrreducible
    {π : Blocks.{uF, uV} F.canonicalTopologicalData B}
    (hπ : ∀ i, Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible) :
    (embeddedInducing F.canonicalTopologicalData B π 0).IsIrreducible := by
  have hi : ∀ i, (twistedBlocks F.canonicalTopologicalData B π 0 i).representation.IsIrreducible :=
    fun i => (isIrreducible_twist_iff _ _).mpr (hπ i).1
  have ha : ∀ i, IsAdmissible (twistedBlocks F.canonicalTopologicalData B π 0 i).representation :=
    fun i => (isAdmissible_twist_iff _ _
      (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower (B.size i) 0)).mpr (hπ i).2
  have hext : (FiniteTensor.external fun i =>
      (twistedBlocks F.canonicalTopologicalData B π 0 i).representation).IsIrreducible :=
    FiniteTensor.isIrreducible_external _
      (fun i φ => (admissibleSchur_scalarEndomorphism _ (ha i) (hi i) φ).exists)
  exact (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr hext

/-- If every `π_i` is admissible, then `embeddedInducing π 0` is admissible. -/
theorem embeddedInducing_zero_isAdmissible
    {π : Blocks.{uF, uV} F.canonicalTopologicalData B}
    (hπ : ∀ i, Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible) :
    (embeddedInducing F.canonicalTopologicalData B π 0).IsAdmissible := by
  have ha : ∀ i, IsAdmissible (twistedBlocks F.canonicalTopologicalData B π 0 i).representation :=
    fun i => (isAdmissible_twist_iff _ _
      (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower (B.size i) 0)).mpr (hπ i).2
  exact isAdmissible_comp_continuousMulEquiv _ _ (FiniteTensor.isAdmissible_external _ ha)

/-- If every `π_i` is irreducible and admissible, then `embeddedInducing π 0` has finite
length. -/
theorem embeddedInducing_zero_hasFiniteLength
    {π : Blocks.{uF, uV} F.canonicalTopologicalData B}
    (hπ : ∀ i, Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible) :
    (embeddedInducing F.canonicalTopologicalData B π 0).HasFiniteLength :=
  SmoothRep.hasFiniteLength_of_isIrreducible (embeddedInducing_zero_isIrreducible hπ)

end Langlands.NormalizedIntertwining.Unnormalized
