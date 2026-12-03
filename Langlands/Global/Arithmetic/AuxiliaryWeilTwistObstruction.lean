import Langlands.Global.Arithmetic.InducedCharacterTwistStability
import Langlands.Global.Arithmetic.JointClosureExactStabilizer
import Langlands.ClassFieldTheory.Local.CommonClosureTransferTransport
import Langlands.Correspondence.BaseNormResidue
import Langlands.Global.Factors.RelativeWeilLocalEuler
import Langlands.VirtualRepresentation.ExactInductionTwist
import Langlands.VirtualRepresentation.Weil.ExactCoefficients
import Langlands.Representation.Twist.SubquotientProof
import Langlands.Weil.Representation.InductionSeparatedLines

/-! # The norm-kernel twist of the auxiliary Weil induction -/

noncomputable section

universe u uV

namespace Langlands.Global.GeneralPosition

open LocalFactor.CommonClosure LocalClassField Weil.Local
open VirtualRepresentation ExactGrothendieckGroup

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p)

/-- The extension underlying the finite abelian class-field datum. -/
abbrev abelianIntermediateExtension (T : LocalFiniteAbelianExtension K) : Extension K :=
  ⟨T.field.toIntermediateField, inferInstance⟩

/-- In a common algebraic closure, inclusion of Weil subgroups reflects reverse
inclusion of their fields. -/
theorem weilSubgroup_le_iff (A B : Extension K) :
    weilSubgroup K A ≤ weilSubgroup K B ↔ B.field ≤ A.field := by
  let := Algebra.charZero_of_charZero (Padic p) K.Carrier
  constructor
  · intro h
    have hfix : A.field.fixingSubgroup ≤ B.field.fixingSubgroup := by
      intro σ hσ
      have hc : IsClosed {g : A.field.fixingSubgroup | g.val ∈ B.field.fixingSubgroup} :=
        B.field.fixingSubgroup_isClosed.preimage continuous_subtype_val
      exact (LocalClassField.CommonClosure.fixingWeilProjection_denseRange K A).induction_on
        (p := fun g => g.val ∈ B.field.fixingSubgroup)
        ⟨σ, hσ⟩ hc (fun x => h x.property)
    rw [← InfiniteGalois.fixedField_fixingSubgroup A.field, IntermediateField.le_iff_le]
    exact hfix
  · exact weilSubgroup_antitone K B A

set_option maxHeartbeats 600000 in
/-- Pullback of a local norm-kernel quasicharacter through normalized reciprocity
has kernel the actual Weil subgroup of the abelian extension. -/
theorem normKernel_weilCharacter_eq_one_iff (T : LocalFiniteAbelianExtension K)
    (e : ReciprocityFamily K) (he : NormalizedReciprocity K e)
    (ν : Correspondence.QuasiCharacter K)
    (hν : letI := K.canonicalTopologicalData.topology
      ν.toMonoidHom.ker = normSubgroup K.Carrier T.field)
    (w : localWeilGroup K) :
    LocalFactor.RankOne.weilCharacter K (Correspondence.baseReciprocityCandidate K e) ν w = 1 ↔
      w ∈ weilSubgroup K (abelianIntermediateExtension K T) := by
  let := K.canonicalTopologicalData.topology
  let := Algebra.charZero_of_charZero (Padic p) K.Carrier
  let eK := Correspondence.baseReciprocityCandidate K e
  change (Correspondence.reciprocityHom K eK w) ∈ ν.toMonoidHom.ker ↔ _
  rw [hν, ← Correspondence.finiteNormKernel_baseReciprocityCandidate K e he.1.1 T]
  change finiteFamilyOfHom (candidateGaloisHom K.canonicalTopologicalData
    (localResidueDegree K) eK) T (Correspondence.reciprocityHom K eK w) = 1 ↔ _
  rw [Correspondence.finiteRestriction_reciprocityHom]
  change localProjection K w ∈ T.restriction.toMonoidHom.ker ↔ _
  rw [show T.restriction.toMonoidHom.ker = T.field.toIntermediateField.fixingSubgroup from
    T.field.toIntermediateField.restrictNormalHom_ker]
  rfl

private theorem equiv_of_exact_eq {G : Type u} [Group G] [TopologicalSpace G]
    (A B : FiniteRepresentation.ContinuousObjects.{u, uV} G)
    (hA : A.val.IsIrreducible) (hB : B.val.IsIrreducible)
    (h : ofRepresentation _ A = ofRepresentation _ B) :
    Nonempty (FiniteRepresentation.Equiv A.val B.val) := by
  let bA := Weil.ExactCoefficients.basisOf A hA
  let bB := Weil.ExactCoefficients.basisOf B hB
  have hA' : Weil.realizeExact G (generator bA) = ofRepresentation _ A :=
    Weil.realizeExact_ofRepresentation A.val A.property hA _ rfl
  have hB' : Weil.realizeExact G (generator bB) = ofRepresentation _ B :=
    Weil.realizeExact_ofRepresentation B.val B.property hB _ rfl
  have heq : generator bA = generator bB :=
    Weil.realizeExact_injective G (hA'.trans (h.trans hB'.symm))
  have hb : bA = bB := Finsupp.single_left_injective (one_ne_zero : (1 : ℤ) ≠ 0) heq
  exact Quotient.exact (congrArg (fun b : Weil.IrreducibleBasis.{u, uV} G => b.2.val) hb)

/-- If the finite abelian extension `T` is not contained in `K'`, its norm-kernel
quasicharacter changes the auxiliary induced class with exact stabilizer over the
Galois closure of `K'·T`. -/
def AuxiliaryWeilTwistObstructionStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) (K' : Extension K)
    (T : LocalFiniteAbelianExtension K) (e : ReciprocityFamily K),
    NormalizedReciprocity K e →
    letI := K.canonicalTopologicalData.topology
    ∀ (χs : FieldCharacter K K') (ν : Correspondence.QuasiCharacter K),
      ν.toMonoidHom.ker = normSubgroup K.Carrier T.field →
      let T' := abelianIntermediateExtension K T
      ¬ T'.field ≤ K'.field →
      HasExactWeilStabilizerOver K K' T' (weilCharacter K e K' χs) →
      let ρ := continuousInduce (weilSubgroup K K') (weilSubgroup_open K K')
        (characterClass.{u, uV} (weilCharacter K e K' χs))
      continuousTwist
        (LocalFactor.RankOne.weilCharacter K (Correspondence.baseReciprocityCandidate K e) ν)
        ρ ≠ ρ

set_option maxHeartbeats 1000000 in
/-- The non-stability follows from the actual local norm kernel and the identity double
coset argument. -/
theorem auxiliaryWeilTwistObstruction : AuxiliaryWeilTwistObstructionStatement.{u, uV} := by
  intro p _ K K' T e he
  let := K.canonicalTopologicalData.topology
  intro χs ν hν T' hnot hstab ρ hEq
  let η := LocalFactor.RankOne.weilCharacter K (Correspondence.baseReciprocityCandidate K e) ν
  let χ := weilCharacter K e K' χs
  let H := weilSubgroup K K'
  let N := weilSubgroup K (jointClosure K K' T')
  let hNH : N ≤ H := weilSubgroup_antitone K K' _ (le_jointClosure_left K K' T')
  have hη (n : N) : η n = 1 :=
    (normKernel_weilCharacter_eq_one_iff K T e he ν hν n).mpr
      (weilSubgroup_antitone K T' _ (le_jointClosure_right K K' T') n.property)
  let A := FiniteRepresentation.induce H
    (FiniteRepresentation.characterLine.{u, uV} χ.toMonoidHom)
  have hAc : A.IsContinuous := FiniteRepresentation.isContinuous_induce H
    (weilSubgroup_open K K') (FiniteRepresentation.characterLine_isContinuous χ)
  have hAi : A.IsIrreducible :=
    FiniteRepresentation.isIrreducible_of_equiv
      (FiniteRepresentation.induceEquivOfEquiv H
        (FiniteRepresentation.characterLineUniverseEquiv.{u, 0, uV} χ.toMonoidHom))
      (induce_irreducible_of_exactStabilizer N H hNH χ.toMonoidHom hstab)
  let B := FiniteRepresentation.twist η.toMonoidHom A
  have hBc : B.IsContinuous := FiniteRepresentation.isContinuous_twist η hAc
  have hBi : B.IsIrreducible :=
    (Langlands.isIrreducible_twist_iff η.toMonoidHom A.representation).mpr hAi
  have hρ : ρ = ofRepresentation _ ⟨A, hAc⟩ := by
    change ExactGrothendieckGroup.induce H _ _ _ (ofRepresentation _ ⟨_, _⟩) = _
    rw [ExactGrothendieckGroup.induce_ofRepresentation]
  have hEq' : ofRepresentation _ ⟨A, hAc⟩ = ofRepresentation _ ⟨B, hBc⟩ := by
    rw [hρ] at hEq
    change ExactGrothendieckGroup.twist η.toMonoidHom _ _ _
      (ofRepresentation _ ⟨A, hAc⟩) = _ at hEq
    rw [twist_ofRepresentation] at hEq
    exact hEq.symm
  obtain ⟨q⟩ := equiv_of_exact_eq ⟨A, hAc⟩ ⟨B, hBc⟩ hAi hBi hEq'
  have htriv := twist_trivial_on_inducingSubgroup_of_equiv N H hNH χ.toMonoidHom
    η.toMonoidHom hstab hη q
  apply hnot
  apply (weilSubgroup_le_iff K K' T').mp
  intro x hx
  exact (normKernel_weilCharacter_eq_one_iff K T e he ν hν x).mp (htriv ⟨x, hx⟩)

end Langlands.Global.GeneralPosition
