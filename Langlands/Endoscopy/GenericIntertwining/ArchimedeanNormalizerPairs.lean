import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGradings

/-! # The compact normalizer action on parabolic pairs with a fixed split part -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

theorem pair_eq_of_regular {P Q : ParabolicPair R} (h : P.regular = Q.regular) : P = Q := by
  rw [← Grading.ofPair_pair P, ← Grading.ofPair_pair Q]
  apply congrArg Grading.pair
  unfold Grading.ofPair
  congr

theorem compactConjugate_one (P : ParabolicPair R) : P.compactConjugate 1 = P :=
  pair_eq_of_regular (R.ad_one P.regular)

theorem compactConjugate_mul (P : ParabolicPair R) (k l : R.maximalCompact) :
    P.compactConjugate (k * l) = (P.compactConjugate l).compactConjugate k :=
  pair_eq_of_regular (R.ad_mul (k : G) (l : G) P.regular)

/-- Pairs with prescribed split subspace, retaining the choice of regular element. -/
abbrev PairsOver (P : ParabolicPair R) := {Q : ParabolicPair R // Q.splitPart = P.splitPart}

namespace PairsOver

variable (P : ParabolicPair R)

/-- Regard a representative in the normalizer as a compact group element. -/
def compactRep : P.weylNormalizer →* R.maximalCompact :=
  Subgroup.inclusion (fun _ h => (P.mem_weylNormalizer.mp h).1)

theorem map_split (w : P.weylNormalizer) :
    P.splitPart.map (R.ad (w : G)) = P.splitPart := by
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact ((P.mem_weylNormalizer.mp w.2).2 Y hY).1
  · intro hX
    refine ⟨_, ((P.mem_weylNormalizer.mp w.2).2 X hX).2, ?_⟩
    rw [← R.ad_mul, mul_inv_cancel, R.ad_one]

/-- Transport the chamber and the regular element while retaining the split subspace. -/
def move (w : P.weylNormalizer) (Q : PairsOver P) : PairsOver P :=
  ⟨Q.val.compactConjugate (compactRep P w), by
    change Q.val.splitPart.map (R.ad (w : G)) = P.splitPart
    rw [Q.property, map_split]⟩

theorem move_one (Q : PairsOver P) : move P 1 Q = Q := by
  apply Subtype.ext
  change Q.val.compactConjugate (compactRep P 1) = Q.val
  rw [map_one, compactConjugate_one]

theorem move_mul (w v : P.weylNormalizer) (Q : PairsOver P) :
    move P (w * v) Q = move P w (move P v Q) := by
  apply Subtype.ext
  change Q.val.compactConjugate (compactRep P (w * v)) = _
  rw [map_mul, compactConjugate_mul]
  rfl

/-- The action of the compact normalizer on pairs over the split subspace. -/
def action : P.weylNormalizer →* Equiv.Perm (PairsOver P) where
  toFun w := {
    toFun := move P w
    invFun := move P w⁻¹
    left_inv := fun Q => by rw [← move_mul, inv_mul_cancel, move_one]
    right_inv := fun Q => by rw [← move_mul, mul_inv_cancel, move_one] }
  map_one' := Equiv.ext (move_one P)
  map_mul' w v := Equiv.ext (move_mul P w v)

theorem action_regular (w : P.weylNormalizer) (Q : PairsOver P) :
    (action P w Q).val.regular = R.ad (w : G) Q.val.regular := rfl

/-- The lift with transported target for this action. -/
def lift (w : P.weylNormalizer) (Q : PairsOver P) : WeylLift Q.val (action P w Q).val :=
  WeylLift.compact Q.val (compactRep P w)

@[simp] theorem lift_rep (w : P.weylNormalizer) (Q : PairsOver P) :
    (lift P w Q).rep = (w : G) := rfl

theorem lift_carries (w : P.weylNormalizer) (Q : PairsOver P) : (lift P w Q).Carries :=
  WeylLift.carries_compact Q.val (compactRep P w)

theorem lift_split (w : P.weylNormalizer) (Q : PairsOver P) (X : (action P w Q).val.splitPart) :
    ((lift P w Q).split X : A) = R.ad (w : G)⁻¹ X := rfl

/-- The compact centralizer of the split part, inside the normalizer. -/
def compactLevi : Subgroup P.weylNormalizer :=
  P.leviSubgroup.comap P.weylNormalizer.subtype

instance compactLevi_normal : (compactLevi P).Normal where
  conj_mem x hx w := by
    change (w : G) * (x : G) * (w : G)⁻¹ ∈ P.leviSubgroup
    simpa only [inv_inv] using
      P.conj_mem_leviSubgroup (P.weylNormalizer.inv_mem w.2) (show (x : G) ∈ P.leviSubgroup from hx)

theorem compactLevi_le_ker : compactLevi P ≤ (action P).ker := by
  intro w hw
  apply MonoidHom.mem_ker.mpr
  apply Equiv.ext
  intro Q
  apply Subtype.ext
  apply pair_eq_of_regular
  rw [action_regular]
  have hQ : Q.val.splitPart ≤ P.splitPart := le_of_eq Q.property
  exact P.mem_leviSubgroup.mp hw _ (hQ Q.val.regular_mem)

/-- The relative Weyl group acts on pairs. Its representatives still specify the lifts. -/
def weylAction : (P.weylNormalizer ⧸ compactLevi P) →* Equiv.Perm (PairsOver P) :=
  QuotientGroup.lift (compactLevi P) (action P) (compactLevi_le_ker P)

theorem weylAction_mk (w : P.weylNormalizer) (Q : PairsOver P) :
    weylAction P (QuotientGroup.mk w) Q = move P w Q := rfl

end PairsOver
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
