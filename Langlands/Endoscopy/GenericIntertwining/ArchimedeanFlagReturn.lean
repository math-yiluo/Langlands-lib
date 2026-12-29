import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlagLevi
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviSymmetry
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanInversionUnits

/-! # Full Levi stabilizers for flags with distinct labels -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.Archimedean Langlands.Shimura
  SmoothModel SmoothModel.WeylLift SmoothModel.Component

universe u v b

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace SmoothModel

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {π : HilbertRepresentation.{v,b} P.leviSubgroup}

namespace WeylLift

/-- Conjugation from the full target Levi to the full source Levi. -/
def leviConjugation (w : WeylLift P Q) : Q.leviSubgroup →ₜ* P.leviSubgroup where
  toFun m := ⟨_, w.conj_mem_sourceLevi m⟩
  map_one' := Subtype.ext (by change w.rep⁻¹ * (1 : G) * w.rep = 1; group)
  map_mul' m n := Subtype.ext (by
    change w.rep⁻¹ * ((m : G) * (n : G)) * w.rep =
      w.rep⁻¹ * (m : G) * w.rep * (w.rep⁻¹ * (n : G) * w.rep)
    group)
  continuous_toFun := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

/-- Pullback of the full inducing representation, including its split exponent. -/
abbrev actFull (w : WeylLift P Q) (π : HilbertRepresentation.{v,b} P.leviSubgroup) :
    HilbertRepresentation.{v,b} Q.leviSubgroup :=
  π.comap w.leviConjugation.toMonoidHom w.leviConjugation.continuous

theorem actFull_zero (w : WeylLift P Q) (π : HilbertRepresentation.{v,b} P.leviSubgroup)
    (m : Q.zeroLeviSubgroup) :
    (onZero (w.actFull π)).action m = (w.act (onZero π)).action m := by
  exact congrArg π.action (Subtype.ext (w.conjM m).symm)

theorem actFull_split (w : WeylLift P Q) {t : P.ComplexDual} (h : SplitAction π t) :
    SplitAction (w.actFull π) (w.parameter t) := by
  intro X x
  have he : w.leviConjugation (Q.splitPartExp X) = P.splitPartExp (w.split X) := by
    apply Subtype.ext
    change w.rep⁻¹ * (Q.splitPartExp X : G) * w.rep = (P.splitPartExp (w.split X) : G)
    rw [Q.coe_splitPartExp, P.coe_splitPartExp, ← Q.coverA_id, ← P.coverA_id, w.conjA]
  change π.action (w.leviConjugation (Q.splitPartExp X)) x = _
  rw [he, h]
  rfl

variable {τ : G ≃* G} {s : AlgebraInvolution ℝ 𝔸} {θ : P.splitPart ≃ₗ[ℝ] Q.splitPart}

/-- In the twisted case, first map the source Levi into the target Levi by the twist. -/
def twistedLevi (w : WeylLift P Q) (hτ : ParabolicPair.InverseTwist τ s θ) :
    P.leviSubgroup →ₜ* P.leviSubgroup :=
  w.leviConjugation.comp {
    toMonoidHom := (τ.toMonoidHom.comp P.leviSubgroup.subtype).codRestrict _ fun m => hτ.levi m.2
    continuous_toFun := (hτ.continuous.comp continuous_subtype_val).subtype_mk _ }

abbrev actTwisted (w : WeylLift P Q) (hτ : ParabolicPair.InverseTwist τ s θ)
    (π : HilbertRepresentation.{v,b} P.leviSubgroup) : HilbertRepresentation.{v,b} P.leviSubgroup :=
  π.comap (w.twistedLevi hτ).toMonoidHom (w.twistedLevi hτ).continuous

end WeylLift

/-- On a commutative Levi, equivalence under pullback implies equality of the actions.
Only irreducibility and unitarity on the zero Levi are needed. -/
theorem equal_action_of_equivalent (hc : ∀ x y : P.leviSubgroup, Commute x y)
    (hi : (onZero π).IsIrreducible) (hu : (onZero π).IsUnitary)
    (f : P.leviSubgroup →ₜ* P.leviSubgroup) (h : π.IsEquivalent (π.comap f.toMonoidHom f.continuous))
    (m : P.leviSubgroup) : π.action (f m) = π.action m := by
  obtain ⟨z,hz⟩ := exists_eq_scalar_of_unitary_commute (onZero π).action hu hi (π.action m)
    (fun n => (hc m ⟨n,n.property.1⟩).map π.action)
  obtain ⟨e,he⟩ := h
  ext v
  obtain ⟨x,rfl⟩ := e.surjective v
  have h' : e (π.action m x) = π.action (f m) (e x) := he m x
  rw [← h', hz]
  exact map_smul e z x

end SmoothModel

namespace ClassicalForm.FlagPair

variable {N : ℕ} {K : Type u} [RCLike K] [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) K)]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) G} {lab : Fin N → ℤ}
  (P : FlagPair R lab) (hl : Function.Injective lab)

include hl in
private theorem blocks_commute {X Y : Matrix (Fin N) (Fin N) K}
    (hx : SelfDualBlocks.IsBlockDiagonal lab X) (hy : SelfDualBlocks.IsBlockDiagonal lab Y) :
    Commute X Y := by
  have hd : Matrix.IsDiag X := fun i j h => hx i j (hl.ne h)
  rw [← hd.diagonal_diag, diagonal_commute_iff]
  intro i j hij
  rw [hl (not_ne_iff.mp (fun h => hij (hy i j h)))]

include hl in
theorem minimal_of_injective : P.pair.IsMinimal := by
  intro X hX hd hc
  have hx := (P.commute_iff X).mp (hc _ P.pair.regular_mem)
  exact P.mem_split_iff.mpr ⟨hX, hd, fun _ _ hy => blocks_commute hl hx hy⟩

include hl in
theorem levi_commute (m n : P.pair.leviSubgroup) : Commute m n := by
  apply Subtype.ext
  apply R.toUnits_injective
  rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul]
  exact Units.ext (blocks_commute hl (P.block_of_mem_levi m.property) (P.block_of_mem_levi n.property)).eq

variable {π : HilbertRepresentation.{v,b} P.pair.leviSubgroup}
  (hi : (onZero π).IsIrreducible) (hu : (onZero π).IsUnitary) (ℓ : π.Space →L[ℂ] ℂ)

include hl hi hu

theorem ordinary_symmetry (w : WeylLift P.pair P.pair) (hk : w.rep ∈ R.maximalCompact)
    (he : π.IsEquivalent (w.actFull π)) : LeviSymmetry π ℓ ⟨P.pair,w,hk⟩ := by
  refine .ordinary w hk ⟨ContinuousLinearEquiv.refl ℂ _, ?_, fun _ => rfl⟩
  intro m n hn v
  have e : n = w.leviConjugation m := Subtype.ext hn
  rw [e, equal_action_of_equivalent (P.levi_commute hl) hi hu w.leviConjugation he]
  rfl

theorem twisted_symmetry {j : CompactLabel P.pair} {τ : G ≃* G}
    {s : AlgebraInvolution ℝ (Matrix (Fin N) (Fin N) K)}
    {θ : P.pair.splitPart ≃ₗ[ℝ] j.pair.splitPart} (hτ : ParabolicPair.InverseTwist τ s θ)
    (he : π.IsEquivalent (j.lift.actTwisted hτ π)) : LeviSymmetry π ℓ j := by
  refine .twisted hτ ⟨ContinuousLinearEquiv.refl ℂ _, ?_, fun _ => rfl⟩
  intro m n hn v
  have e : n = j.lift.twistedLevi hτ m := Subtype.ext hn
  rw [e, equal_action_of_equivalent (P.levi_commute hl) hi hu (j.lift.twistedLevi hτ) he]
  rfl

end ClassicalForm.FlagPair
end Langlands.Endoscopy.GenericIntertwining
