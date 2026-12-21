import Langlands.Endoscopy.GenericIntertwining.Models
import Langlands.Endoscopy.GenericIntertwining.UnramifiedTwist

/-! # Unramified twists under Weyl lifts

Transporting a representation `π` of `D.M` along a lift `x : Lift D E` commutes with
unramified twisting: the transport of `π_s = π ⊗ q^{-⟨s, H(·)⟩}` is the twist of `x.act π`
by the transported block valuation `H ∘ (m' ↦ x̃⁻¹ m' x̃)`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u v w x

section Pullback

variable {M : Type u} [Group M] {M' : Type x} [Group M'] {ι : Type w} [Fintype ι]

/-- Unramified characters pull back along a homomorphism `f`: the character of `H ∘ f` is the
character of `H` composed with `f`. -/
theorem unramifiedCharacter_comp (H : M →* Multiplicative (ι → ℤ)) (q : ℝ) (s : ι → ℂ)
    (f : M' →* M) :
    unramifiedCharacter (H.comp f) q s = (unramifiedCharacter H q s).comp f :=
  rfl

/-- Unramified twists pull back along a homomorphism `f`: pulling back the twist `π_s` along
`f` gives the twist of the pull-back of `π` by the pulled-back block valuation `H ∘ f`. -/
theorem unramifiedTwist_comp {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ M V) (H : M →* Multiplicative (ι → ℤ)) (q : ℝ) (s : ι → ℂ)
    (f : M' →* M) :
    (unramifiedTwist π H q s).comp f = unramifiedTwist (π.comp f) (H.comp f) q s :=
  rfl

end Pullback

section Lift

variable {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {ι : Type w} [Fintype ι]

/-- The transport along a lift `x : Lift D E` of the unramified twist `π_s` is the twist of
`x.act π` by the transported block valuation `H ∘ x.levi⁻¹`. -/
theorem Lift.act_unramifiedTwist {D E : Parabolic G} (x : Lift D E)
    (π : Representation ℂ D.M V) (H : D.M →* Multiplicative (ι → ℤ)) (q : ℝ) (s : ι → ℂ) :
    x.act (unramifiedTwist π H q s) =
      unramifiedTwist (x.act π) (H.comp x.levi.symm.toMonoidHom) q s :=
  rfl

/-- The family form of `Lift.act_unramifiedTwist`: the transported family
`s ↦ x.act π_s` is the family of unramified twists of `x.act π` for the transported block
valuation. -/
theorem Lift.act_comp_unramifiedTwist {D E : Parabolic G} (x : Lift D E)
    (π : Representation ℂ D.M V) (H : D.M →* Multiplicative (ι → ℤ)) (q : ℝ) :
    (fun s => x.act (unramifiedTwist π H q s)) =
      unramifiedTwist (x.act π) (H.comp x.levi.symm.toMonoidHom) q :=
  rfl

omit [Fintype ι] in
/-- The transported block valuation at `m' ∈ E.M` is the block valuation of
`x̃⁻¹ m' x̃ ∈ D.M`. -/
theorem Lift.comp_levi_symm_apply {D E : Parabolic G} (x : Lift D E)
    (H : D.M →* Multiplicative (ι → ℤ)) (m' : E.M) :
    (H.comp x.levi.symm.toMonoidHom) m' = H (x.levi.symm m') :=
  rfl

/-- The underlying element of `x.levi.symm m'` is `x̃⁻¹ m' x̃`. -/
theorem Lift.levi_symm_apply_coe {D E : Parabolic G} (x : Lift D E) (m' : E.M) :
    ((x.levi.symm m' : D.M) : G) = x.rep⁻¹ * (m' : G) * x.rep := by
  have h : ((x.levi (x.levi.symm m') : E.M) : G) = m' := by
    rw [ContinuousMulEquiv.apply_symm_apply]
  change x.rep * ((x.levi.symm m' : D.M) : G) * x.rep⁻¹ = m' at h
  rw [← h]
  group

end Lift

end Langlands.Endoscopy.GenericIntertwining
