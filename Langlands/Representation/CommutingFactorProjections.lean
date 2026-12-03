import Langlands.Representation.Clifford.TensorFactor
import Langlands.Representation.IrreducibleTensorEvaluation

/-! # Projections to an irreducible factor of a finite-dimensional representation -/

noncomputable section

set_option autoImplicit false

namespace Langlands

open scoped TensorProduct MonoidAlgebra

variable {H G V : Type*} [Group H] [Group G] [AddCommGroup V] [Module ℂ V]
  (ι : H →* G) (ρ : Representation ℂ G V)

/-- The irreducible factor and multiplicity space of a restriction to a commuting group factor. -/
def commutingFactorEvaluation {F : Type*} [AddCommGroup F] [Module ℂ F]
    (α : Representation ℂ H F) : (α.IntertwiningMap (ρ.comp ι)) ⊗[ℂ] F →ₗ[ℂ] V :=
  intertwinerTensorEvaluation α (ρ.comp ι)

private theorem commutingFactorEvaluation_surjective {F : Type*} [AddCommGroup F] [Module ℂ F]
    (α : Representation ℂ H F) (hirr : ρ.IsIrreducible)
    (hprod : ∀ g : G, ∃ h : H, ∃ c : G, g = ι h * c ∧ ∀ x : H, Commute (ι x) c)
    (j : α.IntertwiningMap (ρ.comp ι)) (hj : j ≠ 0) :
    Function.Surjective (commutingFactorEvaluation ι ρ α) := by
  let : ρ.IsIrreducible := hirr
  let β := ρ.comp ι
  let ev := commutingFactorEvaluation ι ρ α
  have hstable (g : G) : ∀ v ∈ ev.range, ρ g v ∈ ev.range := by
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul T u =>
      obtain ⟨h, c, rfl, hc⟩ := hprod g
      let Q : α.IntertwiningMap β :=
        { toLinearMap := (ρ c).comp T.toLinearMap
          isIntertwining' x := LinearMap.ext fun e => by
            change ρ c (T (α x e)) = ρ (ι x) (ρ c (T e))
            have hx : T (α x e) = ρ (ι x) (T e) :=
              Representation.IntertwiningMap.isIntertwining α β T x e
            rw [hx, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
              (hc x).eq] }
      refine ⟨Q ⊗ₜ[ℂ] α h u, ?_⟩
      have hQ : Q (α h u) = ρ (ι h) (Q u) :=
        Representation.IntertwiningMap.isIntertwining α β Q h u
      change Q (α h u) = ρ (ι h * c) (T u)
      rw [hQ, map_mul, Module.End.mul_apply]
      rfl
    | add x y hx hy => simpa only [map_add] using ev.range.add_mem hx hy
  let S : Subrepresentation ρ := ⟨ev.range, fun g _ hv => hstable g _ hv⟩
  rcases eq_bot_or_eq_top S with hz | ht
  · exfalso
    apply hj
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro u
    have hu : j u ∈ S.toSubmodule := ⟨j ⊗ₜ[ℂ] u, rfl⟩
    rw [hz] at hu
    exact (Submodule.mem_bot ℂ).mp hu
  · intro v
    have hv : v ∈ S.toSubmodule := by
      rw [ht]
      exact Submodule.mem_top
    exact hv

/-- Restricting an irreducible finite-dimensional representation to a subgroup with a commuting
complement gives an irreducible type and equivariant projections to it that separate vectors. -/
theorem exists_commutingFactorProjections [FiniteDimensional ℂ V] (hirr : ρ.IsIrreducible)
    (hprod : ∀ g : G, ∃ h : H, ∃ c : G, g = ι h * c ∧ ∀ x : H, Commute (ι x) c) :
    ∃ (S : Subrepresentation (ρ.comp ι)), S.toRepresentation.IsIrreducible ∧
      ∀ v : V, v ≠ 0 → ∃ T : Representation.IntertwiningMap (ρ.comp ι) S.toRepresentation, T v ≠ 0 := by
  classical
  let : ρ.IsIrreducible := hirr
  have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[G] ρ.asModule
  have : Nontrivial V := ρ.asModuleEquiv.symm.surjective.nontrivial
  let β : Representation ℂ H V := ρ.comp ι
  have ht : (⊤ : Subrepresentation β) ≠ ⊥ := by
    intro e
    exact top_ne_bot (congrArg (Subrepresentation.toSubmodule (ρ := β)) e)
  obtain ⟨S, -, hS⟩ := Clifford.exists_isAtom_le β ht
  let α := S.toRepresentation
  have hα : α.IsIrreducible := FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom S hS
  let : α.IsIrreducible := hα
  let j : α.IntertwiningMap β :=
    { toLinearMap := S.toSubmodule.subtype
      isIntertwining' := fun _ => LinearMap.ext fun _ => rfl }
  have hj : j ≠ 0 := by
    have : Nontrivial α.asModule := IsSimpleModule.nontrivial ℂ[H] α.asModule
    have : Nontrivial S.toSubmodule := α.asModuleEquiv.symm.surjective.nontrivial
    obtain ⟨u, hu⟩ := exists_ne (0 : S.toSubmodule)
    intro h
    apply hu
    apply Subtype.ext
    exact congrArg (fun T : α.IntertwiningMap β => T u) h
  let M := α.IntertwiningMap β
  let A := commutingFactorEvaluation ι ρ α
  let ev := LinearEquiv.ofBijective A ⟨intertwinerTensorEvaluation_injective α β,
    commutingFactorEvaluation_surjective ι ρ α hirr hprod j hj⟩
  refine ⟨S, hα, fun v hv => ?_⟩
  let b := Module.Free.chooseBasis ℂ M
  let Q := TensorProduct.equivFinsuppOfBasisLeft (N := S.toSubmodule) b
  have hQ : Q (ev.symm v) ≠ 0 := by
    simpa only [ne_eq, Q.map_eq_zero_iff, ev.symm.map_eq_zero_iff] using hv
  obtain ⟨i, hi⟩ : ∃ i, Q (ev.symm v) i ≠ 0 := by
    by_contra h
    push Not at h
    exact hQ (Finsupp.ext fun i => (h i).trans Finsupp.zero_apply.symm)
  let L : M ⊗[ℂ] S.toSubmodule →ₗ[ℂ] S.toSubmodule := (Finsupp.lapply i).comp Q.toLinearMap
  refine ⟨⟨L.comp ev.symm.toLinearMap, fun g => LinearMap.ext fun x => ?_⟩, hi⟩
  change L (ev.symm (β g x)) = α g (L (ev.symm x))
  have he (t : M ⊗[ℂ] S.toSubmodule) : ev (TensorProduct.map LinearMap.id (α g) t) = β g (ev t) := by
    have h : ev.toLinearMap.comp (TensorProduct.map LinearMap.id (α g)) = (β g).comp ev.toLinearMap := by
      apply TensorProduct.ext'
      intro T u
      exact Representation.IntertwiningMap.isIntertwining α β T g u
    exact LinearMap.congr_fun h t
  have he' : ev.symm (β g x) = TensorProduct.map LinearMap.id (α g) (ev.symm x) := by
    apply ev.injective
    rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [he']
  have hL : L.comp (TensorProduct.map LinearMap.id (α g)) = (α g).comp L := by
    apply TensorProduct.ext'
    intro T u
    change Q (T ⊗ₜ[ℂ] α g u) i = α g (Q (T ⊗ₜ[ℂ] u) i)
    simp only [Q, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul]
  exact LinearMap.congr_fun hL (ev.symm x)

end Langlands
