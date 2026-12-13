import Langlands.BaseChange.Unitary.PrincipalSeriesJacquetWeights
import Langlands.Representation.Exponents.DualEigenfunctionalExistence

/-! # Character quotients of representations with character factors -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open Module.End

variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A character quotient, expressed by a nonzero equivariant linear functional. -/
def HasCharacterQuotient (ρ : Representation ℂ G V) (η : G →* ℂˣ) : Prop :=
  ∃ f : V →ₗ[ℂ] ℂ, f ≠ 0 ∧ ∀ g v, f (ρ g v) = (η g : ℂ) * f v

/-- For commuting operators the character quotients are exactly the nonzero generalized
weights. -/
theorem hasCharacterQuotient_iff_weightSpace_ne_bot [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hc : ∀ g h, Commute (ρ g) (ρ h)) (η : G →* ℂˣ) :
    HasCharacterQuotient ρ η ↔ weightSpace ρ (fun g => (η g : ℂ)) ≠ ⊥ := by
  constructor
  · rintro ⟨f, hf, he⟩ hbot
    apply hf
    apply LinearMap.ker_eq_top.mp
    rw [eq_top_iff, ← iSup_weightSpace_eq_top ρ hc]
    refine iSup_le fun ψ x hx => LinearMap.mem_ker.mpr ?_
    by_contra hx0
    have heq : ψ = fun g => (η g : ℂ) := by
      funext g
      let A := ρ g - ψ g • (1 : Module.End ℂ V)
      have hA (v : V) : f (A v) = ((η g : ℂ) - ψ g) * f v := by
        change f (ρ g v - ψ g • v) = _
        rw [map_sub, map_smul, he, smul_eq_mul, sub_mul]
      have hpow (k : ℕ) (v : V) : f ((A ^ k) v) = ((η g : ℂ) - ψ g) ^ k * f v := by
        induction k generalizing v with
        | zero => simp
        | succ k ih => rw [pow_succ, Module.End.mul_apply, ih, hA, ← mul_assoc, ← pow_succ]
      obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).mp ((Submodule.mem_iInf _).mp hx g)
      have hz := hpow k x
      change (A ^ k) x = 0 at hk
      rw [hk, map_zero] at hz
      exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz.symm).resolve_right hx0))).symm
    rw [heq, hbot] at hx
    exact hx0 (by rw [(Submodule.mem_bot ℂ).mp hx, map_zero])
  · intro hn
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    exact DualEigenfunctional.exists_dual_eigenvector ρ hc (fun g => (η g : ℂ)) hx0
      ((Submodule.mem_iInf _).mp hx)

/-- Inclusion of a subrepresentation carries generalized weights into the corresponding
ambient generalized weights. -/
theorem mem_weightSpace_of_subrepresentation {ρ : Representation ℂ G V}
    (S : Subrepresentation ρ) (ψ : G → ℂ) {x : S.toSubmodule}
    (hx : x ∈ weightSpace S.toRepresentation ψ) : x.val ∈ weightSpace ρ ψ := by
  refine (Submodule.mem_iInf _).mpr fun g => ?_
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).mp ((Submodule.mem_iInf _).mp hx g)
  refine (mem_maxGenEigenspace _ _ _).mpr ⟨k, ?_⟩
  have he (m : ℕ) (y : S.toSubmodule) :
      ((ρ g - ψ g • 1) ^ m) y.val = (((S.toRepresentation g - ψ g • 1) ^ m) y).val := by
    induction m generalizing y with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ' (S.toRepresentation g - ψ g • 1), Module.End.mul_apply,
        Module.End.mul_apply, ih]
      rfl
  rw [he, hk]
  rfl

/-- For a representation with commuting action and a filtration by characters, a character
is a quotient exactly when it occurs as a graded piece. -/
theorem HasCharacterFactors.hasCharacterQuotient_iff {R : Rep ℂ G} {ι : Type*}
    {ψ : ι → G →* ℂˣ} {S : Set ι} (h : HasCharacterFactors R ψ S)
    (hc : ∀ g t, Commute (R.ρ g) (R.ρ t)) (η : G →* ℂˣ) :
    HasCharacterQuotient R.ρ η ↔ ∃ j ∈ S, ψ j = η := by
  obtain ⟨m, e, s, he⟩ := h
  have : FiniteDimensional ℂ R := (s.trace_eq_sum_character _ (fun i => (he i).some) 1).1
  rw [hasCharacterQuotient_iff_weightSpace_ne_bot R.ρ hc]
  constructor
  · intro hn
    obtain ⟨j, hj, hjη⟩ := HasCharacterFactors.exists_eq_of_weightSpace_ne_bot
      (R := R) (ψs := ψ) (S := S) ⟨m, e, s, he⟩ _ hn
    exact ⟨j, hj, MonoidHom.ext fun g => Units.ext (hjη g).symm⟩
  rintro ⟨j, hj, rfl⟩
  obtain ⟨i, hi⟩ := e.surjective ⟨j, hj⟩
  have hi' : (e i).val = j := congrArg Subtype.val hi
  have hE := he i
  rw [hi'] at hE
  obtain ⟨E⟩ := hE
  let P := s.subrepresentation i.succ
  have hc' (g t : G) : Commute (P.toRepresentation g) (P.toRepresentation t) := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (LinearMap.congr_fun (hc g t).eq x.val)
  have hq : HasCharacterQuotient P.toRepresentation (ψ j) := by
    let f := E.toLinearEquiv.toLinearMap.comp (s.gradedProjection i).hom.toLinearMap
    refine ⟨f, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := s.gradedProjection_surjective i (E.symm 1)
      have hx' : f x = 1 := by
        change E ((s.gradedProjection i).hom x) = 1
        rw [hx, E.apply_symm_apply]
      exact fun hz => one_ne_zero (hx'.symm.trans (DFunLike.congr_fun hz x))
    · intro g x
      change E ((s.gradedProjection i).hom (P.toRepresentation g x)) = _
      rw [Rep.hom_comm_apply]
      exact LinearMap.congr_fun (E.isIntertwining' g) _
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((hasCharacterQuotient_iff_weightSpace_ne_bot _ hc' _).mp hq)
  exact fun h0 => hx0 (Subtype.ext ((Submodule.mem_bot ℂ).mp
    (h0 ▸ mem_weightSpace_of_subrepresentation P _ hx : x.val ∈ (⊥ : Submodule ℂ R))))

end Langlands.BaseChange.Unitary
