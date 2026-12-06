import Langlands.Representation.Archimedean.GKModule
import Langlands.Representation.Archimedean.PrincipalSeriesAnnihilator

/-! # Finiteness of orthogonal summands detected by a compact generator -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean

open Set
open scoped InnerProductSpace Matrix

section IntertwinerValues

variable {K E : Type*} [Group K] [AddCommGroup E] [Module ℂ E]
  (κ : Representation ℂ K E) {d : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ)

/-- The span of the values of all intertwiners out of a fixed compact type. -/
def compactIntertwinerValueSpan : Submodule ℂ E :=
  ⨆ T : gkIntertwiners κ d τ, T.val.range

theorem finiteDimensional_compactIntertwinerValueSpan
    [FiniteDimensional ℂ (gkIntertwiners κ d τ)] :
    FiniteDimensional ℂ (compactIntertwinerValueSpan κ τ) := by
  let b := Module.finBasis ℂ (gkIntertwiners κ d τ)
  let W : Submodule ℂ E := ⨆ i, (b i).val.range
  have : FiniteDimensional ℂ W := inferInstanceAs
    (FiniteDimensional ℂ (⨆ i, (b i).val.range : Submodule ℂ E))
  apply Submodule.finiteDimensional_of_le (S₂ := W)
  apply iSup_le
  intro T x hx
  obtain ⟨v, rfl⟩ := hx
  have he := congrArg (fun L : gkIntertwiners κ d τ => L.val v) (b.sum_repr T)
  simp only [Submodule.coe_sum, Submodule.coe_smul, LinearMap.sum_apply, LinearMap.smul_apply] at he
  rw [← he]
  exact W.sum_mem fun i _ => W.smul_mem _
    (Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self (b i).val v))

end IntertwinerValues

variable {G H : Type*} [Group G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (β : G →* (H →L[ℂ] H)) {K : Subgroup G}
  (hunit : ∀ g x y, ⟪β g x, β g y⟫_ℂ = ⟪x, y⟫_ℂ)
  {d : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ)

local notation "κ" => linearRepresentation (β.comp (Subgroup.subtype K))

include hunit in
/-- A compact type with finitely many intertwiners and an intertwiner whose
image generates densely under the full action detects only finitely many
pairwise orthogonal nonzero closed invariant subspaces. -/
theorem finite_orthogonalFamily_of_dense_compactIntertwiner
    [FiniteDimensional ℂ (gkIntertwiners κ d τ)]
    (T : gkIntertwiners κ d τ)
    (hgen : Dense (Submodule.span ℂ (Set.range fun x : G × (Fin d → ℂ) =>
      β x.1 (T.val x.2)) : Set H))
    (A : Set (Submodule ℂ H))
    (hne : ∀ P ∈ A, P ≠ ⊥) (hclosed : ∀ P ∈ A, IsClosed (P : Set H))
    (hinv : ∀ P ∈ A, ∀ (g : G) x, x ∈ P → β g x ∈ P)
    (horth : A.Pairwise fun P Q => P ⟂ Q) :
    A.Finite := by
  classical
  let proj (P : A) : H →L[ℂ] H :=
    letI : CompleteSpace P.val := (hclosed P.val P.property).completeSpace_coe
    P.val.starProjection
  have hcomm (P : A) (g : G) (x : H) : proj P (β g x) = β g (proj P x) := by
    let : CompleteSpace P.val := (hclosed P.val P.property).completeSpace_coe
    exact PrincipalSeriesAnnihilator.starProjection_equivariant
      (ρ := linearRepresentation β) hunit (hinv P.val P.property) g x
  let projectIntertwiner (P : A) : gkIntertwiners κ d τ :=
    ⟨(proj P).toLinearMap.comp T.val, fun k v => by
      change proj P (T.val (τ k *ᵥ v)) = β (k : G) (proj P (T.val v))
      rw [T.property k v]
      exact hcomm P k (T.val v)⟩
  have hnonzero (P : A) : ∃ v, (projectIntertwiner P).val v ≠ 0 := by
    by_contra! hzero
    have hker : Submodule.span ℂ (Set.range fun x : G × (Fin d → ℂ) =>
        β x.1 (T.val x.2)) ≤ (proj P).toLinearMap.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨g, v⟩, rfl⟩
      change proj P (β g (T.val v)) = 0
      rw [hcomm, show proj P (T.val v) = 0 from hzero v, map_zero]
    have hzeroAll (x : H) : proj P x = 0 := by
      have hclosedKer : IsClosed {y : H | proj P y = 0} :=
        isClosed_eq (proj P).continuous continuous_const
      have hset := closure_minimal (show _ ⊆ {y : H | proj P y = 0} from hker) hclosedKer
      rw [hgen.closure_eq] at hset
      exact hset (Set.mem_univ x)
    apply hne P.val P.property
    apply le_antisymm _ bot_le
    intro x hx
    let : CompleteSpace P.val := (hclosed P.val P.property).completeSpace_coe
    have hxself : proj P x = x := Submodule.starProjection_eq_self_iff.mpr hx
    exact (Submodule.mem_bot ℂ).mpr (hxself.symm.trans (hzeroAll x))
  choose v hv using hnonzero
  let W := compactIntertwinerValueSpan κ τ
  have : FiniteDimensional ℂ W := finiteDimensional_compactIntertwinerValueSpan κ τ
  let w (P : A) : W := ⟨(projectIntertwiner P).val (v P),
    (le_iSup (fun L : gkIntertwiners κ d τ => L.val.range) (projectIntertwiner P)) ⟨v P, rfl⟩⟩
  have hw (P : A) : (w P : H) ∈ P.val := by
    let : CompleteSpace P.val := (hclosed P.val P.property).completeSpace_coe
    exact P.val.starProjection_apply_mem (T.val (v P))
  have hl : LinearIndependent ℂ w := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · exact fun P h => hv P (congrArg Subtype.val h)
    · intro P Q hPQ
      change ⟪(w P : H), (w Q : H)⟫_ℂ = 0
      exact (horth P.property Q.property (fun h => hPQ (Subtype.ext h))).inner_eq (hw P) (hw Q)
  exact hl.finite

end Langlands.Archimedean
