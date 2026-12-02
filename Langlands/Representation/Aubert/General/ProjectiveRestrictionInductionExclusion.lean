import Langlands.Representation.Aubert.General.Parabolic
import Langlands.Representation.Category.RestrictionSubquotients
import Langlands.Representation.Category.Abelian
import Langlands.Representation.Jacquet.Localization

/-!
# Exclusion from normalized induction by a projective restriction

Let `P = M ⋉ U` with `U` closed and unimodular, and let `H` be a subgroup containing `U` with
`G = P H`. A nonzero smooth representation `τ` of `G` whose restriction to `H` is projective
and whose `U`-coinvariants vanish is not a subquotient of a normalized induced representation
`i^G_P θ`. This gives a projective-restriction criterion for the exclusion consequence of
Bernstein–Zelevinsky 2.4 (a) and (d).
-/

noncomputable section

open CategoryTheory

namespace Langlands.Aubert.General

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]

/-- Let `P = M ⋉ U` with `U` closed and unimodular, `H` a subgroup with `U ≤ H` and `G = P H`,
and `τ` a nonzero smooth representation whose restriction to `H` is projective and whose
untwisted `U`-relations exhaust `τ`. Then `τ` is not a subquotient of `i^G_P θ` for any smooth
`θ`.

A subquotient `V ↠ τ` of `i^G_P θ` splits over `H`, giving an `H`-equivariant injection
`ψ : τ → i^G_P θ`. Evaluation at `1` after `ψ` is invariant under `U`, hence vanishes on the
`U`-relations, hence everywhere. By `H`-equivariance `ψ(v)` vanishes on `H`, and by
`P`-covariance on `P H = G`, so `ψ = 0`. -/
theorem not_isSubquotient_normalizedInduction_of_projective_restriction
    {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set G))
    (hδ : IsUnimodularModulus U hU) (H : Subgroup G) (hUH : U ≤ H)
    (hPH : ∀ g : G, ∃ p ∈ P, ∃ x ∈ H, g = p * x)
    {τ : SmoothRep.{0, uG, max uG uV} ℂ G} (hτ : ∃ v : τ, v ≠ 0)
    (hproj : Projective (SmoothRep.restrictSubgroup H τ))
    (hrel : Jacquet.Localization.relations τ.representation U 1 = ⊤)
    (θ : SmoothRep.{0, uG, uV} ℂ M) :
    ¬ SmoothRep.IsSubquotient τ ((normalizedInductionFunctor h hU).obj θ) := by
  intro hsub
  obtain ⟨C, i, q, hi, hq⟩ := SmoothRep.isSubquotient_iff_exists.mp hsub
  have hqe : Epi ((SmoothRep.restrictSubgroupFunctor.{uG, max uG uV} H).map q) :=
    (SmoothRep.epi_iff_surjective _).mpr hq
  obtain ⟨s, hs⟩ := @Projective.factors _ _ _ hproj _ _ (𝟙 _)
    ((SmoothRep.restrictSubgroupFunctor.{uG, max uG uV} H).map q) hqe
  have hsq : ∀ v : τ, SmoothRep.hom q (SmoothRep.hom s v) = v := by
    intro v
    have h1 := DFunLike.congr_fun (congrArg SmoothRep.hom hs) v
    exact h1
  -- The `H`-equivariant section followed by the inclusion, as a linear map.
  let ψ : τ →ₗ[ℂ] ((normalizedInductionFunctor h hU).obj θ) :=
    (SmoothRep.hom i).toLinearMap ∘ₗ (SmoothRep.hom s).toLinearMap
  have hψinj : Function.Injective ψ := by
    intro a b hab
    rw [← hsq a, ← hsq b]
    exact congrArg (SmoothRep.hom q) (hi hab)
  have hψH : ∀ x : G, x ∈ H → ∀ v : τ, ψ (τ.representation x v) =
      ((normalizedInductionFunctor h hU).obj θ).representation x (ψ v) := by
    intro x hx v
    have h1 : SmoothRep.hom s (τ.representation x v) =
        C.representation x (SmoothRep.hom s v) :=
      (SmoothRep.hom s).isIntertwining _ _ ⟨x, hx⟩ v
    change SmoothRep.hom i (SmoothRep.hom s (τ.representation x v)) = _
    rw [h1]
    exact (SmoothRep.hom i).isIntertwining _ _ x _
  -- Evaluation at `1` on the induced representation.
  let ev₁ : ((normalizedInductionFunctor h hU).obj θ) →ₗ[ℂ] θ :=
    { toFun := fun f => Induction.eval P (inducingRepresentation h hU θ) f 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ℓ : τ →ₗ[ℂ] θ := ev₁ ∘ₗ ψ
  -- `ℓ` is invariant under `U`.
  have hℓU : ∀ (u : U) (v : τ), ℓ (τ.representation (u : G) v) =
      ((1 : U →* ℂˣ) u : ℂ) • ℓ v := by
    intro u v
    rw [MonoidHom.one_apply, Units.val_one, one_smul]
    calc ℓ (τ.representation (u : G) v)
        = Induction.eval P (inducingRepresentation h hU θ)
            (((normalizedInductionFunctor h hU).obj θ).representation (u : G) (ψ v)) 1 := by
          rw [← hψH _ (hUH u.2)]
          rfl
      _ = Induction.eval P (inducingRepresentation h hU θ) (ψ v)
            (((⟨(u : G), h.unipotent_le u.2⟩ : P) : G) * 1) := by
          rw [normalizedInductionFunctor_obj_apply, one_mul, mul_one]
      _ = ℓ v := by
          rw [normalizedInductionFunctor_covariant, closedHalfCharacter_unipotent h hU hδ u,
            h.projection_unipotent u, map_one, Units.val_one, one_smul]
          rfl
  have hℓ : ∀ v : τ, ℓ v = 0 := by
    have hle := (Jacquet.Localization.relations_le_ker_iff τ.representation U 1 ℓ).mpr hℓU
    rw [hrel] at hle
    intro v
    exact hle Submodule.mem_top
  -- Hence every `ψ v` vanishes on `H`, and then on `P H = G`.
  have hzero : ∀ v : τ, ψ v = 0 := by
    intro v
    apply Subtype.ext
    apply Subtype.ext
    funext g
    obtain ⟨p, hp, x, hx, rfl⟩ := hPH g
    have hxv : Induction.eval P (inducingRepresentation h hU θ) (ψ v) x = 0 := by
      have h1 : Induction.eval P (inducingRepresentation h hU θ) (ψ v) (1 * x) =
          ℓ (τ.representation x v) := by
        change _ = Induction.eval P (inducingRepresentation h hU θ) (ψ (τ.representation x v)) 1
        rw [hψH x hx v]
        rfl
      rw [one_mul] at h1
      rw [h1]
      exact hℓ _
    have hcov := normalizedInductionFunctor_covariant h hU θ (ψ v) ⟨p, hp⟩ x
    change Induction.eval P (inducingRepresentation h hU θ) (ψ v) (p * x) = 0
    rw [hcov, hxv, map_zero, smul_zero]
  obtain ⟨v, hv⟩ := hτ
  exact hv (hψinj ((hzero v).trans (map_zero ψ).symm))

end Langlands.Aubert.General
