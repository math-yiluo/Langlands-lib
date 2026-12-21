import Langlands.Endoscopy.CoTempered.AubertLeviTermProof
import Langlands.Endoscopy.CoTempered.RationalJacquetSupport
import Langlands.Representation.Smooth.Transfer.SubquotientProof
import Langlands.Representation.Smooth.Admissibility.Extension

/-! # Restriction of transported product constituents to the general linear group -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.AubertLevi
open WeylBranchPieces
open scoped TensorProduct

universe u v
variable {L M H E : Type u} [Group L] [TopologicalSpace L] [Group M] [TopologicalSpace M]
  [Group H] [TopologicalSpace H] [Field E] [TopologicalSpace E] {n : ℕ}

/-- The second factor inherits the locally profinite group hypotheses from the Levi. -/
theorem second_topology [IsTopologicalGroup L] [T2Space L] [LocallyCompactSpace L]
    [TotallyDisconnectedSpace L] (e : L ≃ₜ* GeneralLinear n E × H) :
    IsTopologicalGroup H ∧ T2Space H ∧ LocallyCompactSpace H ∧ TotallyDisconnectedSpace H := by
  let f : H →* L := e.symm.toMonoidHom.comp (MonoidHom.inr _ H)
  let r : L → H := fun l => (e l).2
  have hi : Function.LeftInverse r f := by
    intro h
    change (e (e.symm (1, h))).2 = h
    rw [e.apply_symm_apply]
  have hf : Continuous f := e.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hb := hi.isClosedEmbedding e.continuous.snd hf
  exact ⟨hb.isEmbedding.isInducing.isTopologicalGroup f, hb.isEmbedding.t2Space,
    hb.locallyCompactSpace, hb.isEmbedding.isTotallyDisconnected_range.mp (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

abbrev productAction (e : L ≃ₜ* GeneralLinear n E × H)
    (ρ : SmoothRep.{0,u,v} ℂ (GeneralLinear n E)) (σ : SmoothRep.{0,u,v} ℂ H) :
    Representation ℂ L (ρ ⊗[ℂ] σ) :=
  (Representation.tprod (ρ.representation.comp (MonoidHom.fst _ H))
    (σ.representation.comp (MonoidHom.snd (GeneralLinear n E) _))).comp e.toMonoidHom

/-- Smoothness of a subquotient of the underlying action. -/
theorem smooth_subquotient (A : SmoothRep.{0,u,v} ℂ L) {V : Type v} [AddCommGroup V] [Module ℂ V]
    (Y : Representation ℂ L V) (hs : IsSubquotient A.representation Y) : IsSmooth Y := by
  obtain ⟨U, q, hq⟩ := hs
  exact isSmooth_of_surjective q hq (isSmooth_subrepresentation A.isSmooth U)

/-- The inverse transport has prescribed action on the GL factor. A nonzero
vector of the second factor embeds the reflected GL action in the restriction. -/
theorem first_subquotient (e : L ≃ₜ* GeneralLinear n E × H)
    (ρ : SmoothRep.{0,u,v} ℂ (GeneralLinear n E)) (σ : SmoothRep.{0,u,v} ℂ H)
    (hi : (productAction e ρ σ).IsIrreducible) (a : GeneralLinear n E ≃ₜ* GeneralLinear n E)
    (b : GeneralLinear n E) (f : GeneralLinear n E →* L)
    (hf : ∀ g, f g = first e (b * a g * b⁻¹)) :
    IsSubquotient ((productAction e ρ σ).comp f) (SmoothRep.pullback a ρ).representation := by
  have hnt : Nontrivial (ρ ⊗[ℂ] σ) :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ L) (productAction e ρ σ).asModule
  have : Nontrivial σ := by
    by_contra! h
    exact (not_nontrivial_iff_subsingleton.mpr (by infer_instance : Subsingleton (ρ ⊗[ℂ] σ))) hnt
  obtain ⟨z, hz⟩ := exists_ne (0 : σ)
  let d := (TensorProduct.mk ℂ ρ σ).flip z ∘ₗ ρ.representation b
  let j : (SmoothRep.pullback a ρ).representation.IntertwiningMap ((productAction e ρ σ).comp f) :=
    { toLinearMap := d
      isIntertwining' := fun g => by
        ext x
        change ρ at x
        change (ρ.representation b (ρ.representation (a g) x)) ⊗ₜ[ℂ] z =
          TensorProduct.map (ρ.representation (e (f g)).1) (σ.representation (e (f g)).2)
            (ρ.representation b x ⊗ₜ[ℂ] z)
        rw [hf, show ∀ t, e (first e t) = (t, 1) from fun t => e.apply_symm_apply (t, 1),
          TensorProduct.map_tmul, map_one]
        change (ρ.representation b (ρ.representation (a g) x)) ⊗ₜ[ℂ] z =
          (ρ.representation (b * a g * b⁻¹) (ρ.representation b x)) ⊗ₜ[ℂ] z
        rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel_right] }
  have hj : Function.Injective j := by
    apply (injective_iff_map_eq_zero j.toLinearMap).mpr
    intro x hx
    change ρ at x
    by_contra hn
    have hbx : ρ.representation b x ≠ 0 := by
      intro he
      have ht := congrArg (ρ.representation b⁻¹) he
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, map_zero] at ht
      exact hn ht
    exact TensorMultiplicity.tmul_ne_zero (K := ℂ) hbx hz hx
  let q := Classification.JuxtaposedShuffle.rangeEquivOfInjective j hj
  exact ⟨j.range, q.symm.toIntertwiningMap, q.symm.surjective⟩

/-- Extract the GL subquotient after both the group change and restriction. -/
theorem transported_first (t : L ≃ₜ* M) (e : L ≃ₜ* GeneralLinear n E × H)
    (ρ : SmoothRep.{0,u,v} ℂ (GeneralLinear n E)) (σ : SmoothRep.{0,u,v} ℂ H)
    (hi : (productAction e ρ σ).IsIrreducible) (a : GeneralLinear n E ≃ₜ* GeneralLinear n E)
    (b : GeneralLinear n E) (f : GeneralLinear n E →* M)
    (hf : ∀ g, t.symm (f g) = first e (b * a g * b⁻¹)) (Z : SmoothRep.{0,u,v} ℂ M)
    (hsm : IsSmooth (productAction e ρ σ))
    (hs : SmoothRep.IsSubquotient (SmoothRep.pullback t.symm (SmoothRep.of _ hsm)) Z) :
    IsSubquotient (Z.representation.comp f) (SmoothRep.pullback a ρ).representation := by
  have hr := (SmoothRep.isSubquotient_iff_representation.mp hs).comp f
  exact hr.trans (first_subquotient e ρ σ hi a b (t.symm.toMonoidHom.comp f) hf)

end Langlands.Endoscopy.CoTempered.AubertLevi
