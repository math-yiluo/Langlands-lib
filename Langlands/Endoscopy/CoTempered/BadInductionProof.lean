import Langlands.Endoscopy.CoTempered.BadInduction
import Langlands.Representation.ScalarSubReduction

/-! # Uniqueness of the tempered datum in irreducible induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification HarmonicAnalysis StandardModules ScalarSubReduction

universe g r l o

/-- Any irreducible subquotient of an induction isomorphic to an irreducible
representation has that representation's class. -/
theorem StandardModules.Occurs.eq_of_equiv {H : LocalGroup.{g}}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {R : Representation ℂ H.X V}
    {π ρ : H.Irr.{g,r}} (h : Occurs R ρ) (e : R.Equiv (H.model π).representation) :
    ρ = π := by
  obtain ⟨U, q, hq⟩ := h
  obtain ⟨hπ, eqπ⟩ := π.val.exists_eq.choose_spec
  obtain ⟨hρ, eqρ⟩ := ρ.val.exists_eq.choose_spec
  let : (H.model π).representation.IsIrreducible := hπ
  let : (H.model ρ).representation.IsIrreducible := hρ
  let : Nontrivial (H.model ρ) :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ H.X) (H.model ρ).representation.asModule
  let i := e.toIntertwiningMap.comp (inclusion R U)
  have hi : Function.Injective i := e.toLinearEquiv.injective.comp (inclusion_injective R U)
  have hi' : Function.Surjective i := by
    apply (Representation.IsIrreducible.surjective_or_eq_zero i).resolve_right
    intro hzero
    obtain ⟨v, hv⟩ := exists_ne (0 : H.model ρ)
    obtain ⟨w, rfl⟩ := hq v
    have hw : w = 0 := hi (by rw [hzero]; rfl)
    exact hv (by rw [hw]; exact q.toLinearMap.map_zero)
  let u := i.ofBijective ⟨hi, hi'⟩
  let f := q.comp u.symm.toIntertwiningMap
  have hf : Function.Surjective f := hq.comp u.symm.toLinearEquiv.surjective
  have hf' : Function.Injective f := by
    apply (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right
    intro hzero
    obtain ⟨v, hv⟩ := exists_ne (0 : H.model ρ)
    obtain ⟨w, rfl⟩ := hf v
    exact hv (by rw [hzero]; rfl)
  apply Subtype.ext
  exact eqρ.symm.trans (((SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv hρ hπ).mpr
    ⟨(f.ofBijective ⟨hf', hf⟩).symm⟩).trans eqπ)

theorem badInduction : BadInductionStatement.{g,r,l,o} := by
  intro Λ S H H₀ K K₀ k d D A T γ π₀ m τ₀ π ht hu hγ hπ₀ he J _ hj classes dec
  obtain ⟨e⟩ := he
  have member (j : J) : CentralMember T τ₀ (classes j) :=
    ⟨dec.inc j, Function.LeftInverse.injective (g := dec.proj j) (dec.retract j)⟩
  have std (σ : K.Irr.{g,r}) (h : CentralMember T τ₀ σ) :
      S.IsStandardModule π (m + S.positive d) σ := by
    obtain ⟨ρ, hρ, hocc⟩ := ht γ π₀ m τ₀ σ hγ hπ₀ h
    rwa [← hocc.eq_of_equiv e]
  obtain ⟨j⟩ := hj
  have hstd := std _ (member j)
  have huniq (σ : K.Irr.{g,r}) (h : CentralMember T τ₀ σ) : σ = classes j :=
    hu π _ _ _ (std σ h) hstd
  exact ⟨classes j, hstd.2.1, hstd, fun σ =>
    ⟨huniq σ, fun eq => eq.symm ▸ member j⟩, fun k => huniq _ (member k)⟩

end Langlands.Endoscopy.CoTempered
