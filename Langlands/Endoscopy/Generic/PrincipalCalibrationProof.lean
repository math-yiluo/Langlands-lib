import Langlands.Endoscopy.Generic.PrincipalCalibration
import Langlands.Endoscopy.Generic.TableMultiplicityProof

/-! # Principal comparison on trivial and positive-degree rows -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Whittaker

universe u v w i g r o j b h z e a m p k y l q

private theorem trivialLine {G : Type h} [Group G] [Subsingleton G]
    (U : Subgroup G) (χ : U →* ℂˣ) {V : Type z} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (hirr : π.IsIrreducible) :
    (∀ Ω ℓ : functionals U χ π, Ω.val ≠ 0 → ∃ b : ℂ, ℓ = b • Ω) ∧
      Nontrivial (functionals U χ π) := by
  have hs := (Representation.irreducible_iff_isSimpleModule_asModule _).mp hirr
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) π.asModule
  constructor
  · intro Ω ℓ hn
    obtain ⟨v, hv⟩ : ∃ v, Ω.val v ≠ 0 := by
      by_contra! h
      exact hn (LinearMap.ext h)
    let S := Submodule.span ℂ {v}
    have hS : ∀ g, ∀ x ∈ S, π g x ∈ S := by
      intro g x hx
      rw [Subsingleton.elim g 1, map_one, Module.End.one_apply]
      exact hx
    have top : S = ⊤ := by
      rcases hirr.eq_bot_or_eq_top (⟨S, hS⟩ : Subrepresentation π) with h | h
      · have hvS : v ∈ S := Submodule.subset_span (Set.mem_singleton v)
        have eq : S = ⊥ := congrArg Subrepresentation.toSubmodule h
        rw [eq, Submodule.mem_bot] at hvS
        exact False.elim (hv (by rw [hvS, map_zero]))
      · exact congrArg Subrepresentation.toSubmodule h
    refine ⟨ℓ.val v / Ω.val v, Subtype.ext (LinearMap.ext fun x => ?_)⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (show x ∈ S by rw [top]; trivial)
    change ℓ.val (a • v) = ℓ.val v / Ω.val v * Ω.val (a • v)
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm, div_mul_cancel₀ _ hv]
  · have h : functionals U χ π = ⊤ := by
      apply top_unique
      intro ℓ _ n v
      rw [Subsingleton.elim n 1]
      simp
    rw [h, Submodule.nontrivial_iff_ne_bot]
    exact top_ne_bot

set_option maxHeartbeats 700000 in
/-- Total multiplicity one at a table key with the principal data. -/
theorem principalCalibration :
    PrincipalCalibrationStatement.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,y,l,q} := by
  intro F _ _ _ _ _ W _ _ K B D x X w' hp ht he data
  cases data with
  | trivial _ hc =>
    obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp hc
    have h := fun a => trivialLine w'.U w'.χ (X.Q.π a) (X.Q.irr a)
    exact ⟨fun a => (h a).1, i, (h i).2, fun j _ => hi j⟩
  | gl H occ labels p₀ E σ hσ ψ n μ α ρ ha aρ ℓ C ψ₀ hs hn
      dV A S t₀ r₀ d M f U c Δ j₀ measure twist irr nz fixed lim regular lower germ
      approx stable inv pos isolate indep fibre orb scaled outer transfer lattice =>
    obtain ⟨horbit, -, unique⟩ := tableMultiplicity B D x X w' H occ hp ht he labels p₀ E σ hσ ψ n
      μ α ρ ha aρ ℓ measure twist irr nz fixed C ψ₀ hs hn dV A S t₀ r₀ d lim regular lower germ
      approx stable inv pos isolate indep M f U c Δ fibre orb scaled outer transfer.1 transfer.2 j₀ lattice
    exact ⟨horbit.2.2.2, unique⟩

end Langlands.Endoscopy.Generic
