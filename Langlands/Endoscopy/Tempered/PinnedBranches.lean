import Langlands.Endoscopy.Tempered.PinnedBranchesStatement
import Langlands.Endoscopy.Tempered.PinnedExterior
import Langlands.Endoscopy.Tempered.SignedPlaceAction
import Langlands.Endoscopy.Tempered.ExteriorCell
import Langlands.Representation.Category.FiniteIndexRestriction

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open GenericIntertwining Whittaker InducedWhittaker FiniteLocal
open scoped Classical

universe u v w i g r o a j t q f k l

namespace PinnedBranches

section Endpoint
open FiniteIndexRestriction
variable {G : Type g} [Group G] [Subsingleton G]
    {V V' : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

private theorem line (π : Representation ℂ G V) (hi : π.IsIrreducible) :
    Module.finrank ℂ V = 1 := by
  obtain ⟨v, hv⟩ := exists_ne_zero π hi
  apply (finrank_eq_one_iff_of_nonzero v hv).mpr
  apply top_unique
  rw [← span_orbit_eq_top π hi hv]
  apply Submodule.span_mono
  rintro _ ⟨g, rfl⟩
  simp [Subsingleton.elim g (1 : G)]

private theorem equivalent (π : Representation ℂ G V) (π' : Representation ℂ G V')
    (hi : π.IsIrreducible) (hi' : π'.IsIrreducible) : Nonempty (π.Equiv π') := by
  have h := line π hi
  have h' := line π' hi'
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by rw [h]; exact one_pos)
  have : FiniteDimensional ℂ V' := Module.finite_of_finrank_pos (by rw [h']; exact one_pos)
  refine ⟨.mk (LinearEquiv.ofFinrankEq _ _ (h.trans h'.symm)) ?_⟩
  intro g
  rw [Subsingleton.elim g (1 : G), map_one, map_one]
  rfl

private theorem rank (π : Representation ℂ G V) (hi : π.IsIrreducible)
    (N : Subgroup G) (ξ : N →* ℂˣ) : Module.finrank ℂ (functionals N ξ π) = 1 := by
  have h : functionals N ξ π = ⊤ := by
    apply top_unique
    intro ℓ _
    change ∀ n : N, ∀ v : V, ℓ (π (n : G) v) = (ξ n : ℂ) * ℓ v
    intro n v
    simp [Subsingleton.elim n (1 : N)]
  rw [h, finrank_top, Subspace.dual_finrank_eq, line π hi]

end Endpoint

private theorem cover {G : Type g} [Group G] (H : Subgroup G)
    (η : G →* ℂˣ) (sign : ∀ z, (η z : ℂ) = if z ∈ H then 1 else -1)
    (δ : G) (he : δ ∉ H) (hsq : δ ^ 2 = 1) (x : G) : x ∈ H ∨ ∃ h : H, x = δ * h := by
  by_cases hx : x ∈ H
  · exact .inl hx
  have hm : δ * x ∈ H := by
    by_contra h
    have e := sign (δ * x)
    rw [map_mul, Units.val_mul, sign, sign, ite_eq_right h, ite_eq_right he, ite_eq_right hx] at e
    norm_num at e
  exact .inr ⟨⟨δ * x, hm⟩, by change x = δ * (δ * x); rw [← mul_assoc, ← sq, hsq, one_mul]⟩

private theorem select {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] {V : Type r} [AddCommGroup V] [Module ℂ V]
    {H U : Subgroup G} {χ : U →* ℂˣ} {δ : G} {D : Parabolic G} {w : Lift D D}
    {τ : Representation ℂ D.M V} {T : (D.ind τ).IntertwiningMap (D.ind (w.act τ))}
    {L : Submodule ℂ (Module.Dual ℂ V)}
    (h : ExteriorEquations H U χ δ D w τ T L) (ω : L) (hn : ω.val ≠ 0) :
    OuterEquationData H U χ δ D w τ T ω.val := by
  obtain ⟨hw, hs, hp, Q, ε, C, C', q, he, hl, hl', hq, hm, hc, ho, hk, hω⟩ := h
  obtain ⟨Λ, Λ', hΛ⟩ := hω ω hn
  exact ⟨hw, hs, hp, Q, ε, C, C', q, Λ, Λ', he, hl, hl', hq, hm, hc, ho, hk, hΛ⟩

end PinnedBranches

open PinnedBranches

set_option maxHeartbeats 3000000 in
theorem pinnedBranches : PinnedBranchesStatement.{u,v,w,i,g,r,o,a,j,t,q,f,k,l} := by
  intro P _ _ _ S e δ U χ s h hu hδ split hcels hpin
  have hh := h
  obtain ⟨kind, out, component, he, hsq, -, -, det, unique⟩ := hh
  rcases hcels with ⟨hdeg, lines, cells, hs⟩ | ⟨hB, hx, ⟨b⟩, hP, cells, hs⟩
  · have hc := pinnedExterior P S e kind out split hdeg lines δ U χ he hsq hu hδ det unique
      cells hs hpin
    exact ⟨.inr hc, exteriorCell P S hc⟩
  suffices houter : S.Exterior from ⟨.inl houter, (signedPlaceAction P S).2 houter⟩
  have : Subsingleton (P.B.group P.p.residual).X :=
    hB _ ((P.B.group_eq _).trans hx)
  have irr (a : P.residualOcc) : (residualPart P a).IsIrreducible :=
    ((P.B.packet P.p.residual).label a).val.exists_eq.choose_spec.choose
  refine ⟨kind, out, split, δ, U, χ, he, hsq, hu, hδ, det, unique, ?_, ?_, ?_⟩
  · exact fun a => .inr (rank _ (irr a) _ _)
  · rcases component with hbad | ⟨-, -, -, -, η, _, sign, -⟩
    · exact (hbad.1 kind).elim
    refine .inr ⟨hP, δ, hu, he, by rwa [← sq], cover P.H η sign δ he hsq, hδ, cells, hs,
      b, Module.nontrivial_of_finrank_pos (R := ℂ) ?_, ?_⟩
    · rw [rank _ (irr b)]
      exact one_pos
    · intro a _
      exact ResidualCount.distinct P.B P.p.residual S.free a b
        (equivalent _ _ (irr a) (irr b))
  · intro c ω hn
    obtain ⟨Z, w, hw, hcomp⟩ := hpin c ⟨ω, 0, fun heq => hn (congrArg Subtype.val heq)⟩
    exact ⟨Z, w, hw, select hcomp.equations ω hn⟩

end Langlands.Endoscopy.Tempered
