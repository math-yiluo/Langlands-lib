import Langlands.Endoscopy.CoTempered.MixedDualSequence

/-! # Identifying the subrepresentation map of a signed extension -/

noncomputable section
namespace Langlands.Endoscopy
universe g u v w a t

namespace CoTempered.MixedTransition.Extension
variable {G : Type g} [Group G] {U : Type u} [AddCommGroup U] [Module ℂ U]
  {V : Type v} [AddCommGroup V] [Module ℂ V] {W : Type w} [AddCommGroup W] [Module ℂ W]
  {L : Type a} [AddCommGroup L] [Module ℂ L]
  {δ : Representation ℂ G U} {I : Representation ℂ G V} {π : Representation ℂ G W}
  {ρ : Representation ℂ G L} (e : Extension δ I π)

/-- Factor an intertwiner killed by the quotient through the inclusion. -/
def liftKernel (i : ρ.IntertwiningMap I) (h : ∀ x, e.q (i x) = 0) :
    ρ.IntertwiningMap δ := by
  have hr (x : L) : i x ∈ e.j.toLinearMap.range := by
    rw [e.exactness]
    exact h x
  let f := LinearEquiv.ofInjective e.j.toLinearMap e.inj
  let b := f.symm.toLinearMap ∘ₗ i.toLinearMap.codRestrict _ hr
  have hb (x : L) : e.j (b x) = i x :=
    LinearEquiv.ofInjective_symm_apply e.j.toLinearMap (h := e.inj) ⟨i x,hr x⟩
  refine b.intertwiningMap_of_isIntertwiningMap ρ δ (fun g x => ?_)
  apply e.inj
  rw [hb,e.j.isIntertwining,hb,i.isIntertwining]

theorem liftKernel_apply (i : ρ.IntertwiningMap I) (h : ∀ x, e.q (i x) = 0) (x : L) :
    e.j (e.liftKernel i h x) = i x := by
  have hr : i x ∈ e.j.toLinearMap.range := by rw [e.exactness]; exact h x
  exact LinearEquiv.ofInjective_symm_apply e.j.toLinearMap (h := e.inj) ⟨i x,hr⟩

theorem no_section (r : π.IntertwiningMap I) (h : ∀ x, e.q (r x) = x) : False := by
  let p := Representation.IntertwiningMap.id I - r.comp e.q
  have hp (y : V) : e.q (p y) = 0 := by
    change e.q (y - r (e.q y)) = 0
    rw [map_sub,h,sub_self]
  refine e.nonsplit ⟨e.liftKernel p hp,fun x => e.inj ?_⟩
  rw [e.liftKernel_apply]
  have hx : e.j x ∈ e.q.toLinearMap.ker := by
    rw [← e.exactness]
    exact ⟨x,rfl⟩
  change e.j x - r (e.q (e.j x)) = e.j x
  rw [show e.q (e.j x) = 0 from hx,map_zero,sub_zero]

/-- Identify an embedding of a second model with the given map `j` by
choosing the isomorphism of its source. -/
theorem identify (hδ : δ.IsIrreducible) (hπ : π.IsIrreducible) (f : δ.Equiv ρ)
    (i : ρ.IntertwiningMap I) (hi : Function.Injective i) :
    ∃ ι : δ.Equiv ρ, ∀ x, e.j x = i (ι x) := by
  let := hδ
  let := hπ
  let b := i.comp f.toIntertwiningMap
  have hb : Function.Injective b := hi.comp f.injective
  have hz : e.q.comp b = 0 := by
    rcases Representation.IsIrreducible.bijective_or_eq_zero (e.q.comp b) with h | h
    · let a := (e.q.comp b).ofBijective h
      exact (e.no_section (b.comp a.symm.toIntertwiningMap) a.apply_symm_apply).elim
    · exact h
  have h0 (x : U) : e.q (b x) = 0 := congrArg (fun t => t x) hz
  let c := e.liftKernel b h0
  have hc : Function.Injective c := by
    intro x y h
    apply hb
    rw [← e.liftKernel_apply b h0 x,← e.liftKernel_apply b h0 y,h]
  have hbij : Function.Bijective c := by
    rcases Representation.IsIrreducible.bijective_or_eq_zero c with h | h
    · exact h
    · let : Nontrivial U := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) δ.asModule
      obtain ⟨x,hx⟩ := exists_ne (0 : U)
      exact (hx (hc (by rw [h]; rfl))).elim
  let d := c.ofBijective hbij
  refine ⟨d.symm.trans f,fun x => ?_⟩
  change e.j x = b (d.symm x)
  rw [← e.liftKernel_apply b h0]
  exact congrArg e.j (d.apply_symm_apply x).symm

end CoTempered.MixedTransition.Extension

namespace TwistedAubert.GLComplex.Sequence
open CoTempered CoTempered.MixedTransition BaseChange Langlands.Classification.SpehPair
set_option maxHeartbeats 1400000

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData} {n l : ℕ}
    {X Y Z : GLComplex.{u,v} D n} {F : Type t} [Field F] [Algebra F E.Carrier]
    {U V W L : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier)}

/-- Realize the inclusion in the signed extension using any given embedding
of a second terminal model, such as an induction of a smaller inclusion. -/
theorem signedWithInclusion (s : Sequence X Y Z) (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) {M : D.Multisegment.{max u v,u}} (hn : 0 < n)
    (hY : IsStandardQuotient M Y.A) (y : DualPair.{u,v} D Y.A V (supportDegree M) l)
    (x : DualAt.{u,v} D X.A L (supportDegree M)) : letI := D.topology
    Y.θ.toMulEquiv = glTwist σ n hσ → X.A.IsIrreducible → Z.A.IsIrreducible →
    U.IsIrreducible → W.IsIrreducible →
    ∀ i : L.representation.IntertwiningMap V.representation, Function.Injective i →
    ∀ (S : U ≃ₗ[ℂ] U) (A : W ≃ₗ[ℂ] W),
      (∀ g u, S (U.representation g u) = U.representation (glTwist σ n hσ g) (S u)) →
      (∀ g w, A (W.representation g w) = W.representation (glTwist σ n hσ g) (A w)) →
    ∀ (r β : ℂ), X.TerminalComparison U.representation S r →
      Z.TerminalComparison W.representation A β →
      ∃ (e : Extension U.representation V.representation W.representation)
        (ι : U.representation.Equiv L.representation),
        (∀ u, e.j u = i (ι u)) ∧ Nonempty (MixedOperators.Signed e (glTwist σ n hσ) r β S A) := by
  let := D.topology
  intro hp hX hZ hU hW i hi S A hS hA r β ex ez
  obtain ⟨e,hs⟩ := s.signedDual σ hσ hn hY y hp hX hZ hU hW S A hS hA r β ex ez
  have u := TerminalComparison.dualAt (s.inputs.supportLeft y.source) hn hX hU ex
  obtain ⟨ι,hι⟩ := e.identify hU hW (u.model.symm.trans x.model) i hi
  exact ⟨e,ι,hι,hs⟩

end TwistedAubert.GLComplex.Sequence
end Langlands.Endoscopy
