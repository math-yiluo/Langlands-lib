import Langlands.Endoscopy.CoTempered.HighlyNonTempered
import Langlands.Endoscopy.CoTempered.StarEquation

/-! # Highly non-tempered realizations of star data -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet HarmonicAnalysis

universe u g r i o l

/-- The unique irreducible quotient is preserved by an isomorphism of representations. -/
theorem HasHead.of_equiv {H : LocalGroup.{g}} {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ H.X V} {σ' : Representation ℂ H.X W}
    (e : σ.Equiv σ') {π : H.Irr.{g,r}} (h : HasHead σ π) : HasHead σ' π := by
  obtain ⟨q, hq, hk⟩ := h
  refine ⟨q.comp e.symm.toIntertwiningMap, ?_, ?_⟩
  · intro y
    obtain ⟨v, rfl⟩ := hq y
    exact ⟨e v, by simp⟩
  · intro U hU t ht
    have hsurj : Function.Surjective (t.comp e.toIntertwiningMap) := by
      intro u
      obtain ⟨w, rfl⟩ := ht u
      exact ⟨e.symm w, by simp⟩
    have hker := hk U hU (t.comp e.toIntertwiningMap) hsurj
    ext w
    have hw := congrArg (fun N => e.symm w ∈ N) hker
    simpa using hw

/-- An HNT realization of star data `D`: the data of Definition 6.4.1 for the classes of `D`,
with `ψ_GL = ρ ⊠ S_a ⊠ S_b` for the lengths `a, b` of `D`. The class `π₀` of `D.inducing` has
standard module `I(m₀) ⋊ τ₀`; the tempered class `τ` of `D.residual` is allowed by
`HNTTempered` (`τ = τ₀` if `b` is even, `τ ↪ Δ([-α, α]_ρ) ⋊ τ₀` if `b` is odd); and the selected
standard module `D.std` is isomorphic to the actual induction `I(m) ⋊ τ`,
`m = m₀ + 2[-α + β, α + β]_ρ + ⋯ + 2[-α + κ, α + κ]_ρ`, along a standard parabolic subgroup
with the segments in an order of non-increasing midpoints. -/
structure HNTRealization (D : StarData.{u,g,r,i,o}) {Λ : Type l} (S : StandardModules.{g,r,l} Λ)
    (ρ : Λ) where
  /-- The multisegment `m₀` of the standard module of `π₀`. -/
  m₀ : HalfMultisegment Λ
  /-- The group of the tempered representation `τ₀`. -/
  K₀ : LocalGroup.{g}
  /-- The tempered representation `τ₀` of the standard module of `π₀`. -/
  τ₀ : K₀.Irr.{g,r}
  /-- `I(m₀) ⋊ τ₀` is the standard module of `π₀`. -/
  standard₀ : S.IsStandardModule (D.inducing.packet.label D.inducing.occ) m₀ τ₀
  /-- The class of `D.residual` is a tempered representation allowed in Definition 6.4.1. -/
  tempered : S.HNTTempered ρ D.factors.a D.factors.b τ₀ (D.residual.packet.label D.residual.occ)
  /-- The standard parabolic subgroup and the enumeration of `m`. -/
  induced : S.Induced D.ambient.group D.residual.group (m₀.hnt ρ D.factors.a D.factors.b)
  /-- The segments are enumerated by non-increasing midpoints. -/
  antitone : Antitone fun j => (induced.seg j).mid
  /-- `D.std` is the induction `I(m) ⋊ τ`. -/
  equiv : D.std.act.Equiv (induced.ind (D.residual.packet.label D.residual.occ))

namespace HNTRealization

variable {D : StarData.{u,g,r,i,o}} {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {ρ : Λ}

/-- `I(m) ⋊ τ` is the standard module of the class `π` of `D.ambient`. -/
theorem isStandardModule (R : HNTRealization D S ρ) :
    S.IsStandardModule (D.ambient.packet.label D.ambient.occ)
      (R.m₀.hnt ρ D.factors.a D.factors.b) (D.residual.packet.label D.residual.occ) :=
  ⟨R.standard₀.1.hnt ρ _ _, R.tempered.1, R.induced, R.antitone, HasHead.of_equiv R.equiv D.head⟩

/-- The class `π` of `D.ambient` is highly non-tempered (Definition 6.4.1). -/
theorem isHighlyNonTempered (R : HNTRealization D S ρ) :
    S.IsHighlyNonTempered (D.ambient.packet.label D.ambient.occ) ρ D.factors.a D.factors.b
      R.m₀ R.τ₀ :=
  ⟨D.residual.group, _, R.tempered, R.isStandardModule⟩

end HNTRealization

end Langlands.Endoscopy.CoTempered
