import Langlands.Endoscopy.Real.StableExtensionFibreStatement
import Langlands.Endoscopy.Real.ExtensionTransport
import Langlands.Endoscopy.Real.ComponentCharacterExtensionProof
import Langlands.Endoscopy.Real.BoundedExtensionTwistProof
import Langlands.Representation.RealReductive.IndexTwoExtension
import Langlands.Representation.RealReductive.CosetTraceTwistProof

/-! # The bijection and weighted trace on a stable extension fibre -/

open SemidirectProduct Langlands.RealReductive Langlands.Analysis.OperatorIdeals

namespace Langlands.Endoscopy.Real

universe u v w s t

/-- The stable extension fibre is nonempty, matches labels bijectively with bounded
extensions on the given space, and has a well-defined weighted coset trace. -/
theorem stableExtensionFibre : StableExtensionFibreStatement.{u,v,w,s,t} := by
  intro G _ _ _ A _ _ _ a ha hA φ hc C _ _ q hq η π hir hu hs R hr hj hm
  have hcard : Nat.card A = 2 := by
    refine Nat.card_eq_two_iff.mpr ⟨1, a, ha.symm, Set.eq_univ_of_forall ?_⟩
    intro b
    exact Set.mem_insert_iff.mpr ((hA b).imp_right Set.mem_singleton_iff.mpr)
  obtain ⟨hne, htrans⟩ := componentCharacterExtension q hq hcard η
  obtain ⟨M, ⟨heq, hcompat⟩, -⟩ := ExtensionTransportStatement.of_indexTwo
    extensionTransport indexTwoExtension a ha hA φ hc π hir hu hs R hr hj hm
  -- Every packet equivalence detects the same action on the fixed space.
  have action (σ) (Q) (hQ : IsPacketExtension π R σ Q) (p) (x) :
      Q p x = (M σ).val p x := by
    obtain ⟨hres, e, he⟩ := hQ
    have heG (g : G) (y : π.Space) : e (π.action g y) = (R σ).action (inl g) (e y) := by
      rw [← hres]
      exact he (inl g) y
    apply e.injective
    exact (he p x).trans (hcompat σ e.toContinuousLinearMap heG p x).symm
  have byLabel (σ) : ∃! Q, IsPacketExtension π R σ Q := by
    obtain ⟨j, hj'⟩ := hj σ
    have hsurj := (indexTwoExtension a ha hA φ hc π hir hu hs).2
      (R σ) (hr σ).1 (hr σ).2 j hj'
    let e := (LinearIsometryEquiv.ofSurjective j hsurj).toContinuousLinearEquiv
    let Q := e.symm.conjContinuousAlgEquiv.toAlgEquiv.toMonoidHom.comp (R σ).action
    have he (p) (x) : e (Q p x) = (R σ).action p (e x) := e.apply_symm_apply _
    have hQ : IsPacketExtension π R σ Q := by
      refine ⟨?_, e, he⟩
      exact MonoidHom.ext fun g => ContinuousLinearMap.ext fun x =>
        e.injective ((he (inl g) x).trans (hj' g x).symm)
    refine ⟨Q, hQ, fun Q' hQ' => ?_⟩
    exact MonoidHom.ext fun p => ContinuousLinearMap.ext fun x =>
      (action σ Q' hQ' p x).trans (action σ Q hQ p x).symm
  -- Use one matched pair as the origin for both character actions.
  obtain ⟨ρ⟩ := hne
  obtain ⟨P, hP, -⟩ := byLabel ρ
  have twist_iff (Q : (G ⋊[φ] A) →* (π.Space →L[ℂ] π.Space)) (χ : A →* ℂˣ) :
      IsPacketExtension π R (ρ.twist χ) Q ↔ ∀ p x, Q p x = (χ p.right : ℂ) • P p x := by
    obtain ⟨F, hF, huniq⟩ := byLabel (ρ.twist χ)
    have htw (p) (x) : F p x = (χ p.right : ℂ) • P p x := by
      rw [action _ F hF, heq, action _ P hP]
      rfl
    constructor
    · intro hQ
      rw [huniq Q hQ]
      exact htw
    · intro hQ
      have h : Q = F := MonoidHom.ext fun p => ContinuousLinearMap.ext fun x =>
        (hQ p x).trans (htw p x).symm
      exact h.symm ▸ hF
  have byExtension (Q : (G ⋊[φ] A) →* (π.Space →L[ℂ] π.Space))
      (hres : Q.comp inl = π.action) : ∃! σ, IsPacketExtension π R σ Q := by
    obtain ⟨χ, hχ, huniq⟩ := boundedExtensionTwist π hir hu P Q hP.1 hres
    refine ⟨ρ.twist χ, (twist_iff Q χ).mpr hχ, ?_⟩
    intro σ hσ
    obtain ⟨ψ, rfl, -⟩ := htrans ρ σ
    exact congrArg ρ.twist (huniq ψ ((twist_iff Q ψ).mp hσ))
  refine ⟨⟨ρ⟩, byLabel, byExtension, ?_⟩
  intro H _ _ μ f r hf
  have trace_unique {B : π.Space →L[ℂ] π.Space} {c d : ℂ}
      (hc : HasTwistedTraceOn π.action H μ f B c)
      (hd : HasTwistedTraceOn π.action H μ f B d) : c = d := by
    obtain ⟨S, -, rfl, hS⟩ := hc
    obtain ⟨T, -, rfl, hT⟩ := hd
    exact congrArg operatorTrace (ContinuousLinearMap.ext fun x => (hS x).2.trans (hT x).2.symm)
  have compare := BoundedExtensionTwistStatement.weightedTrace boundedExtensionTwist
    cosetTraceTwist π hir hu P (q := q) (η := η)
  obtain ⟨_, ⟨_, htr⟩, -⟩ := compare P hP.1 hP.1 ρ
  obtain ⟨c, _, hc, -⟩ := htr H μ f r hf
  refine ⟨(ρ.val r : ℂ) * c, ⟨ρ, P, c, hP, hc, rfl⟩, ?_⟩
  rintro _ ⟨σ, Q, d, hQ, hd, rfl⟩
  obtain ⟨χ, ⟨hχ, htrace⟩, -⟩ := compare Q hP.1 hQ.1 ρ
  obtain ⟨c', d', hc', hd', hweight⟩ := htrace H μ f r hf
  have hσ := (byExtension Q hQ.1).unique hQ ((twist_iff Q χ).mpr hχ)
  rw [hσ, trace_unique hd hd', trace_unique hc hc']
  exact hweight.symm

end Langlands.Endoscopy.Real
