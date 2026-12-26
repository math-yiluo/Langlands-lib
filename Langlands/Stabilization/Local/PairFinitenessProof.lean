import Langlands.Stabilization.Local.AlignedConjugacy
import Langlands.Stabilization.Local.EllipticFinitenessProof

/-! # Finiteness and separation on the endoscopic fibre -/

namespace Langlands.Stabilization.Local.PairFiniteness

open TwistedTerms WeilLocalization

universe u i x y

theorem finiteness : Statement.{u,i,x,y} := by
  intro c F _ _ Ω _ _ _ h S E D θ σ hσ M _ α L b R A g B P hP
  have hi : Function.Injective P := by
    rintro ⟨d, r⟩ ⟨e, s⟩ he
    obtain ⟨x, hx, hr⟩ := hP ⟨d, r⟩
    obtain ⟨y, hy, hs⟩ := hP ⟨e, s⟩
    have hxy : Equivalent x y := Quotient.exact
      (hx.trans ((congrArg Subtype.val he).trans hy.symm))
    obtain ⟨u, hu, ht⟩ := aligned_equivalence hr hs hxy
    have hde : d = e :=
      Subtype.ext (A.separated d.val d.property e.val e.property ⟨u, hu⟩)
    subst e
    have hp := ((A.charts d).orbitOf_eq_iff g (B.point ⟨d, r⟩) (B.point ⟨d, s⟩)).mpr
      ⟨⟨u, hu⟩, B.transport d r s ⟨u, hu⟩ ht⟩
    have hrs : r = s :=
      (B.represents ⟨d, r⟩).symm.trans (hp.trans (B.represents ⟨d, s⟩))
    rw [hrs]
  refine ⟨hi, ?_, ?_⟩
  · intro V a ht hell hb
    have hf := EllipticFiniteness.finiteness S E D θ ht σ hσ hell V a
    have := Set.finite_coe_iff.mpr hf
    exact Finite.of_injective
      (fun p => (⟨P p, hb p⟩ : ↥(SplittingFiniteness.bounded S E D θ σ hσ V a)))
      (fun _ _ hpr => hi (congrArg Subtype.val hpr))
  · intro v hv j hj
    constructor
    · have hl := ((localization S E v hv j hj).2 (terms D θ σ hσ)).1
      exact fun _ _ he => hi (Subtype.ext (hl he))
    · intro p r he
      by_cases hpr : p = r
      · exact Or.inl hpr
      right
      intro V
      have hs := ((SplittingFiniteness.finiteness S E D θ σ hσ V 1).2 v hv j hj).1
      exact (hs (P p) (P r) he).resolve_left (fun h => hpr (hi h))

end Langlands.Stabilization.Local.PairFiniteness
