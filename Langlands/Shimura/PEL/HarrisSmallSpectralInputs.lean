import Langlands.Shimura.PEL.HarrisSmallRealRepresentations

/-!
# Equivalence of representations under change of Harris presentation

The compact-finite intertwining condition is invariant under the real pair
isomorphism. The two pullbacks compose to the identity on the Hilbert space.
-/

namespace Langlands.Shimura.PEL.HarrisSmallUnitaryData

open NumberField KottwitzReal _root_.Algebra

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n} (S : HarrisSmallUnitaryData D)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

set_option maxHeartbeats 600000 in
theorem smallRepresentation_infinitesimallyEquivalent_iff (P Q : RealRepresentation D C) :
    (S.smallRepresentation C P).IsInfinitesimallyEquivalent (S.smallRepresentation C Q) ↔
      P.IsInfinitesimallyEquivalent Q := by
  let e := S.realPairEquiv C
  change (e.pullback P).IsInfinitesimallyEquivalent (e.pullback Q) ↔ _
  let eP := e.finitePartEquiv P
  let eQ := e.finitePartEquiv Q
  have hPcompact (k : S.datum.archimedeanCentralizer (S.charts C))
      (x : (e.pullback P).finitePart.toSubmodule) :
      eP ((e.pullback P).compactAction k x) = P.compactAction (e.compact k) (eP x) :=
    e.finitePartEquiv_compact P k x
  have hQcompact (k : S.datum.archimedeanCentralizer (S.charts C))
      (x : (e.pullback Q).finitePart.toSubmodule) :
      eQ ((e.pullback Q).compactAction k x) = Q.compactAction (e.compact k) (eQ x) :=
    e.finitePartEquiv_compact Q k x
  have hPlie (X : S.datum.complexLieAlgebra) (x : (e.pullback P).finitePart.toSubmodule) :
      eP ((e.pullback P).lie X x) = P.lie (e.complexLie X) (eP x) :=
    e.finitePartEquiv_lie P X x
  have hQlie (X : S.datum.complexLieAlgebra) (x : (e.pullback Q).finitePart.toSubmodule) :
      eQ ((e.pullback Q).lie X x) = Q.lie (e.complexLie X) (eQ x) :=
    e.finitePartEquiv_lie Q X x
  constructor
  · rintro ⟨f, hfcompact, hflie⟩
    refine ⟨eP.symm.trans (f.trans eQ), ?_, ?_⟩
    · intro k x
      obtain ⟨k, rfl⟩ := e.compact.surjective k
      obtain ⟨x, rfl⟩ := eP.surjective x
      simp only [LinearEquiv.trans_apply, ← hPcompact k x, LinearEquiv.symm_apply_apply,
        hfcompact, hQcompact]
    · intro X x
      have hX : e.complexLie (e.complexLie.symm X) = X := e.complexLie.apply_symm_apply X
      rw [← hX]
      obtain ⟨x, rfl⟩ := eP.surjective x
      simp only [LinearEquiv.trans_apply, ← hPlie (e.complexLie.symm X) x,
        LinearEquiv.symm_apply_apply,
        hflie, hQlie]
  · rintro ⟨f, hfcompact, hflie⟩
    refine ⟨eP.trans (f.trans eQ.symm), ?_, ?_⟩
    · intro k x
      apply eQ.injective
      simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
        hPcompact, hfcompact, hQcompact]
    · intro X x
      apply eQ.injective
      simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
        hPlie, hflie, hQlie]

/-- The double pullback has the same Hilbert space as the original representation. -/
def smallRepresentation_largeRepresentation_equiv
    (Q : RealRepresentation S.datum (S.charts C)) :
    (S.smallRepresentation C (S.largeRepresentation C Q)).Space ≃L[ℂ] Q.Space :=
  ContinuousLinearEquiv.refl ℂ Q.Space

theorem smallRepresentation_largeRepresentation_equiv_intertwines
    (Q : RealRepresentation S.datum (S.charts C))
    (g : S.datum.rationalInvolution.Points ℝ)
    (x : (S.smallRepresentation C (S.largeRepresentation C Q)).Space) :
    S.smallRepresentation_largeRepresentation_equiv C Q
        ((S.smallRepresentation C (S.largeRepresentation C Q)).action g x) =
      Q.action g (S.smallRepresentation_largeRepresentation_equiv C Q x) := by
  let e := S.realPairEquiv C
  change Q.action (e.points.symm (e.points g)) x = Q.action g x
  rw [e.points.symm_apply_apply]

theorem smallRepresentation_largeRepresentation_isEquivalent
    (Q : RealRepresentation S.datum (S.charts C)) :
    (S.smallRepresentation C (S.largeRepresentation C Q)).IsEquivalent Q :=
  ⟨S.smallRepresentation_largeRepresentation_equiv C Q,
    S.smallRepresentation_largeRepresentation_equiv_intertwines C Q⟩

end Langlands.Shimura.PEL.HarrisSmallUnitaryData
