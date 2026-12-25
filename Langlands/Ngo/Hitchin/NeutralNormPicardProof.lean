import Langlands.Ngo.Hitchin.NeutralNormPicard

/-! # From finite unramified fixed torus to the normalized Picard inputs -/

noncomputable section
universe u d e w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Langlands.Ngo.Hitchin
open ComponentDeck

theorem FiniteEtaleSections.embed {k : Type u} [Field k] {Y : Over (Spec (.of k))}
    {J : CommGroupScheme Y.left} (h : FiniteEtaleSections Y J) : SectionsEmbedInFiniteEtale Y J := by
  obtain ⟨F,e,hf,he,hn⟩ := h
  exact ⟨F, fun T => (e T).toMonoidHom, hf, he, fun T => (e T).injective, hn⟩

/-- Specialization to any induced action with the given neutral presentations. -/
theorem normalizedPicardOfNeutralNorm (prem : UnframedPicardPremise.{u})
    (proper : NeutralNormPropernessPremise.{u,d,e,w}) :
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (Y : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 Y.hom] [IsProper Y.hom] [GeometricallyConnected Y.hom]
    {Z : Scheme.{u}} (p : Z ⟶ Y.left), CurveProperties p Y.hom →
    ∀ {J K V : CommGroupScheme Y.left} (E : UnitRestriction p J) {I : Type d} [Fintype I]
      (U : PowerCoordinates J K I) {N : Type e} [AddCommGroup N] (b : Module.Basis I ℤ N)
      {G : Type w} [Group G] [Fintype G] (σ : G →* Aut (Over.mk p))
      (ρ : Representation ℤ G N) (Q : PowerCoordinates K V G),
      Nonempty (Q.NeutralNorm (E.inducedAction σ U b ρ)) →
      IsAffineHom (Q.fixedGroup (E.inducedAction σ U b ρ)).X.hom →
      Smooth (Q.fixedGroup (E.inducedAction σ U b ρ)).X.hom →
      FiniteEtaleSections Y (Q.fixedGroup (E.inducedAction σ U b ρ)) →
      ∃ R : UnframedPicardRepresentation Y (Q.fixedGroup (E.inducedAction σ U b ρ)),
        ProperNeutralPicard R := by
  intro k _ _ Y _ _ _ Z p hc J K V E I _ U N _ b G _ _ σ ρ Q hnorm ha hs hsec
  obtain ⟨R⟩ := prem Y _ hsec.embed
  exact ⟨R, proper Y p hc E U b σ ρ Q hnorm ha hs hsec R⟩

theorem neutralNormPicard : NeutralNormPicardStatement.{u,d,e,w} := by
  intro prem proper B X T C P H D _ Λ M N _ _ R δ π F α hπ k _ _ s a t r L A I _ _
    J K V _ _ _ _ E U b Q _ _ _ _ _ hc hnorm ha hs
  let Y := Over.mk (Hitchin.projection X (Over.mk s))
  have : SmoothOfRelativeDimension 1 Y.hom :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst s X.hom))
  have : IsProper Y.hom := inferInstanceAs (IsProper (pullback.fst s X.hom))
  have : GeometricallyConnected Y.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.fst s X.hom))
  have hsec : FiniteEtaleSections Y (Q.fixedGroup (A.fixedAction δ E U b)) :=
    A.fixedGroup_finiteEtaleSections δ E U b Q hc
  exact ⟨hsec, normalizedPicardOfNeutralNorm prem proper Y A.projection.left hc E U b A.deck
    ((cameralRepresentation δ).comp L.2.subtype) Q hnorm ha hs hsec⟩

end Langlands.Ngo.Hitchin
