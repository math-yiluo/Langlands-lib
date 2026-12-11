import Langlands.Representation.RealReductive.ReductiveRealizationLimitOfDiscreteSeries

/-! # Nondegenerate limits under equivalences of linear realizations -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w z

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (R : RealReductiveGroup A G) (S : RealReductiveGroup A H)
  (e : G ≃ₜ* H) (he : ∀ g, S.toUnits (e g) = R.toUnits g)
  (hD : R.dagger = S.dagger) {δ : HilbertRepresentation.{v, z} G}

include he hD in
/-- Transport a nondegenerate limit by applying the connected transport to each
summand on the identity component. -/
theorem isNondegenerateLimit_toUnitsEquiv (hδ : R.IsNondegenerateLimit δ) :
    S.IsNondegenerateLimit (δ.comapEquiv e.symm) := by
  obtain ⟨hirr, n, V, hDirect, hV⟩ := hδ
  refine ⟨(δ.isIrreducible_comap_iff e.symm.toMonoidHom e.symm.continuous e.symm.surjective).mpr
    hirr, n, V, hDirect, ?_⟩
  intro i
  obtain ⟨hClosed, hInv, 𝔱, lam, Δ, hLimit, hNondegenerate⟩ := hV i
  let e₀ := identityComponentEquivOfContinuousMulEquiv e
  let he₀ := R.identityComponent_toUnits_equiv e S he
  have hInv' (g : H) (hg : g ∈ Subgroup.connectedComponentOfOne H) (x : δ.Space)
      (hx : x ∈ V i) : (δ.comapEquiv e.symm).action g x ∈ V i :=
    hInv (e.symm g) ((e₀.symm ⟨g, hg⟩).property) x hx
  have hG : ConnectedSpace (Subgroup.connectedComponentOfOne G) :=
    Subtype.connectedSpace (isConnected_connectedComponent (x := (1 : G)))
  have hH : ConnectedSpace (Subgroup.connectedComponentOfOne H) :=
    Subtype.connectedSpace (isConnected_connectedComponent (x := (1 : H)))
  let f := R.identityComponent.cartanFormEquivOfToUnitsEquiv S.identityComponent e₀ he₀ 𝔱
  refine ⟨hClosed, hInv', R.identityComponent.subalgebraOfToUnitsEquiv S.identityComponent e₀ he₀ 𝔱,
    f lam, f '' Δ, ?_, ?_⟩
  · exact R.identityComponent.isLimitOfDiscreteSeries_toUnitsEquiv S.identityComponent e₀ he₀ hD 𝔱
      hLimit
  · exact R.identityComponent.isNondegenerateParameter_cartanFormEquivOfToUnitsEquiv
      S.identityComponent e₀ he₀ 𝔱 hD hLimit.1.1 hNondegenerate

end Langlands.RealReductive.RealReductiveGroup
