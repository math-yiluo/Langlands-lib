import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterStatement
import Langlands.Representation.RealReductive.InducedCharacterFullLevi
import Langlands.Representation.RealReductive.SmoothVectorsLie

/-! # Limit data for equal norm-one subgroups -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- The limit predicate on a fixed group depends on the embedding and Cartan involution. -/
theorem RealReductiveGroup.isNondegenerateLimit_of_dagger_toUnits_eq
    (R S : RealReductiveGroup 𝔸 G) (hD : R.dagger = S.dagger) (hU : R.toUnits = S.toUnits)
    (δ : HilbertRepresentation.{v, w} G) (hδ : R.IsNondegenerateLimit δ) :
    S.IsNondegenerateLimit δ := by
  obtain ⟨dagger, pos, toUnits, emb, equations, eqsPoly, hull, hMem, hDagger, hRange,
    hOpen, hStable⟩ := R
  obtain ⟨dagger', pos', toUnits', emb', equations', eqsPoly', hull', hMem', hDagger', hRange',
    hOpen', hStable'⟩ := S
  cases hD
  cases hU
  let R : RealReductiveGroup 𝔸 G :=
    ⟨dagger, pos, toUnits, emb, equations, eqsPoly, hull, hMem, hDagger, hRange, hOpen, hStable⟩
  let S : RealReductiveGroup 𝔸 G :=
    ⟨dagger, pos', toUnits, emb', equations', eqsPoly', hull', hMem', hDagger', hRange', hOpen',
      hStable'⟩
  have hIter (π : FrechetRepresentation.{v, w} (Subgroup.connectedComponentOfOne G))
      (Xs : List R.identityComponent.lieAlgebra) (x : π.Space) :
      iteratedLieDerivativeFrechet R.identityComponent π Xs x =
        iteratedLieDerivativeFrechet S.identityComponent π Xs x := by
    induction Xs with
    | nil => rfl
    | cons X Xs ih =>
      simp only [iteratedLieDerivativeFrechet_cons, ih]
      rfl
  have hH (π : FrechetRepresentation.{v, w} (Subgroup.connectedComponentOfOne G)) :
      harishChandraSpace R.identityComponent π = harishChandraSpace S.identityComponent π := by
    ext x
    simp only [mem_harishChandraSpace_iff]
    refine and_congr Iff.rfl ?_
    simp only [smoothVectorsFrechet, Submodule.mem_mk, hIter]
    rfl
  change R.IsNondegenerateLimit δ at hδ
  change S.IsNondegenerateLimit δ
  obtain ⟨hirr, n, V, hV, hLim⟩ := hδ
  refine ⟨hirr, n, V, hV, fun i => ?_⟩
  obtain ⟨hC, hInv, B, lam, Δ, hSeries, hND⟩ := hLim i
  refine ⟨hC, hInv, B, lam, Δ, ?_, hND⟩
  obtain ⟨hB, hlam, hΔ, hDom, mu, hMu, hMuDom, hReg, mSpace, mBorel, m, π, hπ, F,
    hFdim, hFirr, χ, hχ, hData⟩ := hSeries
  refine ⟨hB, hlam, hΔ, hDom, mu, hMu, hMuDom, hReg, mSpace, mBorel, m, π, hπ, F,
    hFdim, hFirr, χ, hχ, ?_⟩
  let τ := δ.subrepresentation (Subgroup.connectedComponentOfOne G) (V i) hC hInv
  let T := R.identityComponent
  let isModule (σ : FrechetRepresentation.{v, w} (Subgroup.connectedComponentOfOne G))
      (W : Submodule ℂ σ.Space) (ρ : Representation ℂ T.maximalCompact W)
      (d : T.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W) :=
    (∀ (k : T.maximalCompact) (x : W), (ρ k x : σ.Space) = σ.action (k : _) x) ∧
      (∀ (X : T.lieAlgebra) (x : W),
        (d ((1 : ℂ) ⊗ₜ[ℝ] X) x : σ.Space) = lieDerivativeFrechet T σ X x) ∧
      T.IsGKModule ρ d
  let dataOn (U : Submodule ℂ τ.Space) (W : Submodule ℂ π.Space) (E : Submodule ℂ F.Space) :=
    ∃ (ρδ : Representation ℂ T.maximalCompact U)
      (dδ : T.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ U)
      (ρπ : Representation ℂ T.maximalCompact W)
      (dπ : T.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W)
      (ρF : Representation ℂ T.maximalCompact E)
      (dF : T.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E),
      isModule τ.toFrechet U ρδ dδ ∧ isModule π.toFrechet W ρπ dπ ∧
        isModule F.toFrechet E ρF dF ∧
        (∃ f : E, f ≠ 0 ∧
          (∀ X : B, dF ((1 : ℂ) ⊗ₜ[ℝ] (X : T.lieAlgebra)) f = (-mu X) • f) ∧
          ∀ α ∈ Δ, ∀ Y ∈ T.rootSpace B (-α), dF Y f = 0) ∧
        IsTensoringImage ρδ dδ ρπ dπ ρF dF χ
  change dataOn (harishChandraSpace R.identityComponent τ.toFrechet)
    (harishChandraSpace R.identityComponent π.toFrechet)
    (harishChandraSpace R.identityComponent F.toFrechet) at hData
  change dataOn (harishChandraSpace S.identityComponent τ.toFrechet)
    (harishChandraSpace S.identityComponent π.toFrechet)
    (harishChandraSpace S.identityComponent F.toFrechet)
  simpa only [hH] using hData

private theorem isNondegenerateLimit_restrict_congr {H K : Subgroup G} (h : H = K)
    (R : RealReductiveGroup 𝔸 H) (S : RealReductiveGroup 𝔸 K)
    (hD : R.dagger = S.dagger)
    (hU : ∀ g : H, S.toUnits ⟨g, h ▸ g.property⟩ = R.toUnits g)
    (π : HilbertRepresentation.{v, w} G) (hπ : R.IsNondegenerateLimit (π.restrict H)) :
    S.IsNondegenerateLimit (π.restrict K) := by
  subst K
  exact R.isNondegenerateLimit_of_dagger_toUnits_eq S hD
    (MonoidHom.ext fun g => (hU g).symm) _ hπ

/-- In the full parabolic, the zero Levi equals the ambient zero group and carries
the restricted nondegenerate limit. -/
theorem ParabolicPair.isNondegenerateLimit_restrict_of_leviSubgroup_eq_top
    {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
    (hP : P.leviSubgroup = ⊤) (hI : R.IsInnerType) {χ : R.splitComponent →* ℂˣ}
    {π : HilbertRepresentation.{v, w} G} (hπ : R.IsNondegenerateLimitModuloSplit hI χ π) :
    P.zeroLevi.IsNondegenerateLimit (π.restrict P.zeroLeviSubgroup) :=
  isNondegenerateLimit_restrict_congr (P.zeroLeviSubgroup_eq_zeroGroup_of_leviSubgroup_eq_top hP).symm
    (R.zeroReductive hI) P.zeroLevi rfl (fun _ => rfl) π hπ.2.2

end Langlands.RealReductive
