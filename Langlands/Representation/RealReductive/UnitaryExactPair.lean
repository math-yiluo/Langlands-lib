import Langlands.Representation.RealReductive.TranslationExactPair
import Langlands.Representation.RealReductive.HilbertOrthogonalQuotientProof
import Langlands.Representation.RealReductive.ConnectedNondegenerateLimitTemperedRealizationReductionProof
import Langlands.Representation.RealReductive.AdmissibleUnitaryConstituent

/-! # Orthogonal splitting of a short exact sequence in unitary Hilbert models -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w i j k
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {π : HilbertRepresentation.{v,i} G} {σ τ : HilbertRepresentation.{v,w} G}

/-- Realizations of two representations on the complementary subspaces
`S` and `Sᗮ`, with the given actions inherited from `π`. -/
def HilbertRepresentation.IsComplementaryPair (π : HilbertRepresentation.{v,i} G)
    (σ : HilbertRepresentation.{v,w} G) (τ : HilbertRepresentation.{v,j} G)
    (S : Submodule ℂ π.Space) : Prop :=
  ∃ (e : σ.Space ≃ₗᵢ[ℂ] S) (f : τ.Space ≃ₗᵢ[ℂ] Sᗮ),
    (∀ g x, (e (σ.action g x) : π.Space) = π.action g (e x)) ∧
    (∀ g y, (f (τ.action g y) : π.Space) = π.action g (f y))

omit [IsTopologicalGroup G] in
/-- The two onto isometries give a Hilbert sum if the two pieces are irreducible. -/
theorem HilbertRepresentation.IsComplementaryPair.isAdjacentLimitSum {S : Submodule ℂ π.Space}
    [CompleteSpace S] (h : π.IsComplementaryPair σ τ S) (hiσ : σ.IsIrreducible)
    (hiτ : τ.IsIrreducible) : RealReductiveGroup.IsAdjacentLimitSum π σ τ := by
  obtain ⟨e, f, he, hf⟩ := h
  let V : Bool → HilbertRepresentation.{v,w} G := fun a => if a then σ else τ
  let j : (a : Bool) → (V a).Space →ₗᵢ[ℂ] π.Space
    | true => S.subtypeₗᵢ.comp e.toLinearIsometry
    | false => Sᗮ.subtypeₗᵢ.comp f.toLinearIsometry
  refine ⟨j, ?_, ?_, ?_⟩
  · rintro (_|_)
    · exact ⟨hiτ, hf⟩
    · exact ⟨hiσ, he⟩
  · rintro (_|_) (_|_) hne x y
    · exact (hne rfl).elim
    · exact inner_eq_zero_symm.mp ((f x).property _ (e y).property)
    · exact (f y).property _ (e x).property
    · exact (hne rfl).elim
  · intro z
    let x : (a : Bool) → (V a).Space
      | true => e.symm (S.orthogonalProjectionOnto z)
      | false => f.symm (Sᗮ.orthogonalProjectionOnto z)
    refine ⟨x, ?_⟩
    change (∑ a, j a (x a)) = z
    rw [Fintype.sum_bool]
    change (e (e.symm (S.orthogonalProjectionOnto z)) : π.Space) +
      (f (f.symm (Sᗮ.orthogonalProjectionOnto z)) : π.Space) = z
    rw [e.apply_symm_apply, f.apply_symm_apply]
    exact S.starProjection_add_starProjection_orthogonal z

private theorem equivalent_of_same_image {X : GKModule.{u,v,i} R} {Y : GKModule.{u,v,j} R}
    {Z : GKModule.{u,v,k} R} {f : X.Space →ₗ[ℂ] Z.Space} {g : Y.Space →ₗ[ℂ] Z.Space}
    (hf : X.IsIntertwiner Z f) (hg : Y.IsIntertwiner Z g)
    (hi : Function.Injective f) (hj : Function.Injective g)
    (hr : LinearMap.range f = LinearMap.range g) : X.IsEquivalent Y := by
  let e := (LinearEquiv.ofInjective f hi).trans
    ((LinearEquiv.ofEq _ _ hr).trans (LinearEquiv.ofInjective g hj).symm)
  have he (x : X.Space) : g (e x) = f x :=
    congrArg Subtype.val ((LinearEquiv.ofInjective g hj).apply_symm_apply
      ((LinearEquiv.ofEq _ _ hr) ((LinearEquiv.ofInjective f hi) x)))
  refine ⟨e, fun k x => hj ?_, fun W x => hj ?_⟩
  · change g (e (X.compactAction k x)) = g (Y.compactAction k (e x))
    rw [he, hg.1, he, hf.1]
  · change g (e (X.lieAction W x)) = g (Y.lieAction W (e x))
    rw [he, hg.2, he, hf.2]

omit [IsTopologicalGroup G] in
private theorem orthogonalQuotient_coe_of_unitary (hu : π.IsUnitary)
    {S : Submodule ℂ π.Space} [CompleteSpace S] (hS : ∀ g x, x ∈ S → π.action g x ∈ S)
    (g : G) (x : Sᗮ) : Sᗮ.subtype ((π.orthogonalQuotient S hS).action g x) = π.action g x := by
  have hn (a : G) (y : π.Space) : ‖linearRepresentation π.action a y‖ = ‖y‖ := by
    change ‖π.action a y‖ = ‖y‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hu, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  exact subtype_orthogonalCompression_apply Sᗮ (π.action g)
    (fun y => orthogonal_invariant hn hS g y y.property) x

set_option maxHeartbeats 800000 in
/-- In a unitary model the closure of the injected module realizes the first
term, and its orthogonal complement realizes the last term. -/
theorem GKModule.HasShortExactSequence.exists_complementaryPair
    {ρ : HilbertRepresentation.{v,j} G}
    (h : HasShortExactSequence (hilbertGKModule R σ) (hilbertGKModule R π) (hilbertGKModule R ρ))
    (haπ : IsAdmissibleLC π.action R.maximalCompact) (huπ : π.IsUnitary)
    (haσ : IsAdmissibleLC σ.action R.maximalCompact) (huσ : σ.IsUnitary) (hiσ : σ.IsIrreducible)
    (haρ : IsAdmissibleLC ρ.action R.maximalCompact) (huρ : ρ.IsUnitary) (hiρ : ρ.IsIrreducible) :
    ∃ S : Submodule ℂ π.Space, IsClosed (S : Set π.Space) ∧ π.IsComplementaryPair σ ρ S := by
  obtain ⟨f, g, hf, hg, hi, hs, he⟩ := h
  let U := LinearMap.range f
  have hU : IsGKSubmodule (hilbertGKModule R π).compactAction (hilbertGKModule R π).lieAction U := by
    constructor
    · rintro k _ ⟨x, rfl⟩
      exact ⟨(hilbertGKModule R σ).compactAction k x, hf.1 k x⟩
    · rintro W _ ⟨x, rfl⟩
      exact ⟨(hilbertGKModule R σ).lieAction W x, hf.2 W x⟩
  let T : Submodule ℂ π.Space := U.map (harishChandraSpace R π.toFrechet).subtype
  let S := T.topologicalClosure
  let : CompleteSpace S := T.isClosed_topologicalClosure.completeSpace_coe
  let hHC := isHarishChandraModuleOf_harishChandra R π.toFrechet
  have hS : ∀ g x, x ∈ S → π.action g x ∈ S :=
    topologicalClosure_map_invariant haπ hHC U hU.1 hU.2
  let P := π.invariantSubspace S hS
  let Q := π.orthogonalQuotient S hS
  have hP : (hilbertGKModule R σ).IsEquivalent (hilbertGKModule R P) := by
    obtain ⟨j, _, hj, hr, hk, hX⟩ := harishChandraInvariantSubspace R π S hS haπ
    exact equivalent_of_same_image (Z := hilbertGKModule R π) hf (g := j) ⟨hk, hX⟩ hi hj
      (hr.trans (topologicalClosure_map_comap_eq haπ hHC U hU.1)).symm
  have hQ : (hilbertGKModule R ρ).IsEquivalent (hilbertGKModule R Q) := by
    obtain ⟨_, q, _, hq, hker, hk, hX⟩ :=
      harishChandra_orthogonalQuotient_ker_closure R π haπ U hU.1 hU.2
    exact (isEquivalent_quotientOf U hU g hg hs he.symm).symm.trans
      (isEquivalent_quotientOf (M := hilbertGKModule R π) (N := hilbertGKModule R Q)
        U hU q ⟨hk, hX⟩ hq hker)
  have huP : P.IsUnitary := fun a x y => huπ a (S.subtype x) (S.subtype y)
  have hc (a : G) (x : Q.Space) : Sᗮ.subtype (Q.action a x) = π.action a (Sᗮ.subtype x) :=
    orthogonalQuotient_coe_of_unitary huπ hS a x
  have huQ : Q.IsUnitary := by
    intro a x y
    change ⟪Sᗮ.subtype (Q.action a x), Sᗮ.subtype (Q.action a y)⟫_ℂ =
      ⟪Sᗮ.subtype x, Sᗮ.subtype y⟫_ℂ
    rw [hc, hc, huπ]
  obtain ⟨e, hek, heX⟩ := hP
  obtain ⟨r, hrk, hrX⟩ := hQ
  obtain ⟨i, hi⟩ := exists_linearIsometryEquiv_of_harishChandraEquiv R huσ huP haσ hiσ e hek heX
  obtain ⟨j, hj⟩ := exists_linearIsometryEquiv_of_harishChandraEquiv R huρ huQ haρ hiρ r hrk hrX
  exact ⟨S, T.isClosed_topologicalClosure, i, j, fun a x => congrArg S.subtype (hi a x),
    fun a y => (congrArg Sᗮ.subtype (hj a y)).trans (hc a (j y))⟩

/-- Exactness of the Harish-Chandra modules suffices for the specified
orthogonal sum of irreducible unitary representations. -/
theorem RealReductiveGroup.isAdjacentLimitSum_of_shortExactSequence
    (h : GKModule.HasShortExactSequence (hilbertGKModule R σ) (hilbertGKModule R π)
      (hilbertGKModule R τ))
    (haπ : IsAdmissibleLC π.action R.maximalCompact) (huπ : π.IsUnitary)
    (haσ : IsAdmissibleLC σ.action R.maximalCompact) (huσ : σ.IsUnitary) (hiσ : σ.IsIrreducible)
    (haτ : IsAdmissibleLC τ.action R.maximalCompact) (huτ : τ.IsUnitary) (hiτ : τ.IsIrreducible) :
    RealReductiveGroup.IsAdjacentLimitSum π σ τ := by
  obtain ⟨S, hc, hp⟩ := h.exists_complementaryPair haπ huπ haσ huσ hiσ haτ huτ hiτ
  let : CompleteSpace S := hc.completeSpace_coe
  exact hp.isAdjacentLimitSum hiσ hiτ

end Langlands.RealReductive
