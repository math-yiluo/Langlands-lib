import Langlands.Representation.RealReductive.CompactCentreTraceTransfer
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesEquivalence

/-! # Hilbert representations of a connected group's identity component -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

namespace HilbertRepresentation

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ConnectedSpace G]

local notation "G₀" => Subgroup.connectedComponentOfOne G

private def intoIdentityComponent (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G] : G →* Subgroup.connectedComponentOfOne G where
  toFun g := ⟨g, by
    change g ∈ connectedComponent (1 : G)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- Regard a Hilbert representation of the identity component of a connected
group as a representation of the whole group. -/
def extendFromIdentityComponent (τ : HilbertRepresentation.{v, w} G₀) :
    HilbertRepresentation.{v, w} G where
  Space := τ.Space
  action := τ.action.comp (intoIdentityComponent G)
  continuous_action := by
    have h : Continuous (intoIdentityComponent G) := continuous_id.subtype_mk _
    exact τ.continuous_action.comp (h.prodMap continuous_id)

@[simp]
theorem restrict_extendFromIdentityComponent (τ : HilbertRepresentation.{v, w} G₀) :
    τ.extendFromIdentityComponent.restrict G₀ = τ := by
  have hAct : (τ.extendFromIdentityComponent.restrict G₀).action = τ.action := by
    ext g x
    rfl
  cases τ
  unfold extendFromIdentityComponent restrict
  congr 1

theorem isIrreducible_extendFromIdentityComponent (τ : HilbertRepresentation.{v, w} G₀)
    (hτ : τ.IsIrreducible) : τ.extendFromIdentityComponent.IsIrreducible := by
  refine ⟨hτ.1, fun V hClosed hInv => hτ.2 V hClosed (fun g x hx => ?_)⟩
  exact hInv (g : G) x hx

theorem isUnitary_extendFromIdentityComponent (τ : HilbertRepresentation.{v, w} G₀)
    (hτ : τ.IsUnitary) : τ.extendFromIdentityComponent.IsUnitary :=
  fun g x y => hτ (intoIdentityComponent G g) x y

end HilbertRepresentation

namespace RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ConnectedSpace G]
  (R : RealReductiveGroup A G)

local notation "G₀" => Subgroup.connectedComponentOfOne G

/-- On a connected group, an irreducible limit with nondegenerate data is a
nondegenerate limit. The internal sum has only the whole Hilbert space. -/
theorem isNondegenerateLimit_extendFromIdentityComponent
    {t : LieSubalgebra ℝ R.identityComponent.lieAlgebra} {lam : t →ₗ[ℝ] ℂ}
    {Δ : Set (t →ₗ[ℝ] ℂ)} {τ : HilbertRepresentation.{v, w} G₀}
    (hIrreducible : τ.IsIrreducible) (hLimit : R.identityComponent.IsLimitOfDiscreteSeries t lam Δ τ)
    (hNondegenerate : R.identityComponent.IsNondegenerateParameter t lam Δ) :
    R.IsNondegenerateLimit τ.extendFromIdentityComponent := by
  let σ := τ.extendFromIdentityComponent
  let V : Fin 1 → Submodule ℂ σ.Space := fun _ => ⊤
  have hInternal : DirectSum.IsInternal V :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_subsingleton V)
      (by simp [V])
  refine ⟨τ.isIrreducible_extendFromIdentityComponent hIrreducible, 1, V, hInternal, ?_⟩
  intro i
  change R.IsNondegenerateLimitSubspace σ ⊤
  have hClosed : IsClosed ((⊤ : Submodule ℂ σ.Space) : Set σ.Space) := by
    rw [Submodule.top_coe]
    exact isClosed_univ
  have hInv (g : G) (_ : g ∈ G₀) (x : σ.Space) (_ : x ∈ (⊤ : Submodule ℂ σ.Space)) :
      σ.action g x ∈ (⊤ : Submodule ℂ σ.Space) := Submodule.mem_top
  let e : (⊤ : Submodule ℂ σ.Space) ≃ₗᵢ[ℂ] τ.Space :=
    { Submodule.topEquiv with norm_map' := fun _ => rfl }
  have hEquiv : τ.IsEquivalent (σ.subrepresentation G₀ ⊤ hClosed hInv) := by
    refine ⟨e.symm.toContinuousLinearEquiv, fun g x => ?_⟩
    apply Subtype.ext
    rfl
  exact ⟨hClosed, hInv, t, lam, Δ,
    R.identityComponent.isLimitOfDiscreteSeries_of_equivalent hLimit hEquiv, hNondegenerate⟩

end RealReductiveGroup

end Langlands.RealReductive
