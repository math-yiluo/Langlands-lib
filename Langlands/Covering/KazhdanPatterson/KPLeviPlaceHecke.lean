import Langlands.Covering.KazhdanPatterson.KPLeviPowerHecke

/-! # Reduction of the power group Hecke bounds to finite places -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 50000

namespace Langlands.KazhdanPatterson
open Global KTheory Langlands.Analysis Langlands.UnitaryOccurrence Filter _root_.Topology
open NormalizedTwoCocycle.Extension (projection range_inl_eq_ker_projection)
open scoped Classical _root_.InnerProductSpace
attribute [local instance] trivialCoefficientAction

variable {M G E : Type} [Group M] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

/-- Finite-dimensional compression in arbitrarily small neighborhoods. -/
def HasSmallCompressions [TopologicalSpace G] (π : G →* (E →L[ℂ] E)) : Prop :=
  ∀ U ∈ 𝓝 (1 : G), ∃ L : Subgroup G, (L : Set G) ⊆ U ∧ FiniteDimensional ℂ (heckeAlgebra π L)

/-- Scalar compression at a prescribed subgroup, allowing zero fixed space. -/
def HasScalarCompression (π : G →* (E →L[ℂ] E)) (L : Subgroup G) : Prop :=
  FiniteDimensional ℂ (heckeAlgebra π L) ∧ ∀ a ∈ heckeAlgebra π L, ∃ c : ℂ, a = c • 1

/-- At the trivial subgroup the compressed operators multiply as in the group.
For a finite group their span therefore suffices. -/
theorem HasSmallCompressions.of_finite [TopologicalSpace G] [Finite G] (π : G →* (E →L[ℂ] E))
    (hu : ∀ g x y, ⟪π g x,π g y⟫_ℂ = ⟪x,y⟫_ℂ) : HasSmallCompressions π := by
  intro U hU
  refine ⟨⊥,fun x hx => (Subgroup.mem_bot.mp hx).symm ▸ mem_of_mem_nhds hU,?_⟩
  have hall (x : E) : x ∈ fixedSpace π ⊥ := mem_fixedSpace.mpr fun g hg => by
    rw [Subgroup.mem_bot.mp hg,map_one]; rfl
  let T : G →* (fixedSpace π ⊥ →L[ℂ] fixedSpace π ⊥) := {
    toFun := heckeOp π ⊥
    map_one' := by
      ext x : 1
      rw [heckeOp_apply,map_one]
      exact proj_coe x
    map_mul' := by
      intro a b
      ext x : 1
      change heckeOp π ⊥ (a*b) x = heckeOp π ⊥ a (heckeOp π ⊥ b x)
      simp only [heckeOp_apply,coe_proj_of_mem (hall _),map_mul]
      rfl }
  let D := Algebra.adjoin ℂ (MonoidHom.mrange T : Set (fixedSpace π ⊥ →L[ℂ] fixedSpace π ⊥))
  have hf : FiniteDimensional ℂ D.toSubmodule := by
    unfold D
    rw [Algebra.adjoin_eq_span,Submonoid.closure_eq]
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_range T)
  have hle := heckeAlgebra_le (K := ⊥) hu D fun g => Algebra.subset_adjoin (s := (MonoidHom.mrange T : Set (fixedSpace π ⊥ →L[ℂ] fixedSpace π ⊥)))
    (show heckeOp π ⊥ g ∈ MonoidHom.mrange T from ⟨g,rfl⟩)
  change FiniteDimensional ℂ (heckeAlgebra π ⊥).toSubalgebra.toSubmodule
  exact Submodule.finiteDimensional_of_le
    (show (heckeAlgebra π ⊥).toSubalgebra.toSubmodule ≤ D.toSubmodule from hle)

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c)

/-- The usual local embedding restricted to a finite determinant-power group. -/
def powerPlaceEmbedding (v : Global.FinitePlace K) : C.localFinitePower (.inl v) →* C.idelePower :=
  ((C.datum.localEmbedding (.inl v)).comp (C.localFinitePower (.inl v)).subtype).codRestrict _
    fun x => C.adelicPower_le_idelePower (C.localEmbedding_mem_adelicPower (.inl v) x.val x.property)

theorem finitePowerMap_single (v : Global.FinitePlace K) (x : C.localFinitePower (.inl v)) :
    (C.finitePowerMap (RestrictedProduct.mulSingle C.localFinitePowerLevel (.inl v) x)).val =
      C.powerPlaceEmbedding v x := by
  apply Subtype.ext
  exact congrArg C.datum.coverMap
    (restrictedSubgroupMap_single C.datum.liftedLevel C.localFinitePower (.inl v) x)

theorem localFinitePower_infinite (v : NumberField.InfinitePlace K) :
    Finite (C.localFinitePower (.inr v)) := by
  change Finite (projection (C.datum.localCocycle (.inr v))).ker
  rw [← range_inl_eq_ker_projection]
  exact (Set.finite_range _).to_subtype

/-- Only the finite places need local bounds. -/
theorem powerHecke_of_places {ρ : Representation ℂ M E} (hn : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (j : C.idelePower →* M)
    (hsmall : letI := C.topology
              ∀ v, HasSmallCompressions ((boundedAction ρ hn).comp (j.comp (C.powerPlaceEmbedding v))))
    (hscalar : ∀ᶠ v in cofinite, HasScalarCompression
      ((boundedAction ρ hn).comp (j.comp (C.powerPlaceEmbedding v))) (C.localFinitePowerLevel (.inl v))) :
    C.HasPowerHeckeBounds ρ hn j := by
  let := C.topology
  let f := (j.comp C.finiteIdelePower.subtype).comp C.finitePowerMap
  let π := boundedAction (ρ.comp f) (fun _ x => hn _ x)
  let p := fun i => π.comp (RestrictedProduct.mulSingleMonoidHom C.localFinitePowerLevel i)
  have hp (v : Global.FinitePlace K) :
      p (.inl v) = (boundedAction ρ hn).comp (j.comp (C.powerPlaceEmbedding v)) := by
    ext x y
    change ρ (j (C.finitePowerMap (RestrictedProduct.mulSingle C.localFinitePowerLevel (.inl v) x)).val) y = _
    rw [C.finitePowerMap_single]
    rfl
  constructor
  · intro i
    change HasSmallCompressions (p i)
    cases i with
    | inl v => rw [hp]; exact hsmall v
    | inr v =>
      have := C.localFinitePower_infinite v
      exact .of_finite _ fun g => inner_map_map_of_norm hn (f
        (RestrictedProduct.mulSingle C.localFinitePowerLevel (.inr v) g))
  · apply eventually_cofinite.mpr
    refine (((eventually_cofinite.mp hscalar).image Sum.inl).union (Set.finite_range Sum.inr)).subset ?_
    rintro (v|v) hv
    · refine Or.inl ⟨v,?_,rfl⟩
      change ¬HasScalarCompression (p (.inl v)) (C.localFinitePowerLevel (.inl v)) at hv
      rwa [hp] at hv
    · exact Or.inr ⟨v,rfl⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
