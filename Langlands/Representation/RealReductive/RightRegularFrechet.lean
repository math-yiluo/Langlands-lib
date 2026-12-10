import Langlands.Representation.RealReductive.Representation
import Mathlib.Topology.ContinuousMap.LocallyConvex
import Mathlib.Topology.Metrizable.ContinuousMap

/-!
# The right regular representation on continuous functions

For a locally compact, σ-compact topological group `G`, the space `C(G, ℂ)` with the
compact-open topology is a complete, metrizable, locally convex space, and right translation
`(R(g) f)(x) = f(x g)` is a jointly continuous action of `G` on it. The module packages this as
the Fréchet representation `rightRegularFrechet G`, and proves along the way that the topology
of compact convergence makes `C(α, β)` a uniform additive group (`isUniformAddGroup_continuousMap`).
See the paired Markdown.
-/

noncomputable section

open scoped UniformConvergence

namespace Langlands.RealReductive

/-- The map `C(α, β) → α →ᵤ[{K | IsCompact K}] β` as an additive homomorphism. -/
def toUniformOnFunIsCompactAddHom (α β : Type*) [TopologicalSpace α] [UniformSpace β]
    [AddCommGroup β] [IsUniformAddGroup β] : C(α, β) →+ (α →ᵤ[{K | IsCompact K}] β) where
  toFun := ContinuousMap.toUniformOnFunIsCompact
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The topology of compact convergence on `C(α, β)` makes it a uniform additive group when
`β` is one: the uniform structure is induced from uniform convergence on compact sets. -/
instance isUniformAddGroup_continuousMap {α β : Type*} [TopologicalSpace α] [UniformSpace β]
    [AddCommGroup β] [IsUniformAddGroup β] : IsUniformAddGroup C(α, β) :=
  IsUniformInducing.isUniformAddGroup (toUniformOnFunIsCompactAddHom α β)
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isUniformInducing

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SigmaCompactSpace G]

/-- Right translation `f ↦ f(· g)` on `C(G, ℂ)`, as a continuous linear map for the
compact-open topology. -/
def rightRegularCLM (g : G) : C(G, ℂ) →L[ℂ] C(G, ℂ) where
  toFun f := f.comp ⟨(· * g), continuous_id.mul continuous_const⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ContinuousMap.continuous_precomp _

omit [LocallyCompactSpace G] [SigmaCompactSpace G] in
@[simp]
theorem rightRegularCLM_apply (g : G) (f : C(G, ℂ)) (x : G) :
    rightRegularCLM G g f x = f (x * g) :=
  rfl

/-- The right regular action of `G` on `C(G, ℂ)`. -/
def rightRegularHom : G →* (C(G, ℂ) →L[ℂ] C(G, ℂ)) where
  toFun := rightRegularCLM G
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp [mul_assoc]

omit [SigmaCompactSpace G] in
theorem continuous_rightRegular :
    Continuous fun p : G × C(G, ℂ) => rightRegularHom G p.1 p.2 := by
  let M : G → C(G, G) := fun g => ⟨(· * g), continuous_id.mul continuous_const⟩
  have hM : Continuous M :=
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_snd.mul continuous_fst)
  exact ContinuousMap.continuous_comp'.comp ((hM.comp continuous_fst).prodMk continuous_snd)

omit [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SigmaCompactSpace G] in
theorem restrictScalars_continuousMap_eq :
    (Module.restrictScalars ℝ ℂ C(G, ℂ) : Module ℝ C(G, ℂ)) = ContinuousMap.module := by
  refine Module.ext' _ _ fun r f => ?_
  ext x
  change (r : ℂ) * f x = r • f x
  rw [Complex.real_smul]

/-- The right regular representation of `G` on `C(G, ℂ)` with the compact-open topology, as
a Fréchet representation. -/
def rightRegularFrechet : FrechetRepresentation.{0, 0} G where
  Space := C(G, ℂ)
  locallyConvexSpace := by
    rw [restrictScalars_continuousMap_eq]
    infer_instance
  action := rightRegularHom G
  continuous_action := continuous_rightRegular G

end Langlands.RealReductive
