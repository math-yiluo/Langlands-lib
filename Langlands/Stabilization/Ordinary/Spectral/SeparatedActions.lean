import Langlands.Stabilization.Ordinary.Spectral.FibreSlices
import Langlands.Stabilization.Ordinary.Spectral.CompactInsertion
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Finite-dimensional fibres for compact-finite matrix coefficients. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

open MeasureTheory Langlands.Archimedean Langlands.FiniteVectors
open scoped Classical InnerProductSpace

namespace Langlands.Stabilization.Ordinary.Spectral

variable {V : Type*} [Fintype V] [DecidableEq V] {Y : V → Type*}
    [∀ v, TopologicalSpace (Y v)] {X : Type*}
    {G : Type*} [Group G] [TopologicalSpace G]
    {K : Subgroup G} {p : X → (∀ v, Y v) → G}

/-- Split the evaluation at a given place. A compact element inserted between the
factors acts on the outside by its complementary and single-place components. -/
structure SeparatedActions (K : Subgroup G) (p : X → (∀ v, Y v) → G) where
  single : V → K → K
  other : V → K → K
  left : ∀ v, X → C(Y v, G)
  right : V → X → (∀ v, Y v) → G
  multiply : ∀ v x y z, left v x z * right v x y = p x (Function.update y v z)
  insert : ∀ v x y z (k : K), left v x z * k.val * right v x y =
    (other v k).val * p x (Function.update y v z) * (single v k).val

namespace SeparatedActions

universe w

variable (A : SeparatedActions K p) {H : Type w} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : G →* (H →L[ℂ] H)) (u : H)
    (hu : IsFiniteVector (linearRepresentation (ρ.comp K.subtype)) u)
    (hρ : ∀ g b c, ⟪ρ g b, ρ g c⟫_ℂ = ⟪b,c⟫_ℂ)

private abbrev space (K : Subgroup G) := orbitSpan (linearRepresentation (ρ.comp K.subtype)) u

private def translate (k : K) : space ρ u K :=
  ⟨ρ k.val u,action_mem_orbitSpan _ k u⟩

/-- The compact-variable functions are controlled by endomorphisms of the orbit span. -/
def matrix (v : V) : Module.End ℂ (space ρ u K) →ₗ[ℂ] (K → ℂ) where
  toFun T k := ⟪translate ρ u (A.other v k)⁻¹,T (translate ρ u (A.single v k))⟫_ℂ
  map_add' _ _ := funext fun _ => inner_add_right _ _ _
  map_smul' _ _ := funext fun _ => inner_smul_right _ _ _

include hu hρ in
omit [CompleteSpace H] [Fintype V] in
private theorem mem_matrix (v : V) (x : X) (y : ∀ v, Y v) (z : Y v) :
    (fun k : K => ⟪u,ρ (A.left v x z) (ρ k.val (ρ (A.right v x y) u))⟫_ℂ) ∈
      (A.matrix ρ u v).range := by
  let U := space ρ u K
  let : FiniteDimensional ℂ U := hu
  let g := p x (Function.update y v z)
  let T := U.orthogonalProjectionOnto.comp ((ρ g).comp U.subtypeL)
  refine ⟨T.toLinearMap,funext fun k => ?_⟩
  change ⟪translate ρ u (A.other v k)⁻¹,
    U.orthogonalProjectionOnto (ρ g (translate ρ u (A.single v k)).val)⟫_ℂ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  let r := (A.other v k).val
  change ⟪ρ r⁻¹ u,ρ g (ρ (A.single v k).val u)⟫_ℂ =
    ⟪u,ρ (A.left v x z) (ρ k.val (ρ (A.right v x y) u))⟫_ℂ
  rw [← hρ r, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have h : ρ (A.left v x z * k.val * A.right v x y) = ρ (r * g * (A.single v k).val) :=
    congrArg ρ (A.insert v x y z k)
  simp only [map_mul] at h
  exact congrArg (fun T : H →L[ℂ] H => ⟪u,T u⟫_ℂ) h.symm

variable (hc : ∀ b, Continuous fun g => ρ g b)

/-- Evaluate a parameter through the action in just one coordinate. -/
def evaluate (E : Submodule ℂ H) (v : V) (x : X) : E →ₗ[ℂ] C(Y v, ℂ) where
  toFun b := ⟨fun z => ⟪u,ρ (A.left v x z) b.val⟫_ℂ,
    continuous_const.inner ((hc b.val).comp (A.left v x).continuous)⟩
  map_add' b c := ContinuousMap.ext fun z => by
    change ⟪u,ρ (A.left v x z) (b.val + c.val)⟫_ℂ = _
    rw [map_add, inner_add_right]; rfl
  map_smul' a b := ContinuousMap.ext fun z => by
    change ⟪u,ρ (A.left v x z) (a • b.val)⟫_ℂ = _
    rw [map_smul, inner_smul_right]; rfl

variable [IsTopologicalGroup G] [T2Space G] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ha : IsAdmissibleGKModule (linearRepresentation (ρ.comp K.subtype)))

include A hu hρ hc ha in
omit [Fintype V] in
/-- Compact insertion produces one parameter space per coordinate, simultaneously
for all base points and all values of the other coordinates. -/
theorem slices : Nonempty (FibreSlices.{w} (fun x y => ⟪u,ρ (p x y) u⟫_ℂ)) := by
  let : FiniteDimensional ℂ (space ρ u K) := hu
  have hi (v : V) := CompactInsertion.insert (Measure.haar : Measure K) (ρ.comp K.subtype)
    (fun b => (hc b).comp continuous_subtype_val) ha (A.matrix ρ u v).range
    (Module.Finite.iff_fg.mp inferInstance)
  choose E hE h using hi
  refine ⟨{ E := fun v => E v
            evaluate := fun x v => A.evaluate ρ u hc (E v) v x
            slice := ?_ }⟩
  intro x v y
  obtain ⟨b,hb⟩ := h v (ρ (A.right v x y) u)
  refine ⟨b,funext fun z => ?_⟩
  rw [← A.multiply v x y z, map_mul]
  exact hb ((innerSL ℂ u).comp (ρ (A.left v x z))) (A.mem_matrix ρ u hu hρ v x y z)

include A hρ hc ha in
/-- Uniform product expansion of a finite sum of diagonal coefficients. -/
theorem expansion {I : Type*} [Fintype I] (b : I → H)
    (hb : ∀ i, IsFiniteVector (linearRepresentation (ρ.comp K.subtype)) (b i)) :
    ∃ (n : ℕ) (w : X → Fin n → ℂ) (c : X → Fin n → ∀ v, C(Y v, ℂ)), ∀ x y,
      (∑ i, ⟪b i,ρ (p x y) (b i)⟫_ℂ) = ∑ t, w x t * ∏ v, c x t v (y v) := by
  let S := FibreSlices.sum fun i => Classical.choice (A.slices ρ (b i) (hb i) hρ hc ha)
  obtain ⟨w,hw⟩ := S.expansion
  exact ⟨S.size,w,S.factor,hw⟩

end SeparatedActions
end Langlands.Stabilization.Ordinary.Spectral
