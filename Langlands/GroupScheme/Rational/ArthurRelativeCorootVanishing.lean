import Langlands.GroupScheme.Rational.ArthurRelativeCombinatorics

/-! # Vanishing of relative projections and weights on coroot spans -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Classical

namespace Langlands.GroupScheme.ArthurRelative

open RealTorusSpace

variable {k : Type} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice T}
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "pr[" J "]" => levelProjection hG hi ν D (J : Set Roots)

include hν in
theorem levelProjection_eq_zero_of_mem_corootSubspace {R : Set Roots} (hR : R ⊆ Δ)
    {H : V T} (hH : H ∈ corootSubspace D R) : pr[R] H = 0 := by
  rw [← levelProjection_eq_projectionOnto hG hi hν D hR,
    Submodule.projectionOnto_apply_of_mem_right _ hH]
  rfl

/-- A weight of `K` attached to a root outside `J ⊆ K` vanishes on the coroot span of `J`. -/
theorem weight_eq_zero_of_mem_corootSpan (hν : IsGenericCocharacter i ν) {J K : Set Roots}
    (hJK : J ⊆ K) (hK : K ⊆ Δ) {α : Roots} (hα : α ∈ K) (hαJ : α ∉ J) {v : V T}
    (hv : v ∈ Submodule.span ℝ (D.realCorootsOf J)) : weight hG hi ν D K α v = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨β, hβ, rfl⟩ := hx
    rw [weight_coroot hG hi D hν hK hα β (hJK hβ)]
    have hne : α ≠ (β : Roots) := fun h => hαJ (h ▸ hβ)
    simp [hne]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, hx, smul_zero]

end Langlands.GroupScheme.ArthurRelative
