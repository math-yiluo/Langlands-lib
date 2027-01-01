import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRayVectors
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexCoordinate
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRootCoarsening

/-! # Complex coordinates on fixed root planes -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Module Wall
open WeylLift WeylLift.CompactLabel

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S T : ParabolicPair R}

namespace WeylLift

variable {a : WeylLift T S} (ha : a.rep = 1)

include ha in
theorem split_le_of_one : T.splitPart ≤ S.splitPart := by
  intro X hX
  have he := a.split_eq_ad (a.split.symm ⟨X, hX⟩)
  rw [a.split.apply_symm_apply, ha, inv_one, R.ad_one] at he
  exact (show (a.split.symm ⟨X, hX⟩ : 𝔸) = X from he.symm) ▸ (a.split.symm ⟨X, hX⟩).property

private theorem ad_one_eq : R.ad (1 : G) = LinearMap.id := by ext X; exact R.ad_one X

open private rootSpace_transport from
  Langlands.Endoscopy.GenericIntertwining.ArchimedeanOppositeRepresentatives

include ha in
theorem raySpace_of_one {α : Dual ℝ S.splitPart} (hα : α ∈ S.rootDirections.roots) :
    T.raySpace (S.mapDirection T a.split α) = S.raySpace α := by
  have hr (β : Dual ℝ S.splitPart) : T.IsRoot (a.split.symm.dualMap β) ↔ S.IsRoot β := by
    refine ⟨fun h => ?_, a.isRoot_split⟩
    have he : a.split.dualMap (a.split.symm.dualMap β) = β := by
      ext X
      rw [LinearEquiv.dualMap_apply, LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]
    exact he ▸ (show S.IsRoot (a.split.dualMap (a.split.symm.dualMap β)) from
      a.inverseLift.isRoot_split h)
  rw [← ParabolicPair.raySpace_map a.split _ hr (rootSpace_transport a) hα,
    ha, inv_one, ad_one_eq, Submodule.map_id]

theorem crossing_spaces {α : Dual ℝ T.splitPart} {X Y : T.splitPart}
    (hp : α ∈ (labeling T).pos (chamber X))
    (he : (labeling T).pos (chamber Y) = RootArrangement.cross ((labeling T).pos (chamber X)) α) :
    let w := (chamber X).lift.ratio (chamber Y).lift
    w.reverseSpace = T.raySpace (-α) ∧ w.inverseLift.reverseSpace = T.raySpace α := by
  have h₁ := (chamber X).lift.raySpace_cross_neg (chamber Y).lift hp he
  have h₂ := (chamber X).lift.raySpace_cross (chamber Y).lift hp he
  rw [show (chamber Y).lift.rep = 1 from rfl, inv_one, ad_one_eq, Submodule.map_id] at h₁
  rw [show (chamber X).lift.rep = 1 from rfl, inv_one, ad_one_eq, Submodule.map_id] at h₂
  dsimp only
  rw [ratio_inverse]
  exact ⟨h₁, h₂⟩

end WeylLift

namespace RootBases

/-- A complex parameter in an exponential subspace, identifying the exponentials
of the selected real basis vectors there with the image of an orthonormal pair. -/
structure ComplexPlane (B : RootBases S) (V : Submodule ℝ 𝔸) (f : ℂ → G) : Prop where
  image : ∀ z, f z ∈ R.expSet V
  coordinates : ∃ c : OrthonormalBasis (Fin 2) ℝ ℂ, Function.Injective (f ∘ c) ∧
    Set.range (f ∘ c) = B.rayBasisExp V

variable {B : RootBases S} {V : Submodule ℝ 𝔸} {f : ℂ → G} {w : WeylLift P Q}

theorem ComplexPlane.radical (h : B.ComplexPlane V f) (he : w.reverseSpace = V)
    (z : ℂ) : f z ∈ Q.nilradicalSubgroup := by
  obtain ⟨X, hX, hx⟩ := h.image z
  rw [← he] at hX
  rw [← hx]
  exact Q.exp_mem_nilradicalSubgroup hX.1

private theorem reindex_range {I J H : Type*} {u : I → H} {v : J → H}
    (hu : Function.Injective u) (hv : Function.Injective v) (h : Set.range u = Set.range v) :
    ∃ e : I ≃ J, ∀ i, v (e i) = u i := by
  have he (i : I) : ∃ j : J, v j = u i := by
    change u i ∈ Set.range v
    rw [← h]
    exact Set.mem_range_self _
  choose e he using he
  refine ⟨Equiv.ofBijective e ⟨fun i j hij => hu ?_, fun j => ?_⟩, he⟩
  · rw [← he, ← he, hij]
  · obtain ⟨i, hi⟩ := show v j ∈ Set.range u by rw [h]; exact Set.mem_range_self _
    exact ⟨i, hv ((he i).trans hi)⟩

set_option maxHeartbeats 800000 in
theorem ComplexPlane.coordinate (h : B.ComplexPlane V f) (he : w.reverseSpace = V)
    {b : WeylLift T Q} (hb : b.rep = 1) {D : RootBases T} (hd : Set.range D.vector = Set.range B.vector) :
    ComplexCoordinate w (D.inversionBasis b w) f := by
  obtain ⟨c, hc, hr⟩ := h.coordinates
  have hv : D.rayBasisExp V = B.rayBasisExp V := by rw [rayBasisExp, rayBasisExp, hd]
  have h₁ := D.rayBasisExp_inversion b w
  rw [hb, inv_one, WeylLift.ad_one_eq, Submodule.map_id, map_one] at h₁
  conv_lhs at h₁ => rw [he, hv, ← hr]
  let u := fun i => ((w.reverseExpHomeomorph (D.inversionBasis b w i)).val : G)
  change Set.range (f ∘ c) = Set.range u at h₁
  have hi : Function.Injective u := by
    intro i j hij
    apply (D.inversionBasis b w).injective
    apply w.reverseExpHomeomorph.injective
    exact Subtype.ext (Subtype.ext hij)
  obtain ⟨e, h₂⟩ := reindex_range hi hc h₁.symm
  refine ⟨c.reindex e.symm, fun i => ?_⟩
  rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
  exact (h₂ i).symm

end RootBases
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
