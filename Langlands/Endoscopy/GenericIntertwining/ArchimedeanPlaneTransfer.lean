import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRayPlane
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChamberCartan
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCompactVolume

/-! # Orthogonal changes of complex root coordinates -/
noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Module
open WeylLift WeylLift.CompactLabel
open scoped ComplexConjugate
open private orientation expand from
  Langlands.Endoscopy.GenericIntertwining.ArchimedeanOppositeImages
open private swap from Langlands.Endoscopy.GenericIntertwining.ArchimedeanChamberCartan

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R} {α : Dual ℝ S.splitPart} {B : RootBases S} {φ ψ : SL2.G ℂ →* G}

/-- The comparison at a common pair of images is orthogonal when both
Weyl elements belong to the same compact group. -/
theorem OppositeImages.complex_norm (q : OppositeImages φ ψ)
    (he : Topology.IsEmbedding fun x => ψ (sl2Upper x))
    (hk : φ sl2Weyl ∈ R.maximalCompact) (hk' : ψ sl2Weyl ∈ R.maximalCompact) (z : ℂ) :
    ‖q.upper z‖ = ‖z‖ := by
  have := R.t2Space
  have hn := q.norm_one R.isCompact_maximalCompact he hk hk'
  rcases orientation q with hi | hi
  · have h : q.upper z = z * q.upper 1 := by
      rw [expand q z, hi, ← mul_assoc, ← add_mul, Complex.re_add_im]
    rw [h, norm_mul, hn, mul_one]
  · have h : q.upper z = conj z * q.upper 1 := by
      rw [expand q z, hi, ← mul_assoc, ← add_mul]
      congr 1
      exact Complex.ext (by simp) (by simp)
    rw [h, norm_mul, hn, mul_one, Complex.norm_conj]

namespace RootBases

/-- At each root direction, one compact Weyl representative has the
specified pair of root images and realizes the selected real basis. -/
def ComplexRayBases (B : RootBases S) : Prop :=
  ∀ α ∈ S.rootDirections.roots, ∃ φ : SL2.G ℂ →* G,
    RootImages φ (S.rayExp α) (S.rayExp (-α)) ∧ φ sl2Weyl ∈ R.maximalCompact ∧
    B.ComplexPlane (S.raySpace α) (fun z => φ (sl2Upper z))

theorem ComplexPlane.isometry {V : Submodule ℝ 𝔸} {f g : ℂ → G} (h : B.ComplexPlane V f)
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (he : ∀ z, f z = g (e z)) : B.ComplexPlane V g := by
  obtain ⟨c, hi, hr⟩ := h.coordinates
  have hc : g ∘ (c.map e) = f ∘ c := funext fun i => (he (c i)).symm
  refine ⟨fun z => ?_, c.map e, hc.symm ▸ hi, hc.symm ▸ hr⟩
  obtain ⟨x, rfl⟩ := e.surjective z
  rw [← he]
  exact h.image x

theorem ComplexPlane.cartan (h : B.ComplexPlane (S.raySpace α) (fun z => φ (sl2Upper z)))
    (hc : B.CartanPaired) : B.ComplexPlane (S.raySpace (-α))
      (fun z => R.cartan (φ (sl2Upper z))) := by
  obtain ⟨c, hi, hr⟩ := h.coordinates
  refine ⟨fun z => ?_, c, R.cartan.injective.comp hi, ?_⟩
  · change R.cartan (φ _) ∈ S.rayExp (-α)
    rw [← cartan_ray]
    exact Set.mem_image_of_mem _ (h.image z)
  · change Set.range (R.cartan ∘ ((fun z => φ (sl2Upper z)) ∘ c)) = _
    rw [Set.range_comp, hr]
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun _ hx => hc.basis_mem hx) ?_
    intro y hy
    exact ⟨R.cartan y, by simpa only [neg_neg] using hc.basis_mem hy, R.cartan_cartan y⟩

theorem complexRayBases_of_positive (hc : B.CartanPaired)
    (hp : ∀ α ∈ (labeling S).pos (baseLabel S), ∃ φ : SL2.G ℂ →* G,
      RootImages φ (S.rayExp α) (S.rayExp (-α)) ∧ φ sl2Weyl ∈ R.maximalCompact ∧
      B.ComplexPlane (S.raySpace α) (fun z => φ (sl2Upper z))) : B.ComplexRayBases := by
  intro α hα
  by_cases ht : α ∈ (labeling S).pos (baseLabel S)
  · exact hp α ht
  obtain ⟨φ, hφ, hk, hv⟩ := hp _ ((((labeling S).chamber (baseLabel S)).neg_mem hα).mpr ht)
  obtain ⟨hm, hw⟩ := swap hφ hk
  have h := hv.cartan hc
  rw [neg_neg] at h hm
  exact ⟨_, hm, hw, h⟩

theorem ComplexRayBases.upper (h : B.ComplexRayBases) (hα : α ∈ S.rootDirections.roots)
    (hψ : RootImages ψ (S.rayExp α) (S.rayExp (-α))) (hk : ψ sl2Weyl ∈ R.maximalCompact) :
    B.ComplexPlane (S.raySpace α) (fun z => ψ (sl2Upper z)) := by
  obtain ⟨φ, hm, hw, hp⟩ := h α hα
  obtain ⟨q⟩ := OppositeImages.of_ranges hm.embedding hψ.embedding (hm.upper.trans hψ.upper.symm)
    (hm.lower.trans hψ.lower.symm).le
  exact hp.isometry ⟨q.upper, q.complex_norm hψ.embedding hw hk⟩ q.upper_eq

theorem ComplexRayBases.both (h : B.ComplexRayBases) (hα : α ∈ S.rootDirections.roots)
    (hψ : RootImages ψ (S.rayExp α) (S.rayExp (-α))) (hk : ψ sl2Weyl ∈ R.maximalCompact) :
    B.ComplexPlane (S.raySpace (-α)) (fun z => ψ (sl2Lower z)) ∧
      B.ComplexPlane (S.raySpace α) (fun z => ψ (sl2Upper (-z))) := by
  have ht := hψ.turn_images
  have hv := h.upper (S.rootDirections.neg hα) (ψ := RootImages.turn ψ)
    (by rw [neg_neg]; exact ht) (by rwa [RootImages.turn_weyl])
  exact ⟨hv.isometry (LinearIsometryEquiv.neg ℝ) (RootImages.turn_upper ψ),
    (h.upper hα hψ hk).isometry (LinearIsometryEquiv.neg ℝ) (fun z => by
      change ψ _ = ψ (sl2Upper (- -z))
      rw [neg_neg])⟩

end RootBases
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
