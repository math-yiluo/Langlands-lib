import Langlands.Covering.KazhdanPatterson.KPPointwiseGeneration
import Langlands.Covering.KazhdanPatterson.KPRapidLevelAction

/-! # Orthogonal families of sections from fibre subspaces -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open MeasureTheory
open scoped InnerProductSpace

namespace Langlands.KazhdanPatterson

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (H : Submodule ℂ (Lp F 2 ν)) (S : Submodule ℂ F) [CompleteSpace S]

/-- Those sections of `H` taking values almost everywhere in `S`. -/
def kpFibreSections : Submodule ℂ H :=
  LinearMap.ker (((S.starProjection.compLpL 2 ν).comp H.subtypeL - H.subtypeL).toLinearMap)

namespace kpFibreSections

theorem mem (w : H) : w ∈ kpFibreSections H S ↔ ∀ᵐ x ∂ν, w.val x ∈ S := by
  change (S.starProjection.compLpL 2 ν w.val - w.val = 0) ↔ _
  rw [sub_eq_zero]
  constructor
  · intro he
    have h := S.starProjection.coeFn_compLpL w.val
    rw [he] at h
    exact h.mono fun x hx => Submodule.starProjection_eq_self_iff.mp hx.symm
  · intro hw
    apply Lp.ext
    filter_upwards [S.starProjection.coeFn_compLpL w.val, hw] with x hx hy
    exact hx.trans (Submodule.starProjection_eq_self_iff.mpr hy)

instance [CompleteSpace H] : CompleteSpace (kpFibreSections H S) :=
  (ContinuousLinearMap.isClosed_ker
    ((S.starProjection.compLpL 2 ν).comp H.subtypeL - H.subtypeL)).completeSpace_coe

theorem orthogonal (T : Submodule ℂ F) [CompleteSpace T] (h : S ⟂ T) :
    kpFibreSections H S ⟂ kpFibreSections H T := by
  refine Submodule.isOrtho_iff_inner_eq.mpr fun u hu v hv => ?_
  change ⟪u.val,v.val⟫_ℂ = 0
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(mem H S u).mp hu,(mem H T v).mp hv] with x hx hy
  exact Submodule.isOrtho_iff_inner_eq.mp h _ hx _ hy

/-- Change the codomain of a section to its fibre subspace. -/
def inclusion : kpFibreSections H S →L[ℂ] Lp S 2 ν :=
  (S.orthogonalProjectionOnto.compLpL 2 ν).comp (H.subtypeL.comp (kpFibreSections H S).subtypeL)

theorem inclusion_ae (w : kpFibreSections H S) :
    ∀ᵐ x ∂ν, (inclusion H S w x).val = w.val.val x := by
  filter_upwards [S.orthogonalProjectionOnto.coeFn_compLpL w.val.val, (mem H S w.val).mp w.property]
    with x hx hy
  exact (congrArg Subtype.val hx).trans (Submodule.starProjection_eq_self_iff.mpr hy)

theorem inclusion_injective : Function.Injective (inclusion H S) := by
  intro u v h
  apply Subtype.ext
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [inclusion_ae H S u,inclusion_ae H S v] with x hx hy
  rw [← hx,← hy,h]

end kpFibreSections

section Restrict
variable {G Y : Type*} [Group G] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  (τ : G →* Y →L[ℂ] Y) (Z : Submodule ℂ Y) (hz : ∀ g, ∀ y ∈ Z, τ g y ∈ Z)

/-- The local representation on an invariant subspace. -/
def kpOnInvariant : Representation ℂ G Z where
  toFun g := (τ g).toLinearMap.restrict (hz g)
  map_one' := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change τ 1 z.val = z.val
    rw [map_one]
    rfl
  map_mul' g k := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change τ (g * k) z.val = τ g (τ k z.val)
    rw [map_mul]
    rfl

theorem kpOnInvariant_inner (hn : ∀ g z, ‖τ g z‖ = ‖z‖) (g : G) (u v : Z) :
    ⟪kpOnInvariant τ Z hz g u,kpOnInvariant τ Z hz g v⟫_ℂ = ⟪u,v⟫_ℂ :=
  (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (τ g).toLinearMap).mp (hn g) u.val v.val

theorem kpOnInvariant_continuous [TopologicalSpace G] (ht : ∀ y, Continuous fun g => τ g y) (z : Z) :
    Continuous fun g => kpOnInvariant τ Z hz g z :=
  (ht z.val).subtype_mk (fun g => hz g z.val z.property)

end Restrict

namespace kpFibreSections
variable {G : Type*} [Group G] (τ : G →* H →L[ℂ] H) (σ : G →* F →L[ℂ] F)
  (he : ∀ g (w : H), (τ g w).val =ᵐ[ν] fun x => σ g (w.val x))
  (hs : ∀ g, ∀ z ∈ S, σ g z ∈ S)

include he hs in
theorem stable (g : G) (w : H) (hw : w ∈ kpFibreSections H S) : τ g w ∈ kpFibreSections H S := by
  apply (mem H S _).mpr
  filter_upwards [he g w,(mem H S _).mp hw] with x hx hy
  rw [hx]
  exact hs _ _ hy

/-- The restricted section action is a pointwise model of the restricted
fibre action, with no hypothesis of finite multiplicity. -/
theorem pointwise :
    IsKPPointwiseModel (H := kpFibreSections H S) (F := S) ν (kpOnInvariant τ (kpFibreSections H S) (stable H S τ σ he hs))
      (kpOnInvariant σ S hs) := by
  refine ⟨inclusion H S, inclusion_injective H S, fun g w => ?_⟩
  let w' := kpOnInvariant τ (kpFibreSections H S) (stable H S τ σ he hs) g w
  filter_upwards [inclusion_ae H S w', inclusion_ae H S w, he g w.val] with x hx hy hz
  apply Subtype.ext
  change (inclusion H S w' x).val = σ g (inclusion H S w x).val
  rw [hx,hy]
  exact hz

end kpFibreSections
end Langlands.KazhdanPatterson
