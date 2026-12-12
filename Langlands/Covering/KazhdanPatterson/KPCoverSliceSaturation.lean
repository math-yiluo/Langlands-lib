import Langlands.Covering.KazhdanPatterson.KPCoverSliceFibers

/-! # Clopen saturations of translated slices in a central cover -/

namespace Langlands.KazhdanPatterson

open Function Set Filter _root_.Topology
open BaseChange HarmonicAnalysis.UnitConjugation
open NormalizedTwoCocycle.Extension (projection mul_inl range_inl_eq_ker_projection)

attribute [local instance] trivialCoefficientAction

/-- Conjugacy saturation of the image of the translated slice. -/
def kpSliceSaturation {E Y : Type*} [Group E] (s : E) (ℓ : Y → E) : Set E :=
  range (groupSliceConjugation (kpTranslatedSlice s ℓ))

private theorem isOpenMap_of_locallyInjective_comp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {p : Y → Z} (hf : Continuous f) (hp : Continuous p)
    (hi : IsLocallyInjective p) (ho : IsOpenMap (p ∘ f)) : IsOpenMap f := by
  intro V hV
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨W, hW, hxW, hinj⟩ := hi (f x)
  have hU := ho _ (hV.inter (hW.preimage hf))
  apply mem_of_superset ((hW.inter (hU.preimage hp)).mem_nhds
    (show f x ∈ W ∩ p ⁻¹' ((p ∘ f) '' (V ∩ f ⁻¹' W)) from
      ⟨hxW, x, ⟨hx, hxW⟩, rfl⟩))
  rintro y ⟨hy, z, ⟨hz, hzW⟩, he⟩
  exact ⟨z, hz, hinj hzW hy he⟩

private theorem isClopen_of_kernel_translates {E G : Type*} [Group E] [Group G]
    [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace G]
    (p : E →* G) (hp : Continuous p) {V : Set E} (hV : IsOpen V)
    (hclosed : IsClosed (p '' V))
    (heq : ∀ d ∈ p.ker, ∀ z ∈ V, d * z ∈ V → (fun a => d * a) '' V = V) :
    IsClopen V := by
  refine ⟨?_, hV⟩
  refine ⟨?_⟩
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  by_cases hx' : p x ∈ p '' V
  · obtain ⟨z, hz, he⟩ := hx'
    let d := x * z⁻¹
    have hd : d ∈ p.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
    have hxV : x ∈ (fun a => d * a) '' V := ⟨z, hz, inv_mul_cancel_right x z⟩
    apply mem_of_superset ((Homeomorph.mulLeft d).isOpenMap _ hV |>.mem_nhds hxV)
    rintro _ ⟨w, hw, rfl⟩ hw'
    exact hx ((heq d hd w hw hw') ▸ hxV)
  · apply mem_of_superset ((hclosed.isOpen_compl.preimage hp).mem_nhds hx')
    exact fun y hy hyV => hy ⟨y, hyV, rfl⟩

variable {F A R : Type*} [Field F] [Ring R] [Algebra F R] [CommGroup A]
  [TopologicalSpace R] [IsTopologicalRing R]
  (σ : CentralTwoCocycle Rˣ A) (D : LocalSplitData (projection σ)) (s : σ.Extension)

local notation "g" => projection σ s
local notation "S" => adjointFixedAlgebra (unitConjugationAlgEquiv (F := F) (projection σ s))
local notation "i" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom (Subalgebra.val S)))

attribute [local instance] fixed_isTopologicalRing

variable {U : Set (adjointFixedAlgebra (unitConjugationAlgEquiv (F := F) (projection σ s)))}
  (ℓ : U → σ.Extension)

local notation "C" => groupSliceConjugation (kpTranslatedSlice s ℓ)

/-- Openness of the projected conjugation lifts along the local charts of the cover. -/
theorem isOpenMap_kpTranslatedSlice_conjugation :
    letI : TopologicalSpace σ.Extension := D.topology
    Continuous ℓ → IsOpenMap (projection σ ∘ C) → IsOpenMap C := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro hc ho
  exact isOpenMap_of_locallyInjective_comp
    ((continuous_fst.mul (continuous_const.mul (hc.comp continuous_snd))).mul continuous_fst.inv)
    D.continuous_projection D.isLocalHomeomorph_projection.isLocallyInjective ho

variable (hInv : ∀ u : (adjointFixedAlgebra
  (unitConjugationAlgEquiv (F := F) (projection σ s)))ˣ, ∀ x ∈ U,
    conjugationHomeomorph u x ∈ U)

local notation "β" => conjugationHomeomorphOn U hInv

/-- Closedness downstairs suffices for clopenness upstairs when the projected
conjugation is open and the slice has the two-point transporter property. -/
theorem isClopen_kpSliceSaturation
    (hπ : ∀ x, (projection σ (ℓ x) : R) = 1 + x.val.val)
    (hℓ : ∀ (u : Sˣ) (a : σ.Extension), projection σ a = i u →
      ∀ x, ℓ (β u x) = a * ℓ x * a⁻¹)
    (hTransport : ∀ x y : U, ∀ r : R,
      r * ((g : R) * (1 + x.val.val)) = ((g : R) * (1 + y.val.val)) * r → r ∈ S)
    (hclosed : IsClosed (range (projection σ ∘ C))) :
    letI : TopologicalSpace σ.Extension := D.topology
    Continuous ℓ → IsOpenMap (projection σ ∘ C) → IsClopen (kpSliceSaturation s ℓ) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro hc ho
  refine isClopen_of_kernel_translates (projection σ) D.continuous_projection
    (isOpenMap_kpTranslatedSlice_conjugation σ D s ℓ hc ho).isOpen_range ?_ ?_
  · rwa [kpSliceSaturation, ← range_comp]
  · rintro d hd _ ⟨b, rfl⟩ ⟨a, ha⟩
    have hcentral : ∀ z, Commute d z := by
      rw [← range_inl_eq_ker_projection] at hd
      obtain ⟨c, rfl⟩ := hd
      exact fun z => (mul_inl σ z c).symm
    exact kpTranslatedSlice_range_mul_eq_of_meets σ s ℓ hInv hπ hℓ hTransport d
      hcentral
      hd ⟨a, b, ha.symm⟩

end Langlands.KazhdanPatterson
