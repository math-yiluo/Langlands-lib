import Langlands.Global.LeftCosetSpace
import Mathlib.Topology.Maps.Proper.Basic

/-! # Left cosets for a homomorphism split over a subgroup -/

universe u v

open Function Set Topology

namespace Langlands.Global

private theorem isProperMap_of_finiteFiberTranslations {X Y K : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Finite K] {q : X → Y} (hq : IsQuotientMap q)
    (translate : K → X ≃ₜ X) (htranslate : ∀ x y, q x = q y ↔ ∃ k, translate k x = y) :
    IsProperMap q := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨hq.continuous, ?_, ?_⟩
  · intro S hS
    rw [← hq.isClosed_preimage]
    have hsat : q ⁻¹' (q '' S) = ⋃ k, translate k '' S := by
      ext y
      simp only [mem_preimage, mem_image, mem_iUnion]
      constructor
      · rintro ⟨x, hx, hxy⟩
        obtain ⟨k, hk⟩ := (htranslate x y).mp hxy
        exact ⟨k, x, hx, hk⟩
      · rintro ⟨k, x, hx, hk⟩
        exact ⟨x, hx, (htranslate x y).mpr ⟨k, hk⟩⟩
    rw [hsat]
    exact isClosed_iUnion_of_finite fun k => (translate k).isClosedMap _ hS
  · intro y
    obtain ⟨x, rfl⟩ := hq.surjective y
    apply Finite.isCompact
    apply (finite_range (fun k => translate k x)).subset
    intro z hz
    have heq : q x = q z := (show q z = q x from hz).symm
    exact (htranslate x z).mp heq

/-- A continuous open surjection of topological groups with finite kernel is proper. -/
theorem isProperMap_groupHom_of_finiteKernel {A E : Type*} [Group A] [Group E]
    [TopologicalSpace A] [TopologicalSpace E] [IsTopologicalGroup E]
    {p : E →* A} (hpc : Continuous p) (hpo : IsOpenMap p) (hps : Surjective p)
    (hfin : (p.ker : Set E).Finite) : IsProperMap p := by
  let : Finite p.ker := hfin.to_subtype
  refine isProperMap_of_finiteFiberTranslations (hpo.isQuotientMap hpc hps)
    (fun k : p.ker => Homeomorph.mulRight (k : E)) fun x y => ?_
  constructor
  · intro h
    have hk : p (x⁻¹ * y) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
    exact ⟨⟨x⁻¹ * y, MonoidHom.mem_ker.mpr hk⟩, by simp⟩
  · rintro ⟨k, rfl⟩
    change p x = p (x * (k : E))
    rw [map_mul, MonoidHom.mem_ker.mp k.property, mul_one]

namespace LeftCosetSpace

variable {A : Type u} [Group A] {E : Type v} [Group E]
  {p : E →* A} {Γ : Subgroup A} {s : Γ →* E}

/-- The projection on homogeneous spaces induced by a homomorphism with a
specified lift of the subgroup. -/
def splitCoverProjection (hs : ∀ γ : Γ, p (s γ) = γ) :
    LeftCosetSpace s.range → LeftCosetSpace Γ :=
  lift s.range (mk Γ ∘ p) (by
    rintro ⟨_, γ, rfl⟩ x
    change mk Γ (p (s γ * x)) = mk Γ (p x)
    rw [map_mul, hs, mk_subgroup_mul])

@[simp]
theorem splitCoverProjection_mk (hs : ∀ γ : Γ, p (s γ) = γ) (x : E) :
    splitCoverProjection hs (mk s.range x) = mk Γ (p x) :=
  rfl

theorem surjective_splitCoverProjection (hs : ∀ γ : Γ, p (s γ) = γ)
    (hp : Surjective p) : Surjective (splitCoverProjection hs) := by
  intro q
  obtain ⟨x, rfl⟩ := mk_surjective Γ q
  obtain ⟨e, rfl⟩ := hp x
  exact ⟨mk s.range e, rfl⟩

/-- Right translation by the kernel parametrizes each nonempty fibre of the projection. -/
theorem splitCoverProjection_eq_iff (hs : ∀ γ : Γ, p (s γ) = γ)
    (x y : LeftCosetSpace s.range) :
    splitCoverProjection hs x = splitCoverProjection hs y ↔
      ∃ k : p.ker, rightTranslate s.range (k : E) x = y := by
  obtain ⟨x, rfl⟩ := mk_surjective s.range x
  obtain ⟨y, rfl⟩ := mk_surjective s.range y
  simp only [splitCoverProjection_mk, rightTranslate_mk]
  constructor
  · intro h
    let γ : Γ := ⟨p y * (p x)⁻¹, (mk_eq_mk_iff Γ _ _).mp h⟩
    let k := x⁻¹ * (s γ)⁻¹ * y
    have hk : p k = 1 := by
      simp [k, hs, γ, mul_assoc]
    refine ⟨⟨k, MonoidHom.mem_ker.mpr hk⟩, ?_⟩
    change mk s.range (x * k) = mk s.range y
    have hxy : x * k = s γ⁻¹ * y := by
      simp [k, ← mul_assoc]
    rw [hxy, ← mk_subgroup_mul s.range ⟨s γ⁻¹, γ⁻¹, rfl⟩ y]
  · rintro ⟨k, hk⟩
    have h := congrArg (splitCoverProjection hs) hk
    simpa [map_mul, MonoidHom.mem_ker.mp k.property] using h

/-- The kernel acts freely by right translations on the lifted quotient. -/
theorem injective_splitCoverKernelTranslate (hs : ∀ γ : Γ, p (s γ) = γ)
    (x : LeftCosetSpace s.range) :
    Injective (fun k : p.ker => rightTranslate s.range (k : E) x) := by
  obtain ⟨x, rfl⟩ := mk_surjective s.range x
  intro k l h
  have hmem : (x * (l : E)) * (x * (k : E))⁻¹ ∈ s.range :=
    (mk_eq_mk_iff s.range _ _).mp h
  obtain ⟨γ, hγ⟩ := hmem
  have hγ₀ : (γ : A) = 1 := by
    rw [← hs γ, hγ]
    simp [MonoidHom.mem_ker.mp k.property, MonoidHom.mem_ker.mp l.property]
  have hγ₁ : γ = 1 := Subtype.ext hγ₀
  apply Subtype.ext
  apply mul_left_cancel (a := x)
  symm
  apply mul_inv_eq_one.mp
  simpa only [hγ₁, map_one] using hγ.symm

/-- Pulling back a set of unique representatives gives a set of unique
representatives for the lifted subgroup. -/
theorem existsUnique_mul_mem_preimage (hs : ∀ γ : Γ, p (s γ) = γ)
    {S : Set A} (hS : ∀ x : A, ∃! γ : Γ, (γ : A) * x ∈ S) (x : E) :
    ∃! g : s.range, (g : E) * x ∈ p ⁻¹' S := by
  obtain ⟨γ, hγ, huniq⟩ := hS (p x)
  refine ⟨⟨s γ, γ, rfl⟩, ?_, ?_⟩
  · simpa only [mem_preimage, map_mul, hs] using hγ
  · rintro ⟨_, δ, rfl⟩ hδ
    change p (s δ * x) ∈ S at hδ
    rw [map_mul, hs] at hδ
    exact Subtype.ext (congrArg s (huniq δ hδ))

/-- The inverse image of the cosets represented in a set is represented by
the inverse image of that set in the covering group. -/
theorem splitCoverProjection_preimage_mk_image (hs : ∀ γ : Γ, p (s γ) = γ)
    (S : Set A) :
    splitCoverProjection hs ⁻¹' (mk Γ '' S) = mk s.range '' (p ⁻¹' S) := by
  ext q
  obtain ⟨x, rfl⟩ := mk_surjective s.range q
  constructor
  · rintro ⟨y, hy, heq⟩
    change mk Γ y = mk Γ (p x) at heq
    let γ : Γ := ⟨y * (p x)⁻¹, (mk_eq_mk_iff Γ _ _).mp heq.symm⟩
    refine ⟨s γ * x, ?_, mk_subgroup_mul s.range ⟨s γ, γ, rfl⟩ x⟩
    change p (s γ * x) ∈ S
    simpa [map_mul, hs, γ, mul_assoc] using hy
  · rintro ⟨e, he, heq⟩
    exact ⟨p e, he, congrArg (splitCoverProjection hs) heq⟩

variable [TopologicalSpace A] [TopologicalSpace E]

theorem continuous_splitCoverProjection (hs : ∀ γ : Γ, p (s γ) = γ)
    (hp : Continuous p) : Continuous (splitCoverProjection hs) :=
  continuous_lift s.range _ _ ((continuous_mk Γ).comp hp)

variable [IsTopologicalGroup A]

theorem isOpenMap_splitCoverProjection (hs : ∀ γ : Γ, p (s γ) = γ)
    (hp : IsOpenMap p) : IsOpenMap (splitCoverProjection hs) := by
  intro V hV
  have ho : IsOpen ((mk Γ ∘ p) '' ((mk s.range) ⁻¹' V)) :=
    ((isOpenQuotientMap_mk Γ).isOpenMap.comp hp) _
      (hV.preimage (continuous_mk s.range))
  rw [show mk Γ ∘ p = splitCoverProjection hs ∘ mk s.range from rfl, image_comp,
    image_preimage_eq V (mk_surjective s.range)] at ho
  exact ho

variable [IsTopologicalGroup E]

/-- The projection between left quotients is proper when the kernel is finite.
Every saturated closed set is a finite union of its right translates. -/
theorem isProperMap_splitCoverProjection (hs : ∀ γ : Γ, p (s γ) = γ)
    (hpc : Continuous p) (hpo : IsOpenMap p) (hps : Surjective p)
    (hfin : (p.ker : Set E).Finite) : IsProperMap (splitCoverProjection hs) := by
  have hq : IsQuotientMap (splitCoverProjection hs) := (isOpenMap_splitCoverProjection hs hpo).isQuotientMap
    (continuous_splitCoverProjection hs hpc) (surjective_splitCoverProjection hs hps)
  let : Finite p.ker := hfin.to_subtype
  exact isProperMap_of_finiteFiberTranslations hq
    (fun k : p.ker => rightTranslateHomeomorph s.range (k : E))
    (splitCoverProjection_eq_iff hs)

end LeftCosetSpace
end Langlands.Global
