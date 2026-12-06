import Langlands.Global.LeftCosetSpace
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Maps.Proper.Basic

/-! # Finite-level slices of a compact product quotient -/

noncomputable section

open Set Topology

set_option autoImplicit false

namespace Langlands.Global.LeftCosetSpace

variable {G A : Type*} [Group G] [Group A] [TopologicalSpace G] [TopologicalSpace A]
  [IsTopologicalGroup G] [IsTopologicalGroup A]
  (Γ : Subgroup (G × A)) (K : OpenSubgroup A) (b : A)

/-- The part of `Γ \ (G × A)` represented by pairs with second coordinate in `b K`. -/
def finiteLevelSlice : Set (LeftCosetSpace Γ) :=
  Set.range fun p : G × K => mk Γ (p.1, b * (p.2 : A))

/-- The parametrization of the slice by the real group and the level subgroup. -/
def finiteLevelCover (p : G × K) : finiteLevelSlice Γ K b :=
  ⟨mk Γ (p.1, b * (p.2 : A)), ⟨p, rfl⟩⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsTopologicalGroup A] in
theorem finiteLevelCover_val (p : G × K) :
    (finiteLevelCover Γ K b p : LeftCosetSpace Γ) = mk Γ (p.1, b * (p.2 : A)) := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsTopologicalGroup A] in
theorem finiteLevelCover_surjective : Function.Surjective (finiteLevelCover Γ K b) := by
  rintro ⟨q, p, rfl⟩
  exact ⟨p, rfl⟩

omit [Group G] [IsTopologicalGroup G] in
private theorem isOpenMap_finiteLevelRepresentative :
    IsOpenMap (fun p : G × K => (p.1, b * (p.2 : A))) :=
  IsOpenMap.id.prodMap ((Homeomorph.mulLeft b).isOpenMap.comp K.isOpen.isOpenMap_subtype_val)

theorem finiteLevelCover_isOpenQuotientMap :
    IsOpenQuotientMap (finiteLevelCover Γ K b) := by
  refine ⟨finiteLevelCover_surjective Γ K b, ?_, ?_⟩
  · exact ((continuous_mk Γ).comp (continuous_fst.prodMk
      ((continuous_const.mul continuous_subtype_val).comp continuous_snd))).subtype_mk _
  · exact ((isOpenQuotientMap_mk Γ).isOpenMap.comp
      (isOpenMap_finiteLevelRepresentative K b)).subtype_mk _

theorem isClopen_finiteLevelSlice : IsClopen (finiteLevelSlice Γ K b) := by
  let O := (⊤ : Subgroup G).prod K.toSubgroup
  have hO : IsOpen (O : Set (G × A)) := isOpen_univ.prod K.isOpen
  let : DiscreteTopology ((G × A) ⧸ O) := QuotientGroup.discreteTopology_iff.mpr hO
  let p : G × A → (G × A) ⧸ O := QuotientGroup.mk
  let B := mk Γ ⁻¹' finiteLevelSlice Γ K b
  have hB : B = p ⁻¹' (p '' B) := by
    refine subset_antisymm (subset_preimage_image _ _) ?_
    rintro x ⟨y, hy, hyx⟩
    have hxy : y⁻¹ * x ∈ O := QuotientGroup.leftRel_apply.mp (Quotient.exact hyx)
    obtain ⟨z, hz⟩ := hy
    change mk Γ (z.1, b * (z.2 : A)) = mk Γ y at hz
    let k : K := ⟨(y⁻¹ * x).2, hxy.2⟩
    refine ⟨(z.1 * (y⁻¹ * x).1, z.2 * k), ?_⟩
    change mk Γ (z.1 * (y⁻¹ * x).1, b * ((z.2 * k : K) : A)) = mk Γ x
    calc
      _ = rightTranslate Γ (y⁻¹ * x) (mk Γ (z.1, b * (z.2 : A))) := by
        rw [rightTranslate_mk]
        congr 1
        refine Prod.ext rfl ?_
        change b * ((z.2 : A) * (y⁻¹ * x).2) = (b * (z.2 : A)) * (y⁻¹ * x).2
        exact (mul_assoc _ _ _).symm
      _ = mk Γ x := by rw [hz, rightTranslate_mk, mul_inv_cancel_left]
  have hp : Continuous p := QuotientGroup.continuous_mk
  refine ⟨(isQuotientMap_mk Γ).isCoinducing.isClosed_preimage.mp ?_,
    (isQuotientMap_mk Γ).isCoinducing.isOpen_preimage.mp ?_⟩
  · change IsClosed B
    rw [hB]
    exact (isClosed_discrete (p '' B)).preimage hp
  · change IsOpen B
    rw [hB]
    exact (isOpen_discrete (p '' B)).preimage hp

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsTopologicalGroup A] in
theorem exists_mem_finiteLevelSlice (q : LeftCosetSpace Γ) :
    ∃ b : A, q ∈ finiteLevelSlice Γ K b := by
  obtain ⟨⟨g, a⟩, rfl⟩ := mk_surjective Γ q
  exact ⟨a, (g, 1), by simp⟩

private def finiteLevelConjugation : G × K →* G × A :=
  (MulAut.conj (1, b)).toMonoidHom.comp
    (MonoidHom.prodMap (MonoidHom.id G) K.toSubgroup.subtype)

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsTopologicalGroup A] in
private theorem finiteLevelConjugation_apply (p : G × K) :
    finiteLevelConjugation K b p = (p.1, b * (p.2 : A) * b⁻¹) := by
  change ((1, b) * (p.1, (p.2 : A)) * (1, b)⁻¹ : G × A) = _
  exact Prod.ext (by change 1 * p.1 * 1⁻¹ = p.1; simp) rfl

/-- The projection to `G` of the conjugate of `Γ` that preserves `G × K`. -/
def finiteLevelRealSubgroup : Subgroup G :=
  (Γ.comap (finiteLevelConjugation K b)).map (MonoidHom.fst G K)

theorem discreteTopology_finiteLevelRealSubgroup [T1Space G] [T1Space A] [DiscreteTopology Γ]
    (hK : IsCompact (K : Set A)) : DiscreteTopology (finiteLevelRealSubgroup Γ K b) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Δ := Γ.comap (finiteLevelConjugation K b)
  have hc : Continuous (finiteLevelConjugation (G := G) K b) := by
    rw [show (finiteLevelConjugation K b : G × K → G × A) =
      (fun p => (p.1, b * (p.2 : A) * b⁻¹)) from funext (finiteLevelConjugation_apply K b)]
    exact continuous_fst.prodMk
      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).mul_const _)
  have hi : Function.Injective (finiteLevelConjugation (G := G) K b) := by
    intro p q h
    simp only [finiteLevelConjugation_apply, Prod.mk.injEq, mul_left_inj, mul_right_inj] at h
    exact Prod.ext h.1 (Subtype.ext h.2)
  let : DiscreteTopology Δ := (isDiscrete_iff_discreteTopology.mp
    ((isDiscrete_iff_discreteTopology.mpr (inferInstance : DiscreteTopology Γ)).preimage
      hc.continuousOn hi) : DiscreteTopology Δ)
  have hΔ : IsClosed (Δ : Set (G × K)) :=
    (Subgroup.isClosed_of_discreteTopology (U := Γ)).preimage hc
  have hclosed : IsClosed ((Δ : Set (G × K)) \ Prod.fst ⁻¹' {1}) :=
    isClosed_of_subset_discrete_closed sdiff_subset
      (isDiscrete_iff_discreteTopology.mpr inferInstance) hΔ
  have himage := isClosedMap_fst_of_compactSpace _ hclosed
  have he : Prod.fst '' ((Δ : Set (G × K)) \ Prod.fst ⁻¹' {1}) =
      (finiteLevelRealSubgroup Γ K b : Set G) \ {1} := by
    ext g
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp.1, rfl⟩, hp.2⟩
    · rintro ⟨⟨p, hp, rfl⟩, h⟩
      exact ⟨p, ⟨hp, h⟩, rfl⟩
  rw [he] at himage
  apply discreteTopology_iff_isOpen_singleton_one.mpr
  have he' : ((↑) : finiteLevelRealSubgroup Γ K b → G) ⁻¹'
      ((finiteLevelRealSubgroup Γ K b : Set G) \ {1}) = {1}ᶜ := by
    ext x
    change ((x : G) ∈ (finiteLevelRealSubgroup Γ K b : Set G) ∧ (x : G) ∉ ({1} : Set G)) ↔
      x ∉ ({1} : Set (finiteLevelRealSubgroup Γ K b))
    have hx : (x : G) ∈ (finiteLevelRealSubgroup Γ K b : Set G) := x.property
    rw [and_iff_right hx]
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hn h
      apply hn
      rw [h]
      rfl
    · intro hn h
      apply hn
      apply Subtype.ext
      exact h
  rw [← isClosed_compl_iff, ← he']
  exact himage.preimage continuous_subtype_val

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsTopologicalGroup A] in
private theorem finiteLevelCover_fst_congr {p q : G × K}
    (h : finiteLevelCover Γ K b p = finiteLevelCover Γ K b q) :
    mk (finiteLevelRealSubgroup Γ K b) p.1 = mk (finiteLevelRealSubgroup Γ K b) q.1 := by
  have hv := congrArg Subtype.val h
  simp only [finiteLevelCover_val, mk_eq_mk_iff] at hv
  apply (mk_eq_mk_iff _ _ _).mpr
  refine ⟨q * p⁻¹, ?_, rfl⟩
  change finiteLevelConjugation K b (q * p⁻¹) ∈ Γ
  rw [finiteLevelConjugation_apply]
  convert hv using 1
  exact Prod.ext rfl (by
    change b * ((q.2 : A) * (p.2 : A)⁻¹) * b⁻¹ = (b * (q.2 : A)) * (b * (p.2 : A))⁻¹
    simp only [mul_inv_rev, mul_assoc])

/-- The projection of a slice to the real quotient forgets the second coordinate. -/
def finiteLevelProjection (q : finiteLevelSlice Γ K b) :
    LeftCosetSpace (finiteLevelRealSubgroup Γ K b) :=
  mk (finiteLevelRealSubgroup Γ K b) (Classical.choose q.property).1

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsTopologicalGroup A] in
theorem finiteLevelProjection_cover (p : G × K) :
    finiteLevelProjection Γ K b (finiteLevelCover Γ K b p) =
      mk (finiteLevelRealSubgroup Γ K b) p.1 := by
  apply finiteLevelCover_fst_congr
  apply Subtype.ext
  exact Classical.choose_spec (finiteLevelCover Γ K b p).property

theorem finiteLevelProjection_isOpenQuotientMap :
    IsOpenQuotientMap (finiteLevelProjection Γ K b) := by
  apply (finiteLevelCover_isOpenQuotientMap Γ K b).of_comp_iff.mp
  have h : finiteLevelProjection Γ K b ∘ finiteLevelCover Γ K b =
      mk (finiteLevelRealSubgroup Γ K b) ∘ Prod.fst := by
    funext p
    exact finiteLevelProjection_cover Γ K b p
  rw [h]
  exact (isOpenQuotientMap_mk _).comp
    ⟨Prod.fst_surjective, continuous_fst, isOpenMap_fst⟩

/-- Each real quotient at a compact open finite level is compact when the full product
quotient is compact. -/
theorem compactSpace_finiteLevelRealQuotient [CompactSpace (LeftCosetSpace Γ)] :
    CompactSpace (LeftCosetSpace (finiteLevelRealSubgroup Γ K b)) := by
  let : CompactSpace (finiteLevelSlice Γ K b) :=
    isCompact_iff_compactSpace.mp (isClopen_finiteLevelSlice Γ K b).1.isCompact
  exact (finiteLevelProjection_isOpenQuotientMap Γ K b).surjective.compactSpace
    (finiteLevelProjection_isOpenQuotientMap Γ K b).continuous

end Langlands.Global.LeftCosetSpace
