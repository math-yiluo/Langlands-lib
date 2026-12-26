import Langlands.Endoscopy.Rigid.Global.LocalDegreeGrowth
import Langlands.Endoscopy.Rigid.Global.DecompositionSection
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-! # Global levels with prescribed divisibility of local degrees

At finitely many finite places, the local degrees of a global finite level can
be made divisible by any positive integer by passing to a smaller open normal
subgroup of the absolute Galois group.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField IsDedekindDomain Galois

universe u

/-- An open neighbourhood of `1` in a compact group is the preimage of a set containing an
open normal subgroup under an injective continuous homomorphism to a profinite group. -/
theorem exists_openNormalSubgroup_preimage_subset {G H : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [T2Space H] [TotallyDisconnectedSpace H] (f : G →ₜ* H) (hf : Function.Injective f)
    {W : Set G} (hW : IsOpen W) (h1 : (1 : G) ∈ W) :
    ∃ U : OpenNormalSubgroup H, f ⁻¹' (U : Set H) ⊆ W := by
  obtain ⟨t, ht, rfl⟩ := (f.continuous.isClosedEmbedding hf).isInducing.isOpen_iff.mp hW
  have h1' : (1 : H) ∈ t := by
    have h : f 1 ∈ t := h1
    rwa [map_one] at h
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ht h1'
  exact ⟨U, Set.preimage_mono hU⟩

/-- The cardinality of each fibre of the map of finite quotients is the relative index. -/
theorem card_fibre_eq_relIndex {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    {a b : Level K L} (h : a ≤ b) (x : a.Quot) :
    (fibre h x).card = (b.subgroup : Subgroup (L ≃ₐ[K] L)).relIndex a.subgroup := by
  classical
  have hsum : ∑ y : a.Quot, (fibre h y).card = Fintype.card b.Quot := by
    rw [← Finset.card_univ (α := b.Quot), Finset.card_eq_sum_card_fiberwise (f := quotMap h)
      (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    refine Finset.sum_congr rfl fun y _ => congrArg Finset.card ?_
    ext b
    simp [mem_fibre]
  rw [Finset.sum_congr rfl (fun y _ => card_fibre h y x), Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at hsum
  have hb : Fintype.card b.Quot = (b.subgroup : Subgroup (L ≃ₐ[K] L)).index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have ha : Fintype.card a.Quot = (a.subgroup : Subgroup (L ≃ₐ[K] L)).index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  rw [hb, ← Subgroup.relIndex_mul_index h.1, ha, mul_comm] at hsum
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hsum

variable {F : Type u} [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))

/-- At one finite place, the local degree can be made divisible by `N`. -/
theorem exists_openNormalSubgroup_dvd_relIndex_place
    (U : OpenNormalSubgroup Gal(AlgebraicClosure F/F)) (v : HeightOneSpectrum (𝓞 F))
    {N : ℕ} (hN : 0 < N) :
    ∃ U' : OpenNormalSubgroup Gal(AlgebraicClosure F/F),
      (U' : Subgroup Gal(AlgebraicClosure F/F)) ≤ U ∧
      N ∣ ((U' : Subgroup Gal(AlgebraicClosure F/F)).comap (decomp ι (.inr v)).toMonoidHom).relIndex
        ((U : Subgroup Gal(AlgebraicClosure F/F)).comap (decomp ι (.inr v)).toMonoidHom) := by
  let f := decomp ι (.inr v)
  let V : Subgroup (AlgebraicClosure (v.adicCompletion F) ≃ₐ[v.adicCompletion F]
      AlgebraicClosure (v.adicCompletion F)) :=
    (U : Subgroup Gal(AlgebraicClosure F/F)).comap f.toMonoidHom
  have hVn : V.Normal := U.isNormal'.comap _
  have hVo : IsOpen (V : Set (AlgebraicClosure (v.adicCompletion F) ≃ₐ[v.adicCompletion F]
      AlgebraicClosure (v.adicCompletion F))) := U.isOpen.preimage f.continuous
  obtain ⟨W, hWo, hWV, hNW⟩ := exists_isOpen_le_dvd_relIndex v V hVo hN
  obtain ⟨U₀, hU₀⟩ := exists_openNormalSubgroup_preimage_subset f (decomp_injective ι (.inr v))
    hWo W.one_mem
  refine ⟨U ⊓ U₀, inf_le_left, ?_⟩
  have hle : ((U ⊓ U₀ : OpenNormalSubgroup _) : Subgroup Gal(AlgebraicClosure F/F)).comap
      f.toMonoidHom ≤ W := fun x hx => hU₀ hx.2
  change N ∣ (Subgroup.comap f.toMonoidHom _).relIndex V
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ hle hWV]
  exact Dvd.dvd.mul_left hNW _

/-- At finitely many finite places, the local degrees can be made divisible by `N`. -/
theorem exists_openNormalSubgroup_dvd_relIndex
    (s : Finset (HeightOneSpectrum (𝓞 F))) {N : ℕ} (hN : 0 < N) :
    ∀ U : OpenNormalSubgroup Gal(AlgebraicClosure F/F),
    ∃ U' : OpenNormalSubgroup Gal(AlgebraicClosure F/F),
      (U' : Subgroup Gal(AlgebraicClosure F/F)) ≤ U ∧ ∀ v ∈ s,
      N ∣ ((U' : Subgroup Gal(AlgebraicClosure F/F)).comap (decomp ι (.inr v)).toMonoidHom).relIndex
        ((U : Subgroup Gal(AlgebraicClosure F/F)).comap (decomp ι (.inr v)).toMonoidHom) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun U => ⟨U, le_rfl, fun v hv => absurd hv (Finset.notMem_empty v)⟩
  | insert a s _ ih =>
    intro U
    obtain ⟨U₁, h₁, ha⟩ := exists_openNormalSubgroup_dvd_relIndex_place ι U a hN
    obtain ⟨U₂, h₂, hs⟩ := ih U₁
    refine ⟨U₂, h₂.trans h₁, fun v hv => ?_⟩
    have hle₂ := Subgroup.comap_mono (f := (decomp ι (.inr v)).toMonoidHom) h₂
    have hle₁ := Subgroup.comap_mono (f := (decomp ι (.inr v)).toMonoidHom) h₁
    rw [← Subgroup.relIndex_mul_relIndex _ _ _ hle₂ hle₁]
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact Dvd.dvd.mul_left ha _
    · exact Dvd.dvd.mul_right (hs v hv) _

/-- A larger global index whose local degrees at given finite places are divisible by `N`. -/
theorem exists_index_dvd_card_fibre (i : Index F) (s : Finset (HeightOneSpectrum (𝓞 F)))
    {N : ℕ} (hN : 0 < N) :
    ∃ (j : Index F) (h : i ≤ j), j.places = i.places ∧ j.level.order = i.level.order ∧
      ∀ v ∈ s, ∀ τ : (i.atPlace ι (.inr v)).Quot,
        N ∣ (fibre (Index.atPlace_le ι h (.inr v)) τ).card := by
  obtain ⟨U', hU', hdvd⟩ := exists_openNormalSubgroup_dvd_relIndex ι s hN i.level.subgroup
  let j : Index F := ⟨⟨U', i.level.order⟩, i.places⟩
  have h : i ≤ j := ⟨⟨hU', dvd_rfl⟩, Finset.Subset.refl _⟩
  refine ⟨j, h, rfl, rfl, fun v hv τ => ?_⟩
  rw [card_fibre_eq_relIndex]
  exact hdvd v hv

end Langlands.Endoscopy.Rigid.Global
