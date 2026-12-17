import Langlands.AlgebraicGeometry.StableSeparatedOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.Topology.GDelta.Basic

/-! # Proof that the canonical separated open has the stated properties -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

universe u

section OpenRestriction

variable {X S : Scheme.{u}} (f : X ⟶ S) (V : X.Opens)

/-- The open immersion `V ×_S V ⟶ X ×_S X` induced by an open `V` of `X`. -/
noncomputable abbrev restrictProdMap :
    pullback (V.ι ≫ f) (V.ι ≫ f) ⟶ pullback f f :=
  pullback.map (V.ι ≫ f) (V.ι ≫ f) f f V.ι V.ι (𝟙 S) (by simp) (by simp)

theorem diagonal_restrictProdMap :
    pullback.diagonal (V.ι ≫ f) ≫ restrictProdMap f V = V.ι ≫ pullback.diagonal f := by
  apply pullback.hom_ext <;> simp

theorem fst_restrictProdMap (w : ↑(pullback (V.ι ≫ f) (V.ι ≫ f))) :
    pullback.fst f f (restrictProdMap f V w) = V.ι (pullback.fst (V.ι ≫ f) (V.ι ≫ f) w) := by
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
  simp

theorem snd_restrictProdMap (w : ↑(pullback (V.ι ≫ f) (V.ι ≫ f))) :
    pullback.snd f f (restrictProdMap f V w) = V.ι (pullback.snd (V.ι ≫ f) (V.ι ≫ f) w) := by
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
  simp

/-- The diagonal of `V ⟶ S` is the inverse image of the diagonal of `X ⟶ S`. -/
theorem preimage_range_diagonal_restrictProdMap :
    restrictProdMap f V ⁻¹' Set.range (pullback.diagonal f) =
      Set.range (pullback.diagonal (V.ι ≫ f)) := by
  ext w
  constructor
  · rintro ⟨x, hx⟩
    have hx' : x = V.ι (pullback.fst (V.ι ≫ f) (V.ι ≫ f) w) := by
      rw [← fst_restrictProdMap, ← hx, ← Scheme.Hom.comp_apply, pullback.diagonal_fst]
      rfl
    refine ⟨pullback.fst (V.ι ≫ f) (V.ι ≫ f) w, (restrictProdMap f V).isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, diagonal_restrictProdMap, Scheme.Hom.comp_apply, ← hx', hx]
  · rintro ⟨u, rfl⟩
    exact ⟨V.ι u, by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
      diagonal_restrictProdMap]⟩

/-- Inverse image along the open immersion commutes with closure of the diagonal. -/
theorem preimage_closure_range_diagonal_restrictProdMap :
    restrictProdMap f V ⁻¹' closure (Set.range (pullback.diagonal f)) =
      closure (Set.range (pullback.diagonal (V.ι ≫ f))) := by
  rw [(restrictProdMap f V).isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
    (restrictProdMap f V).continuous, preimage_range_diagonal_restrictProdMap]

/-- The range of the open immersion consists of the points whose projections lie in `V`. -/
theorem range_restrictProdMap :
    Set.range (restrictProdMap f V) =
      pullback.fst f f ⁻¹' (V : Set X) ∩ pullback.snd f f ⁻¹' (V : Set X) := by
  rw [Scheme.Pullback.range_map, Scheme.Opens.range_ι]

end OpenRestriction

section Separated

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The restriction of `f` to its canonical open is separated. -/
theorem isSeparated_stableSeparatedOpen :
    IsSeparated ((stableSeparatedOpen f).ι ≫ f) := by
  set U := stableSeparatedOpen f
  refine ⟨IsClosedImmersion.of_isPreimmersion _ ?_⟩
  rw [← closure_subset_iff_isClosed, ← preimage_closure_range_diagonal_restrictProdMap,
    ← preimage_range_diagonal_restrictProdMap]
  intro w hw
  by_contra hD
  have hU : (pullback.fst f f (restrictProdMap f U w)) ∈ (U : Set X) := by
    rw [fst_restrictProdMap]
    exact (pullback.fst (U.ι ≫ f) (U.ι ≫ f) w).2
  exact hU (subset_closure ⟨_, ⟨hw, hD⟩, rfl⟩)

end Separated

section Dense

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- A point of the boundary of the diagonal lies, under the first projection, on the
frontier of any affine open containing its second projection. -/
theorem fst_mem_frontier_of_mem_boundary (V : X.Opens) [IsAffine V]
    {e : ↑(pullback f f)} (he : e ∈ closure (Set.range (pullback.diagonal f)) \
      Set.range (pullback.diagonal f)) (hV : pullback.snd f f e ∈ (V : Set X)) :
    pullback.fst f f e ∈ frontier (V : Set X) := by
  rw [V.isOpen.frontier_eq]
  refine ⟨?_, fun hV₁ => he.2 ?_⟩
  · rw [mem_closure_iff]
    intro o ho hfo
    have hW : IsOpen (pullback.fst f f ⁻¹' o ∩ pullback.snd f f ⁻¹' (V : Set X)) :=
      ((pullback.fst f f).continuous.isOpen_preimage o ho).inter
        ((pullback.snd f f).continuous.isOpen_preimage _ V.isOpen)
    obtain ⟨_, ⟨ho', hV'⟩, x, rfl⟩ := mem_closure_iff.mp he.1 _ hW ⟨hfo, hV⟩
    refine ⟨x, ?_, ?_⟩
    · simpa [← Scheme.Hom.comp_apply] using ho'
    · simpa [← Scheme.Hom.comp_apply] using hV'
  · have hrange : e ∈ Set.range (restrictProdMap f V) := by
      rw [range_restrictProdMap]
      exact ⟨hV₁, hV⟩
    obtain ⟨w, rfl⟩ := hrange
    have hw : w ∈ closure (Set.range (pullback.diagonal (V.ι ≫ f))) := by
      rw [← preimage_closure_range_diagonal_restrictProdMap]
      exact he.1
    rw [(pullback.diagonal (V.ι ≫ f)).isClosedEmbedding.isClosed_range.closure_eq,
      ← preimage_range_diagonal_restrictProdMap] at hw
    exact hw

/-- For quasi-compact source the canonical open is dense. -/
theorem dense_stableSeparatedOpen [CompactSpace X] :
    Dense (stableSeparatedOpen f : Set X) := by
  have hcover : (Set.univ : Set X) ⊆ ⋃ V : X.affineOpens, ((V : X.Opens) : Set X) := by
    intro x _
    have hx : x ∈ (⨆ V : X.affineOpens, (V : X.Opens)) := by
      rw [iSup_affineOpens_eq_top]
      trivial
    rw [TopologicalSpace.Opens.mem_iSup] at hx
    exact Set.mem_iUnion.mpr hx
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun V : X.affineOpens => ((V : X.Opens) : Set X)) (fun V => (V : X.Opens).isOpen) hcover
  set N := ⋃ V ∈ t, frontier ((V : X.Opens) : Set X)
  have hNc : IsClosed N := isClosed_biUnion_finset fun _ _ => isClosed_frontier
  have hNd : IsNowhereDense N := IsNowhereDense.biUnion fun V _ => by
    rw [isClosed_frontier.isNowhereDense_iff, ← frontier_compl]
    exact interior_frontier (V : X.Opens).isOpen.isClosed_compl
  have hsub : closure (pullback.fst f f '' (closure (Set.range (pullback.diagonal f)) \
      Set.range (pullback.diagonal f))) ⊆ N := by
    refine closure_minimal ?_ hNc
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨V, hVt, hV⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (pullback.snd f f e)))
    have : IsAffine (V : X.Opens) := V.2
    exact Set.mem_iUnion₂.mpr ⟨V, hVt, fst_mem_frontier_of_mem_boundary f V he hV⟩
  exact (isClosed_isNowhereDense_iff_compl.mp ⟨isClosed_closure, hNd.mono hsub⟩).2

end Dense

section BaseChange

variable {X S Y T : Scheme.{u}} {f : X ⟶ S} {p : Y ⟶ X} {h : Y ⟶ T} {g : T ⟶ S}

/-- The square comparing the first projections of `Y ×_T Y` and `X ×_S X` is cartesian. -/
theorem isPullback_fst_pullbackMap (hY : IsPullback p h f g) :
    IsPullback (pullback.map h h f f p p g hY.w.symm hY.w.symm) (pullback.fst h h)
      (pullback.fst f f) p := by
  have hout : IsPullback (pullback.snd h h ≫ p) (pullback.fst h h) f (h ≫ g) :=
    (IsPullback.of_hasPullback h h).flip.paste_horiz hY
  refine IsPullback.of_right (h₁₂ := pullback.snd f f) (v₁₃ := f) (h₂₂ := f) ?_
    (by simp) (IsPullback.of_hasPullback f f).flip
  convert hout using 1 <;> simp [hY.w]

/-- The square comparing the diagonals of `Y ⟶ T` and `X ⟶ S` is cartesian. -/
theorem isPullback_diagonal_pullbackMap (hY : IsPullback p h f g) :
    IsPullback (pullback.diagonal h) p (pullback.map h h f f p p g hY.w.symm hY.w.symm)
      (pullback.diagonal f) := by
  refine IsPullback.of_right (h₁₂ := pullback.fst h h) (v₁₃ := p)
    (h₂₂ := pullback.fst f f) ?_ ?_ (isPullback_fst_pullbackMap hY).flip
  · simpa using (IsPullback.of_id_fst (f := p))
  · apply pullback.hom_ext <;> simp

/-- The canonical open commutes with universally open base change. -/
theorem stableSeparatedOpen_eq_preimage (hY : IsPullback p h f g) [UniversallyOpen g] :
    stableSeparatedOpen h = p ⁻¹ᵁ stableSeparatedOpen f := by
  set ψ := pullback.map h h f f p p g hY.w.symm hY.w.symm
  have hp : UniversallyOpen p := MorphismProperty.of_isPullback hY.flip inferInstance
  have hψ : UniversallyOpen ψ :=
    MorphismProperty.of_isPullback (isPullback_fst_pullbackMap hY).flip hp
  have hD : ψ ⁻¹' Set.range (pullback.diagonal f) = Set.range (pullback.diagonal h) := by
    ext w
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy, -⟩ :=
        Scheme.exists_preimage_of_isPullback (isPullback_diagonal_pullbackMap hY) w x hx.symm
      exact ⟨y, hy⟩
    · rintro ⟨y, rfl⟩
      refine ⟨p y, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
        (isPullback_diagonal_pullbackMap hY).w]
  have hcl : ψ ⁻¹' closure (Set.range (pullback.diagonal f)) =
      closure (Set.range (pullback.diagonal h)) := by
    rw [ψ.isOpenMap.preimage_closure_eq_closure_preimage ψ.continuous, hD]
  have himg : pullback.fst h h '' (closure (Set.range (pullback.diagonal h)) \
      Set.range (pullback.diagonal h)) =
      p ⁻¹' (pullback.fst f f '' (closure (Set.range (pullback.diagonal f)) \
        Set.range (pullback.diagonal f))) := by
    rw [← hcl, ← hD, ← Set.preimage_sdiff]
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨ψ w, hw, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, (isPullback_fst_pullbackMap hY).w]
    · rintro ⟨e, he, hey⟩
      obtain ⟨w, hw, hwy⟩ :=
        Scheme.exists_preimage_of_isPullback (isPullback_fst_pullbackMap hY) e y hey
      exact ⟨w, by rw [Set.mem_preimage, hw]; exact he, hwy⟩
  ext1
  change (closure _)ᶜ = p ⁻¹' (closure _)ᶜ
  rw [himg, ← p.isOpenMap.preimage_closure_eq_closure_preimage p.continuous, Set.preimage_compl]

end BaseChange

/-- `StableSeparatedOpenStatement`: the canonical open is separated over the base, dense for
quasi-compact source, and commutes with universally open base change. -/
theorem stableSeparatedOpen_spec : StableSeparatedOpenStatement.{u} := by
  intro X S f
  refine ⟨isSeparated_stableSeparatedOpen f, fun _ => dense_stableSeparatedOpen f, ?_⟩
  intro Y T p h g _ hY
  exact stableSeparatedOpen_eq_preimage hY

end Langlands.AlgebraicGeometry
