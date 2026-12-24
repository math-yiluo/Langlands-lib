import Langlands.Geometry.Building.Link.Fan

/-! # The finite reflection group and its actual mirrors -/

noncomputable section

namespace Langlands.Geometry.Building.Link

open AffineRootSystem AffineRootSystem.GalleryGeometry Set

variable {V A : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace A] [NormedAddTorsor V A] {Ψ : Set (A →ᵃ[ℝ] ℝ)}

/-- Central arrangement on the vector space, in the format of the affine gallery API. -/
def central (Ψ : Set (A →ᵃ[ℝ] ℝ)) : Set (V →ᵃ[ℝ] ℝ) :=
  LinearMap.toAffineMap '' derivativeRoots Ψ

theorem central_coroot {ψ : A →ᵃ[ℝ] ℝ} {v : V} (hv : IsCoroot Ψ ψ v) :
    IsCoroot (central Ψ) ψ.linear.toAffineMap v := by
  refine ⟨hv.1, ?_⟩
  rintro _ ⟨_, ⟨η, hη, rfl⟩, rfl⟩
  exact ⟨_, linear_mem_derivativeRoots (hv.2 _ hη), by ext; rfl⟩

theorem central_arrangement (hΨ : IsLocallyFiniteReflectionArrangement Ψ) :
    IsLocallyFiniteReflectionArrangement (central Ψ) := by
  have hfin : (central Ψ).Finite := hΨ.finite_derivativeRoots.image _
  refine ⟨?_, ?_, hfin.image _, ?_, fun _ _ => hfin.subset (fun _ h => h.1)⟩
  · apply top_unique
    rw [← hΨ.span_derivativeRoots_eq_top]
    exact Submodule.span_mono fun a ha => ⟨a.toAffineMap, ⟨a, ha, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
    exact hΨ.linear_ne_zero ψ hψ
  · rintro _ ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
    obtain ⟨v, hv⟩ := hΨ.exists_isCoroot ψ hψ
    exact ⟨v, central_coroot hv⟩

private def asAffine : (V ≃ₗ[ℝ] V) →* (V ≃ᵃ[ℝ] V) where
  toFun := LinearEquiv.toAffineEquiv
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

theorem mem_central_weyl {w : V ≃ₗ[ℝ] V} (hw : w ∈ derivativeWeylGroup Ψ) :
    w.toAffineEquiv ∈ affineWeylGroup (central Ψ) := by
  suffices derivativeWeylGroup Ψ ≤ (affineWeylGroup (central Ψ)).comap asAffine from this hw
  apply (Subgroup.closure_le _).2
  rintro _ ⟨ψ, hψ, v, hv, rfl⟩
  have he : (Module.reflection hv.1).toAffineEquiv = affineReflection ψ.linear.toAffineMap hv.1 := by
    ext y
    change y - ψ.linear y • v = (-ψ.linear y) • v + y
    rw [neg_smul, add_comm, sub_eq_add_neg]
  change (Module.reflection hv.1).toAffineEquiv ∈ affineWeylGroup (central Ψ)
  rw [he]
  exact affineReflection_mem_affineWeylGroup
    (show ψ.linear.toAffineMap ∈ central Ψ from ⟨_, linear_mem_derivativeRoots hψ, rfl⟩)
    (central_coroot hv)

theorem central_to_weyl (hΨ : IsLocallyFiniteReflectionArrangement Ψ)
    {e : V ≃ᵃ[ℝ] V} (he : e ∈ affineWeylGroup (central Ψ)) :
    e.linear ∈ derivativeWeylGroup Ψ := by
  suffices affineWeylGroup (central Ψ) ≤ (derivativeWeylGroup Ψ).comap AffineEquiv.linearHom from
    this he
  apply (Subgroup.closure_le _).2
  rintro _ ⟨_, ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩, v, hv, rfl⟩
  obtain ⟨z, hz⟩ := hΨ.exists_isCoroot ψ hψ
  obtain rfl := isCoroot_unique (central_arrangement hΨ) hv (central_coroot hz)
  exact reflection_mem_derivativeWeylGroup hψ hz

/-- Transitivity on the regular sign classes. -/
theorem weyl_transitive (hΨ : IsLocallyFiniteReflectionArrangement Ψ) {u v : V}
    (hu : Regular (derivativeRoots Ψ) u) (hv : Regular (derivativeRoots Ψ) v) :
    ∃ w ∈ derivativeWeylGroup Ψ, ∀ a ∈ derivativeRoots Ψ,
      SignType.sign (a (w u)) = SignType.sign (a v) := by
  have hreg {z : V} (hz : Regular (derivativeRoots Ψ) z) : IsRegular (central Ψ) z := by
    rintro _ ⟨a, ha, rfl⟩
    exact hz a ha
  have h0 (z : V) : (0 : V) ∈ facetClosure (central Ψ) z := by
    rintro _ ⟨a, ha, rfl⟩
    exact .inl (sign_eq_zero_iff.mpr (map_zero a))
  obtain ⟨e, he, hs⟩ := exists_facetRel_fixing (central_arrangement hΨ) (hreg hu) (hreg hv)
    (h0 _) (h0 _)
  refine ⟨e.val.linear, central_to_weyl hΨ e.property, fun a ha => ?_⟩
  have ht := e.val.toAffineMap.linear_apply_vsub u 0
  change e.val.linear (u - 0) = e.val u - e.val 0 at ht
  rw [he, sub_zero, sub_zero] at ht
  rw [ht]
  exact hs a.toAffineMap ⟨a, ha, rfl⟩

/-- A regular vector has trivial Weyl stabilizer, even at the level of signs. -/
theorem weyl_free (hΨ : IsLocallyFiniteReflectionArrangement Ψ) {u : V}
    (hu : Regular (derivativeRoots Ψ) u) {w : V ≃ₗ[ℝ] V} (hw : w ∈ derivativeWeylGroup Ψ)
    (hs : ∀ a ∈ derivativeRoots Ψ, SignType.sign (a (w u)) = SignType.sign (a u)) : w = 1 := by
  have hr : IsRegular (central Ψ) u := by
    rintro _ ⟨a, ha, rfl⟩
    exact hu a ha
  have hgen := (affineReflectionGalleryGeometry V V (central Ψ) (central_arrangement hΨ) u hr).1
  let e : affineWeylGroup (central Ψ) := ⟨w.toAffineEquiv, mem_central_weyl hw⟩
  have hfix : e.val '' facet (central Ψ) u = facet (central Ψ) u := by
    rw [image_facet (affineWeylGroup_le_rootStabilizer _ e.property), facet_eq_facet_iff]
    rintro _ ⟨a, ha, rfl⟩
    exact hs a ha
  have he := chamber_stabilizer_eq_one ReflectionGallery.reflectionGalleryFreeness
    (⟨facet (central Ψ) u, ⟨u, hr, rfl⟩⟩ : Chambers (central Ψ))
    (mem_facet_self _ _) hgen e hfix
  exact congrArg (fun f : affineWeylGroup (central Ψ) => f.val.linear) he

/-- Finite avoidance on a root kernel, also applicable when it is zero dimensional. -/
theorem generic_on_kernel {Φ : Set (Module.Dual ℝ V)} (hΦ : Φ.Finite)
    (a : Module.Dual ℝ V) : ∃ u : V, a u = 0 ∧ ∀ b ∈ Φ, b u = 0 → a.ker ≤ b.ker := by
  let S := {b ∈ Φ | ¬ a.ker ≤ b.ker}
  let : Finite S := (hΦ.subset (show S ⊆ Φ from fun _ h => h.1)).to_subtype
  obtain ⟨u, hu⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun b : S => b.val.comp a.ker.subtype) (by
      intro b
      by_contra h
      simp only [not_exists, not_not] at h
      exact b.property.2 fun y hy => h ⟨y, hy⟩)
  refine ⟨u.val, u.property, fun b hb hz => ?_⟩
  by_contra h
  exact hu ⟨b, hb, h⟩ hz

theorem eq_smul_of_ker_le {a b : Module.Dual ℝ V} {v : V} (hv : a v = 2)
    (hk : a.ker ≤ b.ker) : b = (b v / 2) • a := by
  ext y
  have he : b (y - (a y / 2) • v) = 0 := hk (show y - (a y / 2) • v ∈ a.ker by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hv]; ring)
  rw [map_sub, map_smul, smul_eq_mul] at he
  change b y = b v / 2 * a y
  linarith

/-- No reflection in the group introduces any extra wall. -/
theorem reflection_wall (hΨ : IsLocallyFiniteReflectionArrangement Ψ)
    {a : Module.Dual ℝ V} {v : V} (hv : a v = 2)
    (hw : Module.reflection hv ∈ derivativeWeylGroup Ψ) :
    ∃ b ∈ derivativeRoots Ψ, a.ker = b.ker := by
  obtain ⟨u, hu, hk⟩ := generic_on_kernel hΨ.finite_derivativeRoots a
  by_cases hr : Regular (derivativeRoots Ψ) u
  · have he := weyl_free hΨ hr hw (by simp [Module.reflection_apply, hu])
    have h := DFunLike.congr_fun he v
    change v - a v • v = v at h
    rw [hv] at h
    have hz := congrArg a h
    rw [map_sub, map_smul, smul_eq_mul, hv] at hz
    norm_num at hz
  unfold Regular at hr
  push Not at hr
  obtain ⟨b, hb, hz⟩ := hr
  have hba := hk b hb hz
  refine ⟨b, hb, le_antisymm hba ?_⟩
  have he := eq_smul_of_ker_le hv hba
  have hn : b v / 2 ≠ 0 := by
    intro h
    rw [h, zero_smul] at he
    obtain ⟨ψ, hψ, rfl⟩ := hb
    exact hΨ.linear_ne_zero ψ hψ he
  intro y hy
  rw [LinearMap.mem_ker, he, LinearMap.smul_apply, smul_eq_mul] at hy
  exact (mul_eq_zero.mp hy).resolve_left hn

end Langlands.Geometry.Building.Link
