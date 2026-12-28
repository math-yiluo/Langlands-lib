import Langlands.Representation.Smooth.Admissibility.CentralImage
import Mathlib.Topology.Algebra.Group.Quotient

/-! # Compact generation of the center and support modulo a central subgroup -/

noncomputable section

namespace Langlands.ZCompact

/-- Almost finite generation in Henniart–Vignéras, Definition 3.1.
Normality is automatic for subgroups of a central group. -/
def AlmostFG (Z : Type*) [Group Z] [TopologicalSpace Z] : Prop :=
  ∃ K : OpenSubgroup Z, IsCompact (K : Set Z) ∧ ∃ _ : K.toSubgroup.Normal,
    Group.FG (Z ⧸ K.toSubgroup)

/-- A compact set contains the image of the nonzero locus in the coset space. -/
def BoundedMod {G V : Type*} [Group G] [TopologicalSpace G] [Zero V]
    (Z : Subgroup G) (f : G → V) : Prop :=
  ∃ C : Set (G ⧸ Z), IsCompact C ∧ QuotientGroup.mk '' Function.support f ⊆ C

section Group

variable {H : Type*} [Group H] [TopologicalSpace H]

/-- Lift a finite set of monoid generators of the quotient and adjoin the compact kernel. -/
theorem AlmostFG.compact_generators (h : AlmostFG H) :
    ∃ S : Set H, IsCompact S ∧ Submonoid.closure S = ⊤ := by
  obtain ⟨K, hc, hn, hf⟩ := h
  obtain ⟨T, ht, hT⟩ := Monoid.exists_finite_of_isMulFG (H ⧸ K.toSubgroup)
  let q := QuotientGroup.mk' K.toSubgroup
  obtain ⟨s, hs⟩ := (QuotientGroup.mk'_surjective K.toSubgroup).hasRightInverse
  let S := (K : Set H) ∪ s '' T
  refine ⟨S, hc.union (ht.image s).isCompact, top_unique ?_⟩
  have hm : ⊤ ≤ (Submonoid.closure S).map q := by
    rw [← hT, Submonoid.closure_le]
    exact fun x hx => ⟨s x, Submonoid.subset_closure (Or.inr ⟨x, hx, rfl⟩), hs x⟩
  intro y _
  obtain ⟨x, hx, hxy⟩ := Submonoid.mem_map.mp (hm (Submonoid.mem_top (q y)))
  have hk : x⁻¹ * y ∈ K := QuotientGroup.eq.mp hxy
  simpa only [mul_inv_cancel_left] using (Submonoid.closure S).mul_mem hx
    (Submonoid.subset_closure (show x⁻¹ * y ∈ S from Or.inl hk))

/-- In the discrete finitely generated case take the trivial compact open subgroup. -/
theorem almostFG_of_discrete [DiscreteTopology H] [Group.FG H] : AlmostFG H := by
  let K : OpenSubgroup H := ⟨⊥, isOpen_discrete _⟩
  refine ⟨K, ?_, show (⊥ : Subgroup H).Normal from inferInstance, ?_⟩
  · exact (isCompact_singleton (x := (1 : H)))
  · exact Group.fg_of_surjective (QuotientGroup.mk'_surjective K.toSubgroup)

end Group

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [TopologicalSpace G] [IsTopologicalGroup G]
variable (ρ : Representation k G V) (Z : Subgroup G)

/-- On a compact set a smooth vector has only finitely many translates. -/
theorem finite_orbit_image {v : V} (hv : IsSmoothVector ρ v) {S : Set G} (hc : IsCompact S) :
    ((fun g => ρ g v) '' S).Finite := by
  obtain ⟨U, hu⟩ := hv
  obtain ⟨T, ht⟩ := hc.elim_finite_subcover (fun x : G => (x⁻¹ * ·) ⁻¹' (U : Set G))
    (fun x => U.isOpen.preimage (continuous_const.mul continuous_id))
    (fun x _ => Set.mem_iUnion.mpr ⟨x, by simp⟩)
  refine (T.finite_toSet.image fun g => ρ g v).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨t, ht, htx⟩ := Set.mem_iUnion₂.mp (ht hx)
  refine ⟨t, ht, ?_⟩
  have he : ρ (t⁻¹ * x) v = v := hu ⟨_, htx⟩
  calc
    ρ t v = ρ t (ρ (t⁻¹ * x) v) := by rw [he]
    _ = ρ x v := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]

/-- A compact set of central elements acts through finitely many operators.
Evaluation at a single smooth nonzero vector separates them by Schur's lemma. -/
theorem finite_central_image (hi : ρ.IsIrreducible) (hZ : Z ≤ Subgroup.center G)
    {v : V} (hv : IsSmoothVector ρ v) (hv0 : v ≠ 0) {S : Set Z} (hc : IsCompact S) :
    ((fun z : Z => ρ z) '' S).Finite := by
  apply Set.Finite.of_injOn (f := fun f : Module.End k V => f v) _ _
    (finite_orbit_image ρ hv (hc.image continuous_subtype_val))
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ h
    let a : centralImage ρ Z := ⟨ρ x - ρ y, (centralImage ρ Z).sub_mem
      (mem_centralImage ρ Z x) (mem_centralImage ρ Z y)⟩
    by_contra he
    have ha : a ≠ 0 := fun H => he (sub_eq_zero.mp (congrArg Subtype.val H))
    apply hv0
    apply (bijective_of_ne_zero ρ Z hi hZ a ha).injective
    rw [map_zero]
    exact sub_eq_zero.mpr h

/-- Smooth irreducible action of an almost finitely generated central subgroup
makes the central image a finite type algebra. -/
theorem finiteType_of_almostFG (hi : ρ.IsIrreducible) (hZ : Z ≤ Subgroup.center G)
    (hf : AlmostFG Z) {v : V} (hv : IsSmoothVector ρ v) (hv0 : v ≠ 0) :
    Algebra.FiniteType k (centralImage ρ Z) := by
  obtain ⟨S, hc, hS⟩ := hf.compact_generators
  let T := (fun z : Z => ρ z) '' S
  refine ⟨(centralImage ρ Z).fg_top.mpr (Subalgebra.fg_def.mpr
    ⟨T, finite_central_image ρ Z hi hZ hv hv0 hc, le_antisymm ?_ ?_⟩)⟩
  · apply Algebra.adjoin_le
    rintro _ ⟨x, _, rfl⟩
    exact mem_centralImage ρ Z x
  · have hmem (z : Z) : ρ z ∈ Algebra.adjoin k T := by
      have hz : z ∈ Submonoid.closure S := hS.symm ▸ Submonoid.mem_top z
      induction hz using Submonoid.closure_induction with
      | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
      | one => simp
      | mul x y _ _ hx hy =>
        rw [Subgroup.coe_mul, map_mul]
        exact (Algebra.adjoin k T).mul_mem hx hy
    rintro _ ⟨a, rfl⟩
    change Representation.asAlgebraHom (ρ.comp Z.subtype) a ∈ Algebra.adjoin k T
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact (Algebra.adjoin k T).zero_mem
    | add a b ha hb => rw [map_add]; exact (Algebra.adjoin k T).add_mem ha hb
    | single z c =>
      rw [Representation.asAlgebraHom_single]
      exact (Algebra.adjoin k T).smul_mem (hmem z) c

/-- The support lies in finitely many sets `t U Z` for any open subgroup `U`. -/
theorem finite_cover {f : G → V} (h : BoundedMod Z f) (U : OpenSubgroup G) :
    ∃ T : Finset G, ∀ x : G, f x ≠ 0 → ∃ t ∈ T, ∃ u ∈ U, ∃ z : Z, x = t * u * z := by
  obtain ⟨C, hc, hs⟩ := h
  let B (t : G) := (t⁻¹ * ·) ⁻¹' (U : Set G)
  let q := (QuotientGroup.mk : G → G ⧸ Z)
  have ho (t : G) : IsOpen (q '' B t) :=
    QuotientGroup.isOpenMap_coe _ (U.isOpen.preimage (continuous_const.mul continuous_id))
  have hcover : C ⊆ ⋃ t : G, q '' B t := by
    intro a _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    exact Set.mem_iUnion.mpr ⟨x, x, by simp [B], rfl⟩
  obtain ⟨T, ht⟩ := hc.elim_finite_subcover _ ho hcover
  refine ⟨T, fun x hx => ?_⟩
  obtain ⟨t, ht, y, hy, hyx⟩ := Set.mem_iUnion₂.mp (ht (hs ⟨x, hx, rfl⟩))
  refine ⟨t, ht, t⁻¹ * y, hy, ⟨y⁻¹ * x, QuotientGroup.eq.mp hyx⟩, ?_⟩
  simp

/-- A central-equivariant linear map onto the fixed space sends a generating orbit
with bounded support modulo `Z` to a finite set of generators over the central image. -/
theorem fg_fixed_of_bounded (hZ : Z ≤ Subgroup.center G) (J : Subgroup G)
    (e : V →ₗ[k] V) (he : e.range = fixedVectors ρ J)
    (hz : ∀ (z : Z) (x : V), e (ρ z x) = ρ z (e x))
    (v : V) (hv : IsSmoothVector ρ v)
    (hgen : Submodule.span k (Set.range fun g : G => ρ g v) = ⊤)
    (hs : BoundedMod Z (fun g => e (ρ g v))) : (fixed ρ Z hZ J).FG := by
  obtain ⟨U, hu⟩ := hv
  obtain ⟨T, ht⟩ := finite_cover Z hs U
  let S := (fun t => e (ρ t v)) '' (T : Set G)
  let N := Submodule.span (centralImage ρ Z) S
  refine Submodule.fg_def.mpr ⟨S, T.finite_toSet.image _, le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨t, _, rfl⟩
    change e (ρ t v) ∈ fixedVectors ρ J
    rw [← he]
    exact LinearMap.mem_range_self e _
  · suffices fixedVectors ρ J ≤ N.restrictScalars k from fun _ hx => this hx
    rw [← he, ← Submodule.map_top, ← hgen, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    change e (ρ g v) ∈ N
    by_cases hg : e (ρ g v) = 0
    · rw [hg]; exact N.zero_mem
    obtain ⟨t, ht, u, hu', z, rfl⟩ := ht g hg
    have hcomm : t * u * z = (z : G) * (t * u) := Subgroup.mem_center_iff.mp (hZ z.prop) _
    have huv : ρ u v = v := hu ⟨u, hu'⟩
    rw [hcomm, map_mul, Module.End.mul_apply, hz, map_mul, Module.End.mul_apply, huv]
    exact N.smul_mem (⟨ρ z, mem_centralImage ρ Z z⟩ : centralImage ρ Z)
      (Submodule.subset_span ⟨t, ht, rfl⟩)

/-- Local dimension bound for an arbitrary central-equivariant projection. -/
theorem finite_fixed_of_bounded (hi : ρ.IsIrreducible) (hZ : Z ≤ Subgroup.center G)
    (hf : AlmostFG Z) (J : Subgroup G) (e : V →ₗ[k] V) (he : e.range = fixedVectors ρ J)
    (hz : ∀ (z : Z) (x : V), e (ρ z x) = ρ z (e x))
    (v : V) (hv : IsSmoothVector ρ v) (hv0 : v ≠ 0)
    (hs : BoundedMod Z (fun g => e (ρ g v))) : FiniteDimensional k (fixedVectors ρ J) :=
  finite_fixed_of_fg ρ Z hi hZ (finiteType_of_almostFG ρ Z hi hZ hf hv hv0) J
    (fg_fixed_of_bounded ρ Z hZ J e he hz v hv (span_range_orbit_eq_top hi hv0) hs)

/-- The compact-quotient case of the dimension bound (Henniart–Vignéras, Proposition 3.6).
No compact averaging hypothesis is needed. -/
theorem finite_of_compact_quotient (hi : ρ.IsIrreducible) (hZ : Z ≤ Subgroup.center G)
    (hf : AlmostFG Z) [CompactSpace (G ⧸ Z)] (hρ : IsSmooth ρ) : FiniteDimensional k V := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra k G) ρ.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have htop : fixedVectors ρ ⊥ = ⊤ := by
    apply top_unique
    intro x _ g
    change ρ (g : G) x = x
    rw [Subgroup.mem_bot.mp g.prop, map_one, Module.End.one_apply]
  have h := finite_fixed_of_bounded ρ Z hi hZ hf ⊥ LinearMap.id
    (by rw [htop, LinearMap.range_id]) (fun _ _ => rfl) v (hρ v) hv
    ⟨Set.univ, isCompact_univ, Set.subset_univ _⟩
  rw [htop] at h
  exact Module.Finite.of_surjective (Submodule.subtype (⊤ : Submodule k V))
    (fun x => ⟨⟨x, Submodule.mem_top⟩, rfl⟩)

/-- For a smooth orbit under a central-equivariant linear map, boundedness modulo `Z`
is equivalent to compactness of the image of its support. -/
theorem boundedMod_iff_isCompact (hZ : Z ≤ Subgroup.center G)
    (e : V →ₗ[k] V) (hz : ∀ (z : Z) (x : V), e (ρ z x) = ρ z (e x))
    (v : V) (hv : IsSmoothVector ρ v) :
    BoundedMod Z (fun g => e (ρ g v)) ↔
      IsCompact ((QuotientGroup.mk : G → G ⧸ Z) '' Function.support (fun g => e (ρ g v))) := by
  refine ⟨?_, fun h => ⟨_, h, Set.Subset.rfl⟩⟩
  rintro ⟨C, hc, hs⟩
  refine hc.of_isClosed_subset ?_ hs
  apply (QuotientGroup.isQuotientMap_mk Z).isClosed_preimage.mp
  apply isOpen_compl_iff.mp
  obtain ⟨U, hu⟩ := hv
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  have hzero : e (ρ x v) = 0 := by
    by_contra h
    exact hx ⟨x, h, rfl⟩
  refine ⟨(x⁻¹ * ·) ⁻¹' (U : Set G), ?_,
    U.isOpen.preimage (continuous_const.mul continuous_id), by simp⟩
  rintro y hy ⟨g, hg, hgy⟩
  let z : Z := ⟨y⁻¹ * g, QuotientGroup.eq.mp hgy.symm⟩
  have hzg : g = (z : G) * y := by
    rw [← Subgroup.mem_center_iff.mp (hZ z.prop) y]
    exact (mul_inv_cancel_left y g).symm
  have hyx : ρ y v = ρ x v := by
    have hfix : ρ (x⁻¹ * y) v = v := hu ⟨_, hy⟩
    calc
      ρ y v = ρ x (ρ (x⁻¹ * y) v) := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
      _ = ρ x v := by rw [hfix]
  apply hg
  change e (ρ g v) = 0
  rw [hzg, map_mul, Module.End.mul_apply, hz, hyx, hzero, map_zero]

end Langlands.ZCompact
