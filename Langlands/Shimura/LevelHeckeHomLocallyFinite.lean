import Langlands.Shimura.LevelHeckeSchurDimensions
import Langlands.Shimura.LevelHeckeHomFinrank

/-! # Hecke Hom spaces into a locally finite direct sum

A `LocallyFiniteDecomposition R Y N` of a module `Y` consists of linear maps
`i t : N t → Y` and `p t : Y → N t` (`t ∈ T`, any index type) with `p t ∘ i t = 1`,
`p s ∘ i t = 0` for `s ≠ t`, such that every `y` has a finite set of indices outside of which
`p t y = 0` and is the sum of the `i t (p t y)` over it.

* `LocallyFiniteDecomposition.ofSpan`: such a decomposition from `p t ∘ i t = 1`,
  `p s ∘ i t = 0` and the condition that the ranges of the `i t` span `Y`;
* `LocallyFiniteDecomposition.projection_comp_of_inclusion_comp`: the projections commute with
  every endomorphism that the inclusions commute with;
* `LocallyFiniteDecomposition.toFixedVectors`: a decomposition of representations of a group
  `G` restricts to a decomposition of the modules of `H`-fixed vectors over the level Hecke
  algebra of `H`;
* `LocallyFiniteDecomposition.homEquivPi`: if the maps from `M` to `N t` vanish for `t`
  outside a finite set `S`, the maps from `M` to `Y` are the tuples of maps from `M` to the
  `N t`, `t ∈ S`;
* `finrank_heckeHom_fixedVectors_eq_card`: for representations of a topological group over
  `ℂ`, a compact open subgroup `J` and an irreducible admissible `π` with `π^J ≠ 0`, the
  dimension of `Hom_{H(J)}(π^J, Y^J)` for a decomposition of `Y` into irreducible admissible
  representations is the number of summands equivalent to `π`, when that number is finite.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.LevelHecke

/-- A locally finite decomposition of `Y` into the modules `N t`: linear maps
`i t : N t → Y` and `p t : Y → N t` with `p t ∘ i t = 1`, `p s ∘ i t = 0` for `s ≠ t`, such
that every `y` has a finite set `S` of indices outside of which `p t y = 0` and with
`y = ∑_{t ∈ S} i t (p t y)`. -/
structure LocallyFiniteDecomposition (R : Type*) [Semiring R] (Y : Type*) [AddCommMonoid Y]
    [Module R Y] {T : Type*} (N : T → Type*) [∀ t, AddCommMonoid (N t)] [∀ t, Module R (N t)]
    where
  /-- The inclusions of the summands. -/
  inclusion : ∀ t, N t →ₗ[R] Y
  /-- The projections to the summands. -/
  projection : ∀ t, Y →ₗ[R] N t
  projection_inclusion : ∀ t, projection t ∘ₗ inclusion t = LinearMap.id
  projection_inclusion_ne : ∀ s t, s ≠ t → projection s ∘ₗ inclusion t = 0
  exists_sum : ∀ y : Y, ∃ S : Finset T, (∀ t ∉ S, projection t y = 0) ∧
    ∑ t ∈ S, inclusion t (projection t y) = y

namespace LocallyFiniteDecomposition

section Basic

variable {R : Type*} [Semiring R] {Y : Type*} [AddCommMonoid Y] [Module R Y] {T : Type*}
  {N : T → Type*} [∀ t, AddCommMonoid (N t)] [∀ t, Module R (N t)]

/-- The sum over any finite set containing the support of `y` is `y`. -/
theorem sum_eq_of_support_subset (d : LocallyFiniteDecomposition R Y N) (y : Y) (S : Finset T)
    (hS : ∀ t ∉ S, d.projection t y = 0) :
    ∑ t ∈ S, d.inclusion t (d.projection t y) = y := by
  classical
  obtain ⟨S₀, hS₀, hsum⟩ := d.exists_sum y
  calc ∑ t ∈ S, d.inclusion t (d.projection t y)
      = ∑ t ∈ S ∪ S₀, d.inclusion t (d.projection t y) := by
        refine Finset.sum_subset Finset.subset_union_left fun t _ ht => ?_
        rw [hS t ht, map_zero]
    _ = ∑ t ∈ S₀, d.inclusion t (d.projection t y) := by
        refine (Finset.sum_subset Finset.subset_union_right fun t _ ht => ?_).symm
        rw [hS₀ t ht, map_zero]
    _ = y := hsum

/-- The projections commute with every endomorphism `f` of `Y` that the inclusions intertwine
with endomorphisms `g t` of the summands. -/
theorem projection_comp_of_inclusion_comp (d : LocallyFiniteDecomposition R Y N)
    (f : Y →ₗ[R] Y) (g : ∀ t, N t →ₗ[R] N t)
    (h : ∀ t, f ∘ₗ d.inclusion t = d.inclusion t ∘ₗ g t) (t : T) :
    d.projection t ∘ₗ f = g t ∘ₗ d.projection t := by
  classical
  refine LinearMap.ext fun y => ?_
  obtain ⟨S, hS, -⟩ := d.exists_sum y
  have hy := d.sum_eq_of_support_subset y (insert t S)
    (fun s hs => hS s (fun h => hs (Finset.mem_insert_of_mem h)))
  simp only [LinearMap.comp_apply]
  conv_lhs => rw [← hy]
  rw [map_sum, map_sum, Finset.sum_eq_single t]
  · rw [← LinearMap.comp_apply f, h, LinearMap.comp_apply, ← LinearMap.comp_apply (d.projection t),
      d.projection_inclusion, LinearMap.id_apply]
  · intro s _ hst
    rw [← LinearMap.comp_apply f, h, LinearMap.comp_apply, ← LinearMap.comp_apply (d.projection t),
      d.projection_inclusion_ne t s (Ne.symm hst), LinearMap.zero_apply]
  · intro ht
    exact absurd (Finset.mem_insert_self t S) ht

/-- A locally finite decomposition from inclusions and projections with `p t ∘ i t = 1` and
`p s ∘ i t = 0` for `s ≠ t` whose ranges span `Y`. -/
def ofSpan (i : ∀ t, N t →ₗ[R] Y) (p : ∀ t, Y →ₗ[R] N t)
    (hpi : ∀ t, p t ∘ₗ i t = LinearMap.id) (hpi' : ∀ s t, s ≠ t → p s ∘ₗ i t = 0)
    (hspan : ⨆ t, LinearMap.range (i t) = ⊤) : LocallyFiniteDecomposition R Y N where
  inclusion := i
  projection := p
  projection_inclusion := hpi
  projection_inclusion_ne := hpi'
  exists_sum y := by
    classical
    have key : ∃ S : Finset T, ∀ S' : Finset T, S ⊆ S' →
        (∀ t ∉ S', p t y = 0) ∧ ∑ t ∈ S', i t (p t y) = y := by
      have hy : y ∈ ⨆ t, LinearMap.range (i t) := hspan ▸ Submodule.mem_top
      induction hy using Submodule.iSup_induction' with
      | mem t y hy =>
        obtain ⟨x, rfl⟩ := hy
        refine ⟨{t}, fun S' hS' => ⟨fun s hs => ?_, ?_⟩⟩
        · have hst : s ≠ t := fun h => hs (h ▸ hS' (Finset.mem_singleton_self t))
          rw [← LinearMap.comp_apply, hpi' s t hst, LinearMap.zero_apply]
        · rw [Finset.sum_eq_single t]
          · rw [← LinearMap.comp_apply (p t), hpi, LinearMap.id_apply]
          · intro s _ hst
            rw [← LinearMap.comp_apply (p s), hpi' s t hst, LinearMap.zero_apply, map_zero]
          · intro ht
            exact absurd (hS' (Finset.mem_singleton_self t)) ht
      | zero => exact ⟨∅, fun S' _ => ⟨fun _ _ => map_zero _, by simp⟩⟩
      | add y z _ _ hy hz =>
        obtain ⟨Sy, hSy⟩ := hy
        obtain ⟨Sz, hSz⟩ := hz
        refine ⟨Sy ∪ Sz, fun S' hS' => ?_⟩
        obtain ⟨hy0, hys⟩ := hSy S' (Finset.union_subset_left hS')
        obtain ⟨hz0, hzs⟩ := hSz S' (Finset.union_subset_right hS')
        refine ⟨fun t ht => by rw [map_add, hy0 t ht, hz0 t ht, add_zero], ?_⟩
        simp only [map_add, Finset.sum_add_distrib, hys, hzs]
    obtain ⟨S, hS⟩ := key
    exact ⟨S, hS S subset_rfl⟩

theorem inclusion_projection_mem_iSup (d : LocallyFiniteDecomposition R Y N) (y : Y) :
    y ∈ ⨆ t, LinearMap.range (d.inclusion t) := by
  obtain ⟨S, -, hsum⟩ := d.exists_sum y
  rw [← hsum]
  exact Submodule.sum_mem _ fun t _ =>
    Submodule.mem_iSup_of_mem t (LinearMap.mem_range_self _ _)

/-- Refining every summand `N t` of a decomposition by a decomposition of `N t` into the
`M t c` gives a decomposition of `Y` into the `M t c`, indexed by the pairs `⟨t, c⟩`. -/
def sigma {C : T → Type*} {M : ∀ t, C t → Type*} [∀ t c, AddCommMonoid (M t c)]
    [∀ t c, Module R (M t c)] (d : LocallyFiniteDecomposition R Y N)
    (d' : ∀ t, LocallyFiniteDecomposition R (N t) (M t)) :
    LocallyFiniteDecomposition R Y (fun p : Σ t, C t => M p.1 p.2) :=
  ofSpan (fun p => d.inclusion p.1 ∘ₗ (d' p.1).inclusion p.2)
    (fun p => (d' p.1).projection p.2 ∘ₗ d.projection p.1)
    (by
      rintro ⟨t, c⟩
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [← LinearMap.comp_apply (d.projection t), d.projection_inclusion, LinearMap.id_apply,
        ← LinearMap.comp_apply ((d' t).projection c), (d' t).projection_inclusion,
        LinearMap.id_apply])
    (by
      rintro ⟨s, c'⟩ ⟨t, c⟩ hne
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      by_cases hst : s = t
      · subst hst
        have hc : c' ≠ c := fun h => hne (h ▸ rfl)
        rw [← LinearMap.comp_apply (d.projection s), d.projection_inclusion, LinearMap.id_apply,
          ← LinearMap.comp_apply ((d' s).projection c'), (d' s).projection_inclusion_ne c' c hc,
          LinearMap.zero_apply]
      · rw [← LinearMap.comp_apply (d.projection s), d.projection_inclusion_ne s t hst,
          LinearMap.zero_apply, map_zero])
    (by
      refine eq_top_iff.mpr fun y _ => ?_
      obtain ⟨S, -, hsum⟩ := d.exists_sum y
      rw [← hsum]
      refine Submodule.sum_mem _ fun t _ => ?_
      obtain ⟨S', -, hsum'⟩ := (d' t).exists_sum (d.projection t y)
      rw [← hsum', map_sum]
      exact Submodule.sum_mem _ fun c _ =>
        Submodule.mem_iSup_of_mem (⟨t, c⟩ : Σ t, C t) (LinearMap.mem_range_self _ _))

theorem sigma_inclusion {C : T → Type*} {M : ∀ t, C t → Type*} [∀ t c, AddCommMonoid (M t c)]
    [∀ t c, Module R (M t c)] (d : LocallyFiniteDecomposition R Y N)
    (d' : ∀ t, LocallyFiniteDecomposition R (N t) (M t)) (p : Σ t, C t) :
    (d.sigma d').inclusion p = d.inclusion p.1 ∘ₗ (d' p.1).inclusion p.2 :=
  rfl

end Basic

section Basis

variable {R : Type*} [CommSemiring R] {Y : Type*} [AddCommMonoid Y] [Module R Y] {T : Type*}
  {N : T → Type*} [∀ t, AddCommMonoid (N t)] [∀ t, Module R (N t)]

/-- The decomposition defined by a basis `b` of `Y` whose index set is identified with
`Σ t, I t` and bases `bN t` of the summands indexed by the `I t`: the inclusion of `N t` sends
`bN t i` to `b (e.symm ⟨t, i⟩)`. -/
def ofBasis {ι : Type*} {I : T → Type*} (b : Module.Basis ι R Y) (e : ι ≃ Σ t, I t)
    (bN : ∀ t, Module.Basis (I t) R (N t)) : LocallyFiniteDecomposition R Y N :=
  ofSpan (fun t => (bN t).constr R fun i => b (e.symm ⟨t, i⟩))
    (fun t => (bN t).repr.symm.toLinearMap ∘ₗ
      Finsupp.lcomapDomain (fun i => e.symm ⟨t, i⟩)
        (fun i j h => by simpa using e.symm.injective h) ∘ₗ b.repr.toLinearMap)
    (by
      intro t
      refine (bN t).ext fun i => ?_
      simp only [LinearMap.comp_apply, Module.Basis.constr_basis, LinearEquiv.coe_coe,
        Module.Basis.repr_self, LinearMap.id_apply]
      change (bN t).repr.symm (Finsupp.comapDomain (fun i => e.symm ⟨t, i⟩)
        (Finsupp.single (e.symm ⟨t, i⟩) 1) _) = _
      rw [Finsupp.comapDomain_single, Module.Basis.repr_symm_single, one_smul])
    (by
      intro s t hst
      refine (bN t).ext fun i => ?_
      simp only [LinearMap.comp_apply, Module.Basis.constr_basis, LinearEquiv.coe_coe,
        Module.Basis.repr_self, LinearMap.zero_apply]
      change (bN s).repr.symm (Finsupp.comapDomain (fun j => e.symm ⟨s, j⟩)
        (Finsupp.single (e.symm ⟨t, i⟩) 1) _) = 0
      convert map_zero (bN s).repr.symm
      ext j
      show Finsupp.single (e.symm ⟨t, i⟩) (1 : R) (e.symm ⟨s, j⟩) = 0
      refine Finsupp.single_eq_of_ne ?_
      intro h
      have := e.symm.injective h
      simp only [Sigma.mk.inj_iff] at this
      exact hst this.1)
    (by
      refine eq_top_iff.mpr ?_
      rw [← b.span_eq, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      refine Submodule.mem_iSup_of_mem (e x).1 ⟨bN (e x).1 (e x).2, ?_⟩
      rw [Module.Basis.constr_basis]
      simp)

theorem ofBasis_inclusion_basis {ι : Type*} {I : T → Type*} (b : Module.Basis ι R Y)
    (e : ι ≃ Σ t, I t) (bN : ∀ t, Module.Basis (I t) R (N t)) (t : T) (i : I t) :
    (ofBasis b e bN).inclusion t (bN t i) = b (e.symm ⟨t, i⟩) :=
  Module.Basis.constr_basis _ _ _ _

end Basis

section FixedVectors

variable {R G : Type*} [Field R] [Group G] {Y : Type*} [AddCommGroup Y] [Module R Y]
  {T : Type*} {N : T → Type*} [∀ t, AddCommGroup (N t)] [∀ t, Module R (N t)]
  {σY : Representation R G Y} {σN : ∀ t, Representation R G (N t)}

/-- An inclusion intertwining the group actions, as an intertwining map. -/
def inclusionIntertwining (d : LocallyFiniteDecomposition R Y N)
    (hi : ∀ t g, d.inclusion t ∘ₗ σN t g = σY g ∘ₗ d.inclusion t) (t : T) :
    (σN t).IntertwiningMap σY :=
  { d.inclusion t with isIntertwining' := hi t }

/-- If the inclusions intertwine the group actions, so do the projections. -/
def projectionIntertwining (d : LocallyFiniteDecomposition R Y N)
    (hi : ∀ t g, d.inclusion t ∘ₗ σN t g = σY g ∘ₗ d.inclusion t) (t : T) :
    σY.IntertwiningMap (σN t) :=
  { d.projection t with
    isIntertwining' := fun g =>
      d.projection_comp_of_inclusion_comp (σY g) (fun t => σN t g) (fun t => (hi t g).symm) t }

/-- A decomposition of representations whose inclusions intertwine the group actions restricts
to a decomposition of the `H`-fixed vectors as modules over the level Hecke algebra of `H`. -/
def toFixedVectors (d : LocallyFiniteDecomposition R Y N)
    (hi : ∀ t g, d.inclusion t ∘ₗ σN t g = σY g ∘ₗ d.inclusion t) (H : Subgroup G) :
    LocallyFiniteDecomposition (LevelHeckeAlgebra R H) (fixedVectors σY H)
      (fun t => fixedVectors (σN t) H) where
  inclusion t := fixedVectorsHeckeMap H (d.inclusionIntertwining hi t)
  projection t := fixedVectorsHeckeMap H (d.projectionIntertwining hi t)
  projection_inclusion t :=
    LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (d.projection_inclusion t) (x : N t))
  projection_inclusion_ne s t hst :=
    LinearMap.ext fun x =>
      Subtype.ext (LinearMap.congr_fun (d.projection_inclusion_ne s t hst) (x : N t))
  exists_sum y := by
    obtain ⟨S, hS, hsum⟩ := d.exists_sum (y : Y)
    refine ⟨S, fun t ht => Subtype.ext (hS t ht), Subtype.ext ?_⟩
    rw [Submodule.coe_sum]
    exact hsum

end FixedVectors

section Hom

variable {k 𝓗 M Y : Type*} [CommRing k] [Ring 𝓗] [Algebra k 𝓗]
  [AddCommGroup M] [Module 𝓗 M]
  [AddCommGroup Y] [Module k Y] [Module 𝓗 Y] [IsScalarTower k 𝓗 Y]
  {T : Type*} {N : T → Type*} [∀ t, AddCommGroup (N t)] [∀ t, Module k (N t)]
  [∀ t, Module 𝓗 (N t)] [∀ t, IsScalarTower k 𝓗 (N t)]

/-- If every map from `M` to `N t` vanishes for `t` outside the finite set `S`, then a map from
`M` to `Y` is determined by its compositions with the projections `p t`, `t ∈ S`, and these
can be prescribed arbitrarily. -/
def homEquivPi (d : LocallyFiniteDecomposition 𝓗 Y N) (S : Finset T)
    (hS : ∀ t ∉ S, ∀ f : M →ₗ[𝓗] N t, f = 0) :
    (M →ₗ[𝓗] Y) ≃ₗ[k] (∀ t : S, M →ₗ[𝓗] N t) where
  toFun f t := d.projection t ∘ₗ f
  invFun g := ∑ t : S, d.inclusion t ∘ₗ g t
  map_add' f g := by
    funext t
    exact LinearMap.comp_add _ _ _
  map_smul' c f := by
    funext t
    refine LinearMap.ext fun x => ?_
    simp [LinearMap.map_smul_of_tower]
  left_inv f := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.sum_apply]
    simp only [LinearMap.comp_apply]
    rw [Finset.sum_coe_sort S (fun t => d.inclusion t (d.projection t (f x)))]
    exact d.sum_eq_of_support_subset (f x) S fun t ht =>
      LinearMap.congr_fun (hS t ht (d.projection t ∘ₗ f)) x
  right_inv g := by
    funext t
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    rw [Finset.sum_eq_single t]
    · rw [← LinearMap.comp_apply (d.projection (t : T)), d.projection_inclusion, LinearMap.id_apply]
    · intro s _ hst
      rw [← LinearMap.comp_apply (d.projection (t : T)),
        d.projection_inclusion_ne _ _ (fun h => hst (Subtype.ext h).symm), LinearMap.zero_apply]
    · intro h
      exact absurd (Finset.mem_univ t) h

end Hom

end LocallyFiniteDecomposition

section Count

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (J : CompactOpenLevel G) {U : Type*} [AddCommGroup U] [Module ℂ U] (π : Representation ℂ G U)

omit [IsTopologicalGroup G] in
/-- The Hecke-linear maps between the fixed vectors of two admissible representations form a
finite-dimensional space. -/
theorem finite_heckeHom_fixedVectors (hπ : IsAdmissible π) {W : Type*} [AddCommGroup W]
    [Module ℂ W] (τ : Representation ℂ G W) (hτ : IsAdmissible τ) :
    Module.Finite ℂ (fixedVectors π J.subgroup →ₗ[LevelHeckeAlgebra ℂ J.subgroup]
      fixedVectors τ J.subgroup) := by
  have : Module.Finite ℂ (fixedVectors π J.subgroup) := hπ.2 J.openSubgroup
  have : Module.Finite ℂ (fixedVectors τ J.subgroup) := hτ.2 J.openSubgroup
  let ι : (fixedVectors π J.subgroup →ₗ[LevelHeckeAlgebra ℂ J.subgroup]
      fixedVectors τ J.subgroup) →ₗ[ℂ]
      (fixedVectors π J.subgroup →ₗ[ℂ] fixedVectors τ J.subgroup) :=
    { toFun := fun f => f.restrictScalars ℂ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective ι fun f g h => LinearMap.ext fun x => LinearMap.congr_fun h x

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y] {σY : Representation ℂ G Y}
  {T : Type*} {N : T → Type*} [∀ t, AddCommGroup (N t)] [∀ t, Module ℂ (N t)]
  {σN : ∀ t, Representation ℂ G (N t)}

/-- **Hecke multiplicity in a locally finite direct sum.** Let `Y` be decomposed into
irreducible admissible representations `N t` by inclusions intertwining the group actions, and
let `π` be irreducible admissible with `π^J ≠ 0`. If the set `S` of summands equivalent to `π`
is finite, then `dim Hom_{H(J)}(π^J, Y^J) = |S|`. -/
theorem finrank_heckeHom_fixedVectors_eq_card (d : LocallyFiniteDecomposition ℂ Y N)
    (hi : ∀ t g, d.inclusion t ∘ₗ σN t g = σY g ∘ₗ d.inclusion t)
    (hπ : IsAdmissible π) (hπi : π.IsIrreducible) (hJ : fixedVectors π J.subgroup ≠ ⊥)
    (hN : ∀ t, IsAdmissible (σN t)) (hNi : ∀ t, (σN t).IsIrreducible)
    (S : Finset T) (hS : ∀ t, t ∈ S ↔ Nonempty (π.Equiv (σN t))) :
    Module.finrank ℂ (fixedVectors π J.subgroup →ₗ[LevelHeckeAlgebra ℂ J.subgroup]
      fixedVectors σY J.subgroup) = S.card := by
  classical
  have hdim := fun t => fixedVectorsHeckeHomDimension J π (σN t) hπ (hN t) hπi (hNi t) hJ
  have hfin : ∀ t, Module.Finite ℂ (fixedVectors π J.subgroup →ₗ[LevelHeckeAlgebra ℂ J.subgroup]
      fixedVectors (σN t) J.subgroup) := fun t => finite_heckeHom_fixedVectors J π hπ (σN t) (hN t)
  have hzero : ∀ t ∉ S, ∀ f : fixedVectors π J.subgroup →ₗ[LevelHeckeAlgebra ℂ J.subgroup]
      fixedVectors (σN t) J.subgroup, f = 0 := by
    intro t ht f
    have h0 := (hdim t).2 fun h => ht ((hS t).2 h)
    have : Subsingleton (fixedVectors π J.subgroup →ₗ[LevelHeckeAlgebra ℂ J.subgroup]
        fixedVectors (σN t) J.subgroup) := Module.finrank_zero_iff.mp h0
    exact Subsingleton.elim _ _
  let e := (d.toFixedVectors hi J.subgroup).homEquivPi (k := ℂ)
    (M := fixedVectors π J.subgroup) S hzero
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.card_eq_sum_ones, ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun t _ => (hdim t).1 ((hS t).1 t.2)

end Count

end Langlands.Shimura.LevelHecke
