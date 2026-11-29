import Langlands.Global.AdelicLocalFinitenessStatement
import Langlands.Global.AdelicOpenIwasawaCompact

/-!
# Restricted product test functions on the adelic points of an affine group

Let `G` be an affine group scheme of finite type over a number field `F`, and let `K` be a
uniformly integral family of subgroups of the local points of `G`, open and compact at every
finite place, such that every adelic point lies in `K` at almost every finite place. The
restricted product of a continuous, compactly supported, plot-smooth function on the
archimedean points, of locally constant compactly supported functions at finitely many finite
places and of the indicator functions of `K` at the other finite places is an adelic test
function (`isAdelicTestFunction_restrictedProduct`).

The supporting results are: a locally constant compactly supported function on a topological
group is fixed by the left and right translations of an open subgroup (`isOpen_biStabilizer`);
at almost every finite place `K` contains every local point at which finitely many generators
of the coordinate ring are integral (`eventually_generatorIntegralPoints_subset`); the adelic
points lying in `K` at every finite place outside a finite set form an open subgroup
(`isOpen_offSubgroup`); and the adelic points with components in compact sets that are
uniformly integral form a compact set (`isCompact_setOf_forall_atPlace_mem`).
See `AdelicRestrictedProductTest.md`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter
open scoped CategoryTheory.MonObj RestrictedProduct Topology

set_option autoImplicit false

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
  Langlands.Automorphic.GroupSchemeFunctions

set_option backward.isDefEq.respectTransparency false

section BiStabilizer

variable {H : Type*} [Group H]

/-- The subgroup of elements whose left and right translations fix a function. -/
def biStabilizer (φ : H → ℂ) : Subgroup H where
  carrier := {k | ∀ g, φ (k * g) = φ g ∧ φ (g * k) = φ g}
  mul_mem' {a b} ha hb g :=
    ⟨by rw [mul_assoc, (ha _).1, (hb _).1], by rw [← mul_assoc, (hb _).2, (ha _).2]⟩
  one_mem' g := by simp
  inv_mem' {a} ha g := by
    refine ⟨?_, ?_⟩
    · have h := (ha (a⁻¹ * g)).1
      rw [mul_inv_cancel_left] at h
      exact h.symm
    · have h := (ha (g * a⁻¹)).2
      rw [inv_mul_cancel_right] at h
      exact h.symm

theorem mem_biStabilizer {φ : H → ℂ} {k : H} :
    k ∈ biStabilizer φ ↔ ∀ g, φ (k * g) = φ g ∧ φ (g * k) = φ g := Iff.rfl

variable [TopologicalSpace H] [IsTopologicalGroup H]

/-- A locally constant compactly supported function on a topological group is fixed by the
left and right translations of an open subgroup. -/
theorem isOpen_biStabilizer {φ : H → ℂ} (hφ : IsLocallyConstant φ)
    (hc : HasCompactSupport φ) : IsOpen (biStabilizer φ : Set H) := by
  let W : Set (H × H) := {p | φ (p.1 * p.2) = φ p.2 ∧ φ (p.2 * p.1) = φ p.2}
  have hW : IsOpen W := by
    have h1 : IsLocallyConstant fun p : H × H => (φ (p.1 * p.2), φ p.2) :=
      (hφ.comp_continuous continuous_mul).prodMk (hφ.comp_continuous continuous_snd)
    have h2 : IsLocallyConstant fun p : H × H => (φ (p.2 * p.1), φ p.2) :=
      (hφ.comp_continuous (continuous_snd.mul continuous_fst)).prodMk
        (hφ.comp_continuous continuous_snd)
    exact (h1 {q | q.1 = q.2}).inter (h2 {q | q.1 = q.2})
  have hsub : ({1} : Set H) ×ˢ tsupport φ ⊆ W := by
    rintro ⟨k, g⟩ ⟨hk, -⟩
    rw [Set.mem_singleton_iff] at hk
    subst hk
    exact ⟨by simp, by simp⟩
  obtain ⟨u, v, hu, -, hu1, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hc.isCompact hW hsub
  have h1u : (1 : H) ∈ u := hu1 rfl
  have hV : u ∩ u⁻¹ ⊆ (biStabilizer φ : Set H) := by
    rintro k ⟨hk, hk'⟩ g
    rw [Set.mem_inv] at hk'
    constructor
    · by_cases hg : g ∈ tsupport φ
      · exact (huv (Set.mk_mem_prod hk (hv hg))).1
      · by_cases hkg : k * g ∈ tsupport φ
        · have h := (huv (Set.mk_mem_prod hk' (hv hkg))).1
          simp only [inv_mul_cancel_left] at h
          exact h.symm
        · rw [image_eq_zero_of_notMem_tsupport hg, image_eq_zero_of_notMem_tsupport hkg]
    · by_cases hg : g ∈ tsupport φ
      · exact (huv (Set.mk_mem_prod hk (hv hg))).2
      · by_cases hkg : g * k ∈ tsupport φ
        · have h := (huv (Set.mk_mem_prod hk' (hv hkg))).2
          simp only [mul_inv_cancel_right] at h
          exact h.symm
        · rw [image_eq_zero_of_notMem_tsupport hg, image_eq_zero_of_notMem_tsupport hkg]
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset ?_ hV)
  exact (hu.inter hu.inv).mem_nhds ⟨h1u, by simpa using h1u⟩

end BiStabilizer

variable (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left]

omit [NumberField F] in
/-- Regular-function evaluation at a point is a homomorphism of algebras over the base
field. -/
theorem affinePointEvaluation_algebraMap (A : CommAlgCat.{u} (CommRingCat.of F))
    (x : G.affinePoints A) (c : F) :
    G.affinePointEvaluation A x (algebraMap F (AffineCoordinateRing F G.X) c) =
      algebraMap F A c := by
  rw [← G.affineSchemePointEquiv_evaluation]
  exact (affineSchemePointEquiv F G.X A x).toAlgHom.commutes c

/-- A family of local points is adelic as soon as finitely many algebra generators of the
coordinate ring take integral values at almost every finite place. -/
theorem isAdelicFamily_of_generators {m : ℕ} (a : Fin m → AffineCoordinateRing F G.X)
    (ha : Algebra.adjoin F (Set.range a) = ⊤) (x : ∀ i, PlaceGroupPoints F G i)
    (hx : ∀ j, ∀ᶠ v : FinitePlace F in cofinite,
      G.affinePointEvaluation (placeCompletion F (.inr v)) (x (.inr v)) (a j) ∈
        v.adicCompletionIntegers F) :
    IsAdelicFamily F G x := by
  have key : ∀ r : AffineCoordinateRing F G.X, r ∈ Algebra.adjoin F (Set.range a) →
      ∀ᶠ v : FinitePlace F in cofinite,
        G.affinePointEvaluation (placeCompletion F (.inr v)) (x (.inr v)) r ∈
          v.adicCompletionIntegers F := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem r hr =>
      obtain ⟨j, rfl⟩ := hr
      exact hx j
    | algebraMap c =>
      refine (eventually_atPlace_evaluation_mem F G 1
        (algebraMap F (AffineCoordinateRing F G.X) c)).mono fun v hv => ?_
      have e1 := affinePointEvaluation_algebraMap F G (placeCompletion F (.inr v))
        (atPlace F G (.inr v) 1) c
      have e2 := affinePointEvaluation_algebraMap F G (placeCompletion F (.inr v))
        (x (.inr v)) c
      exact e2 ▸ e1 ▸ hv
    | add r s _ _ hr hs =>
      filter_upwards [hr, hs] with v h1 h2
      rw [map_add]
      exact add_mem h1 h2
    | mul r s _ _ hr hs =>
      filter_upwards [hr, hs] with v h1 h2
      rw [map_mul]
      exact mul_mem h1 h2
  exact fun r => key r (ha ▸ Algebra.mem_top)

/-- The local points at a finite place at which the given regular functions take integral
values. -/
def generatorIntegralPoints {m : ℕ} (a : Fin m → AffineCoordinateRing F G.X)
    (v : FinitePlace F) :
    Set (PlaceGroupPoints F G (.inr v)) :=
  {y | ∀ j, G.affinePointEvaluation (placeCompletion F (.inr v)) y (a j) ∈
    v.adicCompletionIntegers F}

/-- If every adelic point lies in `U v` at almost every finite place `v`, then at almost
every finite place `U v` contains all local points at which a finite generating family of the
coordinate ring is integral. -/
theorem eventually_generatorIntegralPoints_subset {m : ℕ}
    (a : Fin m → AffineCoordinateRing F G.X)
    (ha : Algebra.adjoin F (Set.range a) = ⊤)
    (U : ∀ v : FinitePlace F, Set (PlaceGroupPoints F G (.inr v)))
    (hU : ∀ x : AdelicGroupPoints F G, ∀ᶠ v : FinitePlace F in cofinite,
      atPlace F G (.inr v) x ∈ U v) :
    ∀ᶠ v : FinitePlace F in cofinite, generatorIntegralPoints F G a v ⊆ U v := by
  by_contra hcon
  rw [Filter.eventually_cofinite] at hcon
  have hex : ∀ v : FinitePlace F, ∃ y : PlaceGroupPoints F G (.inr v),
      (¬ generatorIntegralPoints F G a v ⊆ U v →
        y ∈ generatorIntegralPoints F G a v ∧ y ∉ U v) ∧
      (generatorIntegralPoints F G a v ⊆ U v → y = 1) := by
    intro v
    by_cases h : generatorIntegralPoints F G a v ⊆ U v
    · exact ⟨1, fun h' => absurd h h', fun _ => rfl⟩
    · obtain ⟨y, hy1, hy2⟩ := Set.not_subset.mp h
      exact ⟨y, fun _ => ⟨hy1, hy2⟩, fun h' => absurd h' h⟩
  choose y hy1 hy2 using hex
  let x : ∀ i, PlaceGroupPoints F G i := fun i =>
    match i with
    | .inl _ => 1
    | .inr v => y v
  have hx : IsAdelicFamily F G x := by
    refine isAdelicFamily_of_generators F G a ha x fun j => ?_
    filter_upwards [eventually_atPlace_evaluation_mem F G 1 (a j)] with v hv
    by_cases h : generatorIntegralPoints F G a v ⊆ U v
    · change G.affinePointEvaluation (placeCompletion F (.inr v)) (y v) (a j) ∈ _
      rw [hy2 v h]
      rwa [map_one] at hv
    · exact (hy1 v h).1 j
  have hfin := hU (glue F G x hx)
  rw [Filter.eventually_cofinite] at hfin
  refine hcon (hfin.subset fun v hv => ?_)
  rw [Set.mem_ofPred_eq, atPlace_glue]
  exact (hy1 v hv).2

/-- The adelic points whose components at the finite places outside `S` lie in the given
local subgroups. -/
def offSubgroup (S : Finset (FinitePlace F))
    (U : ∀ p : FinitePlace F, Subgroup (PlaceGroupPoints F G (.inr p))) :
    Subgroup (AdelicGroupPoints F G) where
  carrier := {y | ∀ p ∉ S, atPlace F G (.inr p) y ∈ U p}
  mul_mem' hx hy p hp := by
    rw [map_mul]
    exact mul_mem (hx p hp) (hy p hp)
  one_mem' p _ := by
    rw [map_one]
    exact one_mem _
  inv_mem' hx p hp := by
    rw [map_inv]
    exact inv_mem (hx p hp)

omit [IsAffine G.X.left] in
theorem coe_offSubgroup (S : Finset (FinitePlace F))
    (U : ∀ p : FinitePlace F, Subgroup (PlaceGroupPoints F G (.inr p))) :
    (offSubgroup F G S U : Set (AdelicGroupPoints F G)) =
      {y | ∀ p ∉ S, atPlace F G (.inr p) y ∈ U p} := rfl

/-- If the local subgroups `U p` are open and contain the component of every adelic point at
almost every finite place, then the adelic points lying in `U p` at every finite place
outside a finite set form an open subgroup. -/
theorem isOpen_offSubgroup [LocallyOfFiniteType G.X.hom] (S : Finset (FinitePlace F))
    (U : ∀ p : FinitePlace F, Subgroup (PlaceGroupPoints F G (.inr p)))
    (hU : ∀ x : AdelicGroupPoints F G, ∀ᶠ p : FinitePlace F in cofinite,
      atPlace F G (.inr p) x ∈ U p)
    (hopen : ∀ p, IsOpen (U p : Set (PlaceGroupPoints F G (.inr p)))) :
    IsOpen (offSubgroup F G S U : Set (AdelicGroupPoints F G)) := by
  obtain ⟨m, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType F (AffineCoordinateRing F G.X))
  let a : Fin m → AffineCoordinateRing F G.X := fun j => f (MvPolynomial.X j)
  have ha : Algebra.adjoin F (Set.range a) = ⊤ := by
    have h : Set.range a = f '' Set.range MvPolynomial.X := (Set.range_comp f _)
    rw [h, Algebra.adjoin_image, MvPolynomial.adjoin_range_X, Algebra.map_top]
    exact (AlgHom.range_eq_top f).mpr hf
  have h1 := eventually_generatorIntegralPoints_subset F G a ha (fun v => (U v : Set _)) hU
  have h2 : ∀ᶠ v : FinitePlace F in cofinite, ∀ j,
      (G.affinePointEvaluation (CommAlgCat.of F (AdeleRing (𝓞 F) F)) 1 (a j)).2 v ∈
        v.adicCompletionIntegers F :=
    eventually_all.mpr fun j =>
      (G.affinePointEvaluation (CommAlgCat.of F (AdeleRing (𝓞 F) F)) 1 (a j)).2.2
  have h12 := h1.and h2
  rw [Filter.eventually_cofinite] at h12
  set T : Set (FinitePlace F) := {v |
    ¬ (generatorIntegralPoints F G a v ⊆ (U v : Set _) ∧ ∀ j,
      (G.affinePointEvaluation (CommAlgCat.of F (AdeleRing (𝓞 F) F)) 1 (a j)).2 v ∈
        v.adicCompletionIntegers F)} with hT
  let N : Set (AdelicGroupPoints F G) :=
    (⋂ j, {y | ∀ v, v ∉ T →
      (G.affinePointEvaluation (CommAlgCat.of F (AdeleRing (𝓞 F) F)) y (a j)).2 v ∈
        v.adicCompletionIntegers F}) ∩
    ⋂ v ∈ T, atPlace F G (.inr v) ⁻¹' (U v : Set _)
  have hNopen : IsOpen N := by
    refine (isOpen_iInter_of_finite fun j => ?_).inter
      (h12.isOpen_biInter fun v _ => (hopen v).preimage (atPlace F G (.inr v)).continuous_toFun)
    have hc : Continuous fun y : AdelicGroupPoints F G =>
        (G.affinePointEvaluation (CommAlgCat.of F (AdeleRing (𝓞 F) F)) y (a j)).2 :=
      continuous_snd.comp
        (G.continuous_affinePointEvaluation (CommAlgCat.of F (AdeleRing (𝓞 F) F)) (a j))
    exact (RestrictedProduct.isOpen_forall_imp_mem
      (fun v : FinitePlace F => Valued.isOpen_valuationSubring _) (p := fun v => v ∉ T)).preimage hc
  have h1N : (1 : AdelicGroupPoints F G) ∈ N := by
    refine ⟨Set.mem_iInter.mpr fun j v hv => ?_, Set.mem_iInter₂.mpr fun v _ => ?_⟩
    · exact (not_not.mp hv).2 j
    · change atPlace F G (.inr v) 1 ∈ U v
      rw [map_one]
      exact one_mem _
  have hsub : N ⊆ (offSubgroup F G S U : Set (AdelicGroupPoints F G)) := by
    rintro y ⟨hy1, hy2⟩ p -
    by_cases hp : p ∈ T
    · exact Set.mem_iInter₂.mp hy2 p hp
    · refine (not_not.mp hp).1 fun j => ?_
      rw [atPlace_evaluation, adeleProjection_inr]
      exact Set.mem_iInter.mp hy1 j p hp
  exact Subgroup.isOpen_of_mem_nhds _ (g := 1)
    (Filter.mem_of_superset (hNopen.mem_nhds h1N) hsub)

section Compact

/-- The adelic point glued from local points in sets on which every regular function is
integral at almost every finite place depends continuously on the local points. -/
theorem continuous_glue_subtype (C : ∀ i, Set (PlaceGroupPoints F G i))
    (hC : ∀ a : Γ(G.X.left, ⊤), ∀ᶠ v : FinitePlace F in cofinite, ∀ k ∈ C (.inr v),
      G.affinePointEvaluation (placeCompletion F (.inr v)) k a ∈ v.adicCompletionIntegers F) :
    Continuous fun k : ∀ i, C i =>
      glue F G (fun i => k i) (fun a => (hC a).mono fun v hv => hv _ (k (.inr v)).property) := by
  have hfam (k : ∀ i, C i) : IsAdelicFamily F G (fun i => k i) :=
    fun a => (hC a).mono fun v hv => hv _ (k (.inr v)).property
  refine (G.continuous_affinePoints_iff _ _).mpr fun a => ?_
  set g : (∀ i, C i) → AdeleRing (𝓞 F) F := fun k =>
    G.affinePointEvaluation (CommAlgCat.of F (AdeleRing (𝓞 F) F))
      (glue F G (fun i => k i) (hfam k)) a with hg
  have hloc (i : Place F) :
      Continuous fun k : ∀ i, C i => adeleProjection F i (g k) := by
    have hgi : (fun k : ∀ i, C i => adeleProjection F i (g k)) = fun k =>
        G.affinePointEvaluation (placeCompletion F i) (k i : PlaceGroupPoints F G i) a :=
      funext fun k => glue_evaluation F G (fun i => k i) (hfam k) a i
    rw [hgi]
    exact (G.continuous_affinePointEvaluation (placeCompletion F i) a).comp
      (continuous_subtype_val.comp (continuous_apply i))
  have hfst : Continuous fun k => (g k).1 :=
    continuous_pi fun w => hloc (.inl w)
  obtain ⟨S, hS, hSK⟩ : ∃ S : Set (FinitePlace F), cofinite ≤ 𝓟 S ∧
      ∀ v ∈ S, ∀ k ∈ C (.inr v),
        G.affinePointEvaluation (placeCompletion F (.inr v)) k a ∈
          v.adicCompletionIntegers F :=
    ⟨_, le_principal_iff.mpr (hC a), fun _ hv => hv⟩
  let h : (∀ i, C i) →
      Πʳ v : FinitePlace F, [v.adicCompletion F, v.adicCompletionIntegers F]_[𝓟 S] :=
    fun k => ⟨fun v => (g k).2 v, eventually_principal.mpr fun v hv => by
      have := glue_evaluation F G (fun i => k i) (hfam k) a (.inr v)
      rw [adeleProjection_inr] at this
      change (g k).2 v ∈ _
      rw [hg, this]
      exact hSK v hv _ (k (.inr v)).property⟩
  have hh : Continuous h :=
    RestrictedProduct.continuous_rng_of_principal_iff_forall.mpr fun v => hloc (.inr v)
  have hsnd : Continuous fun k => (g k).2 :=
    (RestrictedProduct.continuous_inclusion hS).comp hh
  exact hfst.prodMk hsnd

/-- The adelic points whose local components lie in compact sets on which every regular
function is integral at almost every finite place form a compact set. -/
theorem isCompact_setOf_forall_atPlace_mem (C : ∀ i, Set (PlaceGroupPoints F G i))
    (hC : ∀ a : Γ(G.X.left, ⊤), ∀ᶠ v : FinitePlace F in cofinite, ∀ k ∈ C (.inr v),
      G.affinePointEvaluation (placeCompletion F (.inr v)) k a ∈ v.adicCompletionIntegers F)
    (hcpt : ∀ i, IsCompact (C i)) :
    IsCompact {y : AdelicGroupPoints F G | ∀ i, atPlace F G i y ∈ C i} := by
  have : ∀ i, CompactSpace (C i) := fun i => isCompact_iff_compactSpace.mp (hcpt i)
  have h := isCompact_range (continuous_glue_subtype F G C hC)
  convert h using 1
  ext y
  constructor
  · intro hy
    exact ⟨fun i => ⟨atPlace F G i y, hy i⟩, ext_atPlace F G fun i => atPlace_glue F G _ _ i⟩
  · rintro ⟨k, rfl⟩ i
    rw [atPlace_glue]
    exact (k i).2

end Compact

section Main

variable [LocallyOfFiniteType G.X.hom]

/-- **Restricted product tests are adelic test functions.** Let `K` be a uniformly integral
family of subgroups of the local points of `G`, open and compact at every finite place, such
that every adelic point lies in `K` at almost every finite place. Let `φInf` be a continuous,
compactly supported, plot-smooth function on the archimedean points and let `φ p` be locally
constant compactly supported functions at the places `p` of a finite set `S`. Then the function
equal to `φInf(x_∞) ∏_{p ∈ S} φ p (x_p)` at the points `x` with `x_p ∈ K p` for every finite
`p ∉ S`, and to `0` elsewhere, is an adelic test function. -/
theorem isAdelicTestFunction_restrictedProduct
    (K : ∀ i : Place F, Subgroup (PlaceGroupPoints F G i))
    (hint : IsUniformlyIntegral F G K)
    (hae : ∀ x : AdelicGroupPoints F G, ∀ᶠ p : FinitePlace F in cofinite,
      atPlace F G (.inr p) x ∈ K (.inr p))
    (hopen : ∀ p : FinitePlace F, IsOpen (K (.inr p) : Set (PlaceGroupPoints F G (.inr p))))
    (hcpt : ∀ p : FinitePlace F, IsCompact (K (.inr p) : Set (PlaceGroupPoints F G (.inr p))))
    (S : Finset (FinitePlace F))
    (φInf : InfiniteAdelicGroupPoints F G → ℂ) (hcont : Continuous φInf)
    (hsupp : HasCompactSupport φInf) (hsmooth : φInf ∈ InfinitePlotSmoothFunctions F G)
    (φ : ∀ p : FinitePlace F, PlaceGroupPoints F G (.inr p) → ℂ)
    (hφ : ∀ p ∈ S, IsLocallyConstant (φ p) ∧ HasCompactSupport (φ p)) :
    IsAdelicTestFunction F G
      ({y : AdelicGroupPoints F G | ∀ p ∉ S, atPlace F G (.inr p) y ∈ K (.inr p)}.indicator
        fun y => φInf (infinite F G y) * ∏ p ∈ S, φ p (atPlace F G (.inr p) y)) := by
  let Ω : Subgroup (AdelicGroupPoints F G) := offSubgroup F G S fun p => K (.inr p)
  let ψ : AdelicGroupPoints F G → ℂ := fun y =>
    φInf (infinite F G y) * ∏ p ∈ S, φ p (atPlace F G (.inr p) y)
  change IsAdelicTestFunction F G ((Ω : Set (AdelicGroupPoints F G)).indicator ψ)
  have hΩopen : IsOpen (Ω : Set (AdelicGroupPoints F G)) :=
    isOpen_offSubgroup F G S _ hae hopen
  have hΩclosed : IsClosed (Ω : Set (AdelicGroupPoints F G)) := Ω.isClosed_of_isOpen hΩopen
  have hψcont : Continuous ψ :=
    (hcont.comp (infinite F G).continuous_toFun).mul
      (continuous_finsetProd _ fun p hp =>
        (hφ p hp).1.continuous.comp (atPlace F G (.inr p)).continuous_toFun)
  -- an open set of adelic points; its elements with trivial infinite part fix the function
  -- by translation on both sides
  let M : Set (AdelicGroupPoints F G) :=
    (Ω : Set (AdelicGroupPoints F G)) ∩
      ⋂ p ∈ S, atPlace F G (.inr p) ⁻¹' (biStabilizer (φ p) : Set _)
  have hMopen : IsOpen M :=
    hΩopen.inter (isOpen_biInter_finset fun p hp =>
      (isOpen_biStabilizer (hφ p hp).1 (hφ p hp).2).preimage
        (atPlace F G (.inr p)).continuous_toFun)
  have hinv : ∀ m ∈ M, infinite F G m = 1 → ∀ g : AdelicGroupPoints F G,
      (Ω : Set (AdelicGroupPoints F G)).indicator ψ (m * g) =
          (Ω : Set (AdelicGroupPoints F G)).indicator ψ g ∧
        (Ω : Set (AdelicGroupPoints F G)).indicator ψ (g * m) =
          (Ω : Set (AdelicGroupPoints F G)).indicator ψ g := by
    intro m hm hm1 g
    have hmΩ : m ∈ Ω := hm.1
    have hmS : ∀ p ∈ S, atPlace F G (.inr p) m ∈ biStabilizer (φ p) :=
      fun p hp => Set.mem_iInter₂.mp hm.2 p hp
    have h1 : ψ (m * g) = ψ g := by
      change φInf (infinite F G (m * g)) * ∏ p ∈ S, φ p (atPlace F G (.inr p) (m * g)) =
        φInf (infinite F G g) * ∏ p ∈ S, φ p (atPlace F G (.inr p) g)
      rw [map_mul, hm1, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [map_mul]
      exact (hmS p hp _).1
    have h2 : ψ (g * m) = ψ g := by
      change φInf (infinite F G (g * m)) * ∏ p ∈ S, φ p (atPlace F G (.inr p) (g * m)) =
        φInf (infinite F G g) * ∏ p ∈ S, φ p (atPlace F G (.inr p) g)
      rw [map_mul, hm1, mul_one]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [map_mul]
      exact (hmS p hp _).2
    constructor
    · by_cases hg : g ∈ Ω
      · rw [Set.indicator_of_mem (show m * g ∈ (Ω : Set _) from Ω.mul_mem hmΩ hg),
          Set.indicator_of_mem (show g ∈ (Ω : Set _) from hg), h1]
      · rw [Set.indicator_of_notMem (show m * g ∉ (Ω : Set _) from
            fun h => hg ((Ω.mul_mem_cancel_left hmΩ).mp h)),
          Set.indicator_of_notMem (show g ∉ (Ω : Set _) from hg)]
    · by_cases hg : g ∈ Ω
      · rw [Set.indicator_of_mem (show g * m ∈ (Ω : Set _) from Ω.mul_mem hg hmΩ),
          Set.indicator_of_mem (show g ∈ (Ω : Set _) from hg), h2]
      · rw [Set.indicator_of_notMem (show g * m ∉ (Ω : Set _) from
            fun h => hg ((Ω.mul_mem_cancel_right hmΩ).mp h)),
          Set.indicator_of_notMem (show g ∉ (Ω : Set _) from hg)]
  have hMone : (1 : AdelicGroupPoints F G) ∈ M := by
    refine ⟨Ω.one_mem, Set.mem_iInter₂.mpr fun p _ => ?_⟩
    change atPlace F G (.inr p) 1 ∈ biStabilizer (φ p)
    rw [map_one]
    exact one_mem _
  -- the full bi-stabilizer of the function in the finite adelic points; it contains the
  -- preimage of `M`
  let L : Subgroup (FiniteAdelicGroupPoints F G) :=
    { carrier := {l | ∀ g : AdelicGroupPoints F G,
        (Ω : Set (AdelicGroupPoints F G)).indicator ψ (ofFinite F G l * g) =
            (Ω : Set (AdelicGroupPoints F G)).indicator ψ g ∧
          (Ω : Set (AdelicGroupPoints F G)).indicator ψ (g * ofFinite F G l) =
            (Ω : Set (AdelicGroupPoints F G)).indicator ψ g}
      mul_mem' := fun {a b} ha hb g => by
        rw [map_mul]
        exact ⟨by rw [mul_assoc, (ha _).1, (hb _).1], by rw [← mul_assoc, (hb _).2, (ha _).2]⟩
      one_mem' := fun g => by
        rw [map_one, one_mul, mul_one]
        exact ⟨rfl, rfl⟩
      inv_mem' := fun {a} ha g => by
        rw [map_inv]
        refine ⟨?_, ?_⟩
        · have h := (ha ((ofFinite F G a)⁻¹ * g)).1
          rw [mul_inv_cancel_left] at h
          exact h.symm
        · have h := (ha (g * (ofFinite F G a)⁻¹)).2
          rw [inv_mul_cancel_right] at h
          exact h.symm }
  have hLopen : IsOpen (L : Set (FiniteAdelicGroupPoints F G)) := by
    refine Subgroup.isOpen_of_mem_nhds L (g := 1) (Filter.mem_of_superset
      ((hMopen.preimage (ofFinite F G).continuous_toFun).mem_nhds ?_) ?_)
    · change ofFinite F G 1 ∈ M
      rw [map_one]
      exact hMone
    · intro l hl
      exact hinv _ hl (infinite_ofFinite F G l)
  have hfin : ∀ (p : FinitePlace F) (a : InfiniteAdelicGroupPoints F G)
      (b : FiniteAdelicGroupPoints F G),
      atPlace F G (.inr p) (pair F G a b) = atPlace F G (.inr p) (pair F G 1 b) := by
    intro p a b
    change atFinitePlace F G p _ = atFinitePlace F G p _
    rw [atFinitePlace_eq_finite, atFinitePlace_eq_finite, finite_pair, finite_pair]
  refine ⟨⟨(IsClopen.continuous_indicator ⟨hΩclosed, hΩopen⟩ hψcont), ?_, L, hLopen,
    fun l hl g => (hl g).2⟩, ?_, L, hLopen, fun l hl g => (hl g).1⟩
  · -- the archimedean slices are constant multiples of `φInf`
    intro b
    have heq : functionInfiniteSlice F G ((Ω : Set (AdelicGroupPoints F G)).indicator ψ) b =
        ((Ω : Set (AdelicGroupPoints F G)).indicator
          (fun y => ∏ p ∈ S, φ p (atPlace F G (.inr p) y)) (pair F G 1 b)) • φInf := by
      funext a
      change (Ω : Set (AdelicGroupPoints F G)).indicator ψ (pair F G a b) = _ * φInf a
      have hmem : pair F G a b ∈ (Ω : Set (AdelicGroupPoints F G)) ↔
          pair F G 1 b ∈ (Ω : Set (AdelicGroupPoints F G)) :=
        forall₂_congr fun p _ => by rw [hfin p a b]
      by_cases h : pair F G 1 b ∈ (Ω : Set (AdelicGroupPoints F G))
      · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h]
        change φInf (infinite F G (pair F G a b)) *
          ∏ p ∈ S, φ p (atPlace F G (.inr p) (pair F G a b)) = _
        rw [infinite_pair, mul_comm]
        congr 1
        exact Finset.prod_congr rfl fun p _ => by rw [hfin p a b]
      · rw [Set.indicator_of_notMem (fun h' => h (hmem.mp h')), Set.indicator_of_notMem h,
          zero_mul]
    rw [heq]
    exact Submodule.smul_mem _ _ hsmooth
  · -- compact support
    classical
    let C : ∀ i, Set (PlaceGroupPoints F G i) := fun i =>
      match i with
      | .inl w => InfiniteAdelicGroupPoints.atPlace F G w '' tsupport φInf
      | .inr p => if p ∈ S then tsupport (φ p) else (K (.inr p) : Set _)
    have hCint : ∀ a : Γ(G.X.left, ⊤), ∀ᶠ v : FinitePlace F in cofinite, ∀ k ∈ C (.inr v),
        G.affinePointEvaluation (placeCompletion F (.inr v)) k a ∈
          v.adicCompletionIntegers F := by
      intro a
      filter_upwards [hint a, S.eventually_cofinite_notMem] with v hv hvS k hk
      have hk' : k ∈ (if v ∈ S then tsupport (φ v) else (K (.inr v) : Set _)) := hk
      simp only [hvS, ↓reduceIte] at hk'
      exact hv k hk'
    have hCcpt : ∀ i, IsCompact (C i) := by
      rintro (w | p)
      · exact hsupp.isCompact.image (InfiniteAdelicGroupPoints.atPlace F G w).continuous_toFun
      · change IsCompact (if p ∈ S then tsupport (φ p) else (K (.inr p) : Set _))
        split_ifs with hp
        · exact (hφ p hp).2
        · exact hcpt p
    refine HasCompactSupport.intro (isCompact_setOf_forall_atPlace_mem F G C hCint hCcpt)
      fun x hx => ?_
    by_contra hne
    have hxΩ : x ∈ (Ω : Set (AdelicGroupPoints F G)) := Set.mem_of_indicator_ne_zero hne
    rw [Set.indicator_of_mem hxΩ] at hne
    have hne' : φInf (infinite F G x) * ∏ p ∈ S, φ p (atPlace F G (.inr p) x) ≠ 0 := hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hne'
    rw [Finset.prod_ne_zero_iff] at h2
    refine hx ?_
    rintro (w | p)
    · exact ⟨infinite F G x, subset_tsupport _ h1,
        (atInfinitePlace_eq_atPlace_infinite F G w x).symm⟩
    · change atPlace F G (.inr p) x ∈ (if p ∈ S then tsupport (φ p) else (K (.inr p) : Set _))
      split_ifs with hp
      · exact subset_tsupport _ (h2 p hp)
      · exact hxΩ p hp

end Main

end Langlands.Global.AdelicGroupPoints
