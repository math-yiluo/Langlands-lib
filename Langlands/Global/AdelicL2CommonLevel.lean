import Langlands.Representation.Unitary.CommutingFixedVector
import Langlands.Global.AdelicCanonicalL2Smoothing
import Langlands.Global.AdelicLocalInclusion
import Langlands.Global.CoordinateCompactAssembly
import Langlands.Global.FiniteAdelicGroupCompactOpen
import Langlands.Global.AdelicOpenIwasawaCompact

/-! # A common finite level from local levels in `L²([G])`

Let `G` be a connected reductive group over a number field `F` and `𝒯` a set of irreducible closed
invariant subspaces of `L²([G])` for the right regular representation `R` of `G(𝔸)`. Let `Ω` be a
finite set of finite places with an open subgroup `U_v ≤ G(F_v)` for each `v ∈ Ω`. Suppose that for
every `T ∈ 𝒯`, every finite place `v` and every compact subgroup `H ≤ G(F_v)`, contained in `U_v`
when `v ∈ Ω`, the subspace `T` has a nonzero vector fixed by `H` (inserted at `v`). Then there is
one open subgroup `L ≤ G(𝔸_f)` such that every `T ∈ 𝒯` has a nonzero vector fixed by `L`
(`exists_commonLevel`).

The subgroup `L` consists of the finite adelic points whose component at every finite place `v`
lies in the image `K_v` of a fixed compact open subgroup `C ≤ G(𝔸_f)`, and in `U_v` when `v ∈ Ω`.
For a member `T`, a nonzero vector fixed by some open subgroup `W_T ≤ G(𝔸_f)` exists by density
of finite-level vectors. By compactness, the points of the level whose components at a finite set
`S` of finite places are trivial lie in `W_T`. The places of `S` are then removed one at a time:
the points with trivial component at `v` commute with the points supported at `v`, the two kinds
together generate `G(𝔸)`, and `T` is irreducible, so a vector fixed by the points of the level
trivial at `v` and a vector fixed by `K_v` give a nonzero vector fixed by both
(`Langlands.Analysis.exists_fixed_of_commuting`). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
open CoordinateCompactAssembly

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left]

namespace AdelicGroupPoints

/-- The archimedean components of an included finite adelic point are trivial. -/
theorem atPlace_inl_ofFinite (b : FiniteAdelicGroupPoints F G) (w : InfinitePlace F) :
    atPlace F G (.inl w) (ofFinite F G b) = 1 := by
  change atInfinitePlace F G w (ofFinite F G b) = 1
  rw [atInfinitePlace_eq_atPlace_infinite, infinite_ofFinite, map_one]

/-- An adelic point with trivial archimedean components is the inclusion of its finite part. -/
theorem ofFinite_finite_of_atPlace_inl {g : AdelicGroupPoints F G}
    (hg : ∀ w : InfinitePlace F, atPlace F G (.inl w) g = 1) : ofFinite F G (finite F G g) = g := by
  apply ext_atPlace F G
  rintro (w | v)
  · rw [atPlace_inl_ofFinite, hg w]
  · change atFinitePlace F G v _ = atFinitePlace F G v g
    rw [atFinitePlace_eq_finite, atFinitePlace_eq_finite, finite_ofFinite]

/-- The component at a finite place `v` of an included finite adelic point, evaluated on a
regular function, is the `v`-component of the finite adelic value. -/
theorem evaluation_atPlace_ofFinite (b : FiniteAdelicGroupPoints F G) (v : FinitePlace F)
    (a : Γ(G.X.left, ⊤)) :
    G.affinePointEvaluation (placeCompletion F (.inr v)) (atPlace F G (.inr v) (ofFinite F G b)) a =
      (G.affinePointEvaluation (CommAlgCat.of F (FiniteAdeleRing (𝓞 F) F)) b a) v := by
  change G.affinePointEvaluation (CommAlgCat.of F (FiniteCompletion F v))
    (atFinitePlace F G v (ofFinite F G b)) a = _
  rw [atFinitePlace_eq_finite, finite_ofFinite, G.affinePointEvaluation_map]
  rfl

/-- The image at a finite place `v` of a subgroup of `G(𝔸_f)`. -/
def finiteLocalImage (C : Subgroup (FiniteAdelicGroupPoints F G)) (v : FinitePlace F) :
    Subgroup (PlaceGroupPoints F G (.inr v)) :=
  C.map (((atPlace F G (.inr v)).comp (ofFinite F G) :
    FiniteAdelicGroupPoints F G →ₜ* PlaceGroupPoints F G (.inr v)) :
      FiniteAdelicGroupPoints F G →* PlaceGroupPoints F G (.inr v))

theorem isCompact_finiteLocalImage {C : Subgroup (FiniteAdelicGroupPoints F G)}
    (hC : IsCompact (C : Set (FiniteAdelicGroupPoints F G))) (v : FinitePlace F) :
    IsCompact (finiteLocalImage C v : Set (PlaceGroupPoints F G (.inr v))) :=
  hC.image ((atPlace F G (.inr v)).continuous.comp (ofFinite F G).continuous)

/-- Local subgroups contained in the images of a compact subgroup of `G(𝔸_f)` are uniformly
integral. -/
theorem isUniformlyIntegral_of_le_finiteLocalImage {C : Subgroup (FiniteAdelicGroupPoints F G)}
    (hC : IsCompact (C : Set (FiniteAdelicGroupPoints F G)))
    {K : ∀ i : Place F, Subgroup (PlaceGroupPoints F G i)}
    (hK : ∀ v : FinitePlace F, K (.inr v) ≤ finiteLocalImage C v) :
    IsUniformlyIntegral F G K := by
  classical
  intro a
  let ev : FiniteAdelicGroupPoints F G → FiniteAdeleRing (𝓞 F) F := fun c =>
    G.affinePointEvaluation (CommAlgCat.of F (FiniteAdeleRing (𝓞 F) F)) c a
  have hev : Continuous ev :=
    G.continuous_affinePointEvaluation (CommAlgCat.of F (FiniteAdeleRing (𝓞 F) F)) a
  let N : Finset (FinitePlace F) → Set (FiniteAdelicGroupPoints F G) := fun S =>
    ev ⁻¹' {x | ∀ v, v ∉ S → x.1 v ∈ v.adicCompletionIntegers F}
  have hNo : ∀ S, IsOpen (N S) := fun S =>
    (RestrictedProduct.isOpen_forall_imp_mem
      (fun v => Valued.isOpen_valuationSubring (FiniteCompletion F v))).preimage hev
  have hcover : (C : Set (FiniteAdelicGroupPoints F G)) ⊆ ⋃ S, N S := by
    intro c _
    have hfin := (ev c).2
    rw [eventually_cofinite] at hfin
    refine Set.mem_iUnion.mpr ⟨hfin.toFinset, fun v hv => ?_⟩
    by_contra hbad
    exact hv (hfin.mem_toFinset.mpr hbad)
  have hdir : Directed (· ⊆ ·) N := fun S S' =>
    ⟨S ∪ S', fun c hc v hv => hc v fun h => hv (Finset.mem_union_left _ h),
      fun c hc v hv => hc v fun h => hv (Finset.mem_union_right _ h)⟩
  obtain ⟨S, hS⟩ := hC.elim_directed_cover N hNo hcover hdir
  filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv k hk
  obtain ⟨c, hc, rfl⟩ := hK v hk
  change G.affinePointEvaluation (placeCompletion F (.inr v))
    (atPlace F G (.inr v) (ofFinite F G c)) a ∈ _
  rw [evaluation_atPlace_ofFinite]
  exact hS hc v hv

end AdelicGroupPoints

section CommonLevel

variable [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)

local notation "μ" => RestrictionSplitCentre.canonicalMeasure F G
local notation "R" =>
  RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG

/-- A nonzero irreducible closed invariant subspace of `L²([G])` has a nonzero vector fixed by
some open subgroup of `G(𝔸_f)`. -/
theorem exists_fixed_openSubgroup {T : Submodule ℂ (Lp ℂ 2 μ)}
    (hT : Langlands.Analysis.IsIrreducibleSubrepresentation R T) :
    ∃ W : Subgroup (FiniteAdelicGroupPoints F G), IsOpen (W : Set (FiniteAdelicGroupPoints F G)) ∧
      ∃ x ∈ T, x ≠ 0 ∧ ∀ b ∈ W, R (ofFinite F G b) x = x := by
  obtain ⟨hTc, hT0, hTinv, -⟩ := hT
  obtain ⟨φ, hφT, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT0
  have hcl := mem_closure_finiteLevel hG hTc hTinv hφT
  by_contra hno
  have hsub : {w | w ∈ T ∧ ∃ L : Subgroup (FiniteAdelicGroupPoints F G),
      IsOpen (L : Set (FiniteAdelicGroupPoints F G)) ∧ ∀ l ∈ L, R (ofFinite F G l) w = w} ⊆
      ({0} : Set (Lp ℂ 2 μ)) := by
    rintro w ⟨hwT, L, hL, hw⟩
    by_contra hw0
    exact hno ⟨L, hL, w, hwT, hw0, hw⟩
  have := closure_mono hsub hcl
  rw [closure_singleton] at this
  exact hφ0 this

/-- **A common finite level from local levels.** Let `𝒯` be a set of irreducible closed invariant
subspaces of `L²([G])`, `Ω` a finite set of finite places and `U v` subgroups of `G(F_v)`, open
for `v ∈ Ω`. Suppose that for every `T ∈ 𝒯`, every finite place `v` and every compact subgroup
`H ≤ G(F_v)` with `H ≤ U v` when `v ∈ Ω`, the subspace `T` has a nonzero vector fixed by the
right translations by `H` inserted at `v`. Then some open subgroup `L ≤ G(𝔸_f)` is such that
every `T ∈ 𝒯` has a nonzero vector fixed by the right translations by `L`. -/
theorem exists_commonLevel (𝒯 : Set (Submodule ℂ (Lp ℂ 2 μ)))
    (hirr : ∀ T ∈ 𝒯, Langlands.Analysis.IsIrreducibleSubrepresentation R T)
    (Ω : Finset (FinitePlace F)) (U : ∀ v : FinitePlace F, Subgroup (PlaceGroupPoints F G (.inr v)))
    (hU : ∀ v ∈ Ω, IsOpen (U v : Set (PlaceGroupPoints F G (.inr v))))
    (hloc : ∀ T ∈ 𝒯, ∀ (v : FinitePlace F) (H : Subgroup (PlaceGroupPoints F G (.inr v))),
      IsCompact (H : Set (PlaceGroupPoints F G (.inr v))) → (v ∈ Ω → H ≤ U v) →
        ∃ x ∈ T, x ≠ 0 ∧ ∀ b ∈ H, R (ofPlace F G (.inr v) b) x = x) :
    ∃ L : Subgroup (FiniteAdelicGroupPoints F G), IsOpen (L : Set (FiniteAdelicGroupPoints F G)) ∧
      ∀ T ∈ 𝒯, ∃ x ∈ T, x ≠ 0 ∧ ∀ b ∈ L, R (ofFinite F G b) x = x := by
  classical
  let C := FiniteAdelicGroupPoints.compactOpenSubgroup F G
  have hC : IsCompact (C : Set (FiniteAdelicGroupPoints F G)) :=
    FiniteAdelicGroupPoints.isCompact_compactOpenSubgroup F G
  -- the local subgroups of the level
  let K : ∀ i : Place F, Subgroup (PlaceGroupPoints F G i) := fun i =>
    match i with
    | .inl _ => ⊥
    | .inr v => if v ∈ Ω then finiteLocalImage C.toSubgroup v ⊓ U v
        else finiteLocalImage C.toSubgroup v
  have hKle : ∀ v : FinitePlace F, K (.inr v) ≤ finiteLocalImage C.toSubgroup v := by
    intro v
    by_cases hv : v ∈ Ω
    · simp only [K, hv, ↓reduceIte]
      exact inf_le_left
    · simp only [K, hv, ↓reduceIte]
      exact le_rfl
  have hKU : ∀ v ∈ Ω, K (.inr v) ≤ U v := by
    intro v hv
    simp only [K, hv, ↓reduceIte]
    exact inf_le_right
  have hKc : ∀ i, IsCompact (K i : Set (PlaceGroupPoints F G i)) := by
    rintro (w | v)
    · exact (Set.finite_singleton 1).isCompact
    · by_cases hv : v ∈ Ω
      · simp only [K, hv, ↓reduceIte, Subgroup.coe_inf]
        exact (isCompact_finiteLocalImage hC v).inter_right
          (Subgroup.isClosed_of_isOpen _ (hU v hv))
      · simp only [K, hv, ↓reduceIte]
        exact isCompact_finiteLocalImage hC v
  have hKint : IsUniformlyIntegral F G K := isUniformlyIntegral_of_le_finiteLocalImage hC hKle
  let π : ∀ i : Place F, AdelicGroupPoints F G →* PlaceGroupPoints F G i := fun i =>
    (atPlace F G i : AdelicGroupPoints F G →* PlaceGroupPoints F G i)
  let Lt := coordinateSubgroup π K
  have hLt : IsCompact (Lt : Set (AdelicGroupPoints F G)) :=
    hKint.compactProductLift.isCompact_coordinateSubgroup
      (fun a b h => ext_atPlace F G h) hKc
  have hLt_inl : ∀ g ∈ Lt, ∀ w : InfinitePlace F, atPlace F G (.inl w) g = 1 := fun g hg w =>
    Subgroup.mem_bot.mp (hg (.inl w))
  -- the points of the level with trivial components at the places of `S`
  let A : Finset (FinitePlace F) → Set (AdelicGroupPoints F G) := fun S =>
    {g | g ∈ Lt ∧ ∀ v ∈ S, atPlace F G (.inr v) g = 1}
  -- base step: a finite level contains the points of the level trivial on a finite set
  have hbase : ∀ T ∈ 𝒯, ∃ S : Finset (FinitePlace F),
      ∃ x ∈ T, x ≠ 0 ∧ ∀ g ∈ A S, R g x = x := by
    intro T hT
    obtain ⟨W, hW, x, hxT, hx0, hx⟩ := exists_fixed_openSubgroup hG (hirr T hT)
    let t : Finset (FinitePlace F) → Set (AdelicGroupPoints F G) := fun S =>
      {g | ∀ v ∈ S, atPlace F G (.inr v) g = 1} ∩ (finite F G ⁻¹' (W : Set _))ᶜ
    have htc : ∀ S, IsClosed (t S) := by
      intro S
      refine IsClosed.inter ?_ (hW.preimage (finite F G).continuous).isClosed_compl
      have : {g : AdelicGroupPoints F G | ∀ v ∈ S, atPlace F G (.inr v) g = 1} =
          ⋂ v ∈ S, {g | atPlace F G (.inr v) g = 1} := by
        ext g
        simp
      rw [this]
      exact isClosed_biInter fun v _ =>
        isClosed_eq (atPlace F G (.inr v)).continuous continuous_const
    have hdisj : Disjoint (Lt : Set (AdelicGroupPoints F G)) (⋂ S, t S) := by
      rw [Set.disjoint_left]
      intro g hg hgt
      rw [Set.mem_iInter] at hgt
      have h1 : g = 1 := by
        apply ext_atPlace F G
        rintro (w | v)
        · rw [hLt_inl g hg w, map_one]
        · rw [(hgt {v}).1 v (Finset.mem_singleton_self v), map_one]
      exact (hgt ∅).2 (by show finite F G g ∈ W; rw [h1, map_one]; exact W.one_mem)
    have hdir : Directed (· ⊇ ·) t := fun S S' =>
      ⟨S ∪ S', fun g hg => ⟨fun v hv => hg.1 v (Finset.mem_union_left _ hv), hg.2⟩,
        fun g hg => ⟨fun v hv => hg.1 v (Finset.mem_union_right _ hv), hg.2⟩⟩
    obtain ⟨S, hS⟩ := hLt.elim_directed_family_closed t htc hdisj hdir
    refine ⟨S, x, hxT, hx0, fun g hg => ?_⟩
    have hgW : finite F G g ∈ W := by
      by_contra hn
      exact Set.disjoint_left.mp hS hg.1 ⟨hg.2, hn⟩
    rw [← ofFinite_finite_of_atPlace_inl (hLt_inl g hg.1)]
    exact hx _ hgW
  -- induction step: remove one place
  have hstep : ∀ T ∈ 𝒯, ∀ (S : Finset (FinitePlace F)) (v : FinitePlace F), v ∉ S →
      (∃ x ∈ T, x ≠ 0 ∧ ∀ g ∈ A (insert v S), R g x = x) →
        ∃ x ∈ T, x ≠ 0 ∧ ∀ g ∈ A S, R g x = x := by
    intro T hT S v hvS ⟨x, hxT, hx0, hx⟩
    obtain ⟨y, hyT, hy0, hy⟩ := hloc T hT v (K (.inr v)) (hKc (.inr v)) (hKU v)
    have hofPlace : ∀ b ∈ K (.inr v), ofPlace F G (.inr v) b ∈ Lt := by
      intro b hb i
      by_cases hi : i = .inr v
      · subst hi
        change atPlace F G (.inr v) (ofPlace F G (.inr v) b) ∈ _
        rw [atPlace_ofPlace_same]
        exact hb
      · change atPlace F G i (ofPlace F G (.inr v) b) ∈ _
        rw [atPlace_ofPlace_of_ne F G _ _ hi]
        exact (K i).one_mem
    have hcomm : ∀ a ∈ {g : AdelicGroupPoints F G | atPlace F G (.inr v) g = 1},
        ∀ b ∈ Set.range (ofPlace F G (.inr v)), a * b = b * a := by
      rintro a ha _ ⟨c, rfl⟩
      apply ext_atPlace F G
      intro i
      by_cases hi : i = .inr v
      · subst hi
        simp only [map_mul, atPlace_ofPlace_same, ha.out, one_mul, mul_one]
      · simp only [map_mul, atPlace_ofPlace_of_ne F G _ _ hi, one_mul, mul_one]
    have hsplit : ∀ g : AdelicGroupPoints F G,
        g = (g * (ofPlace F G (.inr v) (atPlace F G (.inr v) g))⁻¹) *
          ofPlace F G (.inr v) (atPlace F G (.inr v) g) := fun g => by group
    have hgen : ∀ g : AdelicGroupPoints F G, ∃ a ∈ {g : AdelicGroupPoints F G |
        atPlace F G (.inr v) g = 1}, ∃ b ∈ Set.range (ofPlace F G (.inr v)), g = a * b := by
      intro g
      refine ⟨_, ?_, _, ⟨_, rfl⟩, hsplit g⟩
      change atPlace F G (.inr v) _ = 1
      rw [map_mul, map_inv, atPlace_ofPlace_same, mul_inv_cancel]
    have hK₁ : A (insert v S) ⊆ {g : AdelicGroupPoints F G | atPlace F G (.inr v) g = 1} :=
      fun g hg => hg.2 v (Finset.mem_insert_self v S)
    have hK₂ : ofPlace F G (.inr v) '' (K (.inr v) : Set _) ⊆ Set.range (ofPlace F G (.inr v)) :=
      Set.image_subset_range _ _
    have hρ := RestrictionSplitCentre.inner_canonicalL2RightAction (hG := hG)
    obtain ⟨z, hzT, hz0, hz₁, hz₂⟩ := Langlands.Analysis.exists_fixed_of_commuting R
      (fun g x y => hρ g x y) hcomm hgen hK₁ hK₂ (hirr T hT) hxT hx0 hx hyT hy0
      (by rintro _ ⟨b, hb, rfl⟩; exact hy b hb)
    refine ⟨z, hzT, hz0, fun g hg => ?_⟩
    have hb : atPlace F G (.inr v) g ∈ K (.inr v) := hg.1 (.inr v)
    have hg₁ : g * (ofPlace F G (.inr v) (atPlace F G (.inr v) g))⁻¹ ∈ A (insert v S) := by
      refine ⟨Lt.mul_mem hg.1 (Lt.inv_mem (hofPlace _ hb)), fun w hw => ?_⟩
      rw [map_mul, map_inv]
      rcases Finset.mem_insert.mp hw with rfl | hwS
      · rw [atPlace_ofPlace_same, mul_inv_cancel]
      · have hne : (.inr w : Place F) ≠ .inr v := fun h =>
          hvS (Sum.inr_injective h ▸ hwS)
        rw [hg.2 w hwS, atPlace_ofPlace_of_ne F G _ _ hne, inv_one, mul_one]
    rw [hsplit g, map_mul, Module.End.mul_apply, hz₂ _ ⟨_, hb, rfl⟩, hz₁ _ hg₁]
  -- descend from a finite set of places to the empty set
  have hall : ∀ T ∈ 𝒯, ∃ x ∈ T, x ≠ 0 ∧ ∀ g ∈ Lt, R g x = x := by
    intro T hT
    obtain ⟨S, hS⟩ := hbase T hT
    have key : ∀ S : Finset (FinitePlace F), (∃ x ∈ T, x ≠ 0 ∧ ∀ g ∈ A S, R g x = x) →
        ∃ x ∈ T, x ≠ 0 ∧ ∀ g ∈ A ∅, R g x = x := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact id
      | insert v S hvS ih => exact fun h => ih (hstep T hT S v hvS h)
    obtain ⟨x, hxT, hx0, hx⟩ := key S hS
    exact ⟨x, hxT, hx0, fun g hg => hx g ⟨hg, fun v hv => absurd hv (Finset.notMem_empty v)⟩⟩
  -- the level
  let L := Lt.comap (ofFinite F G).toMonoidHom
  have hLopen : IsOpen (L : Set (FiniteAdelicGroupPoints F G)) := by
    let N : Set (FiniteAdelicGroupPoints F G) := (C : Set (FiniteAdelicGroupPoints F G)) ∩
      ⋂ v ∈ Ω, (fun b => atPlace F G (.inr v) (ofFinite F G b)) ⁻¹' (U v : Set _)
    have hNo : IsOpen N := C.isOpen.inter (isOpen_biInter_finset fun v hv =>
      (hU v hv).preimage ((atPlace F G (.inr v)).continuous.comp (ofFinite F G).continuous))
    have hN1 : (1 : FiniteAdelicGroupPoints F G) ∈ N := by
      refine ⟨C.one_mem, Set.mem_iInter₂.mpr fun v _ => ?_⟩
      simp only [Set.mem_preimage, map_one]
      exact (U v).one_mem
    have hNL : N ⊆ L := by
      rintro b ⟨hbC, hbU⟩
      rw [Set.mem_iInter₂] at hbU
      rintro (w | v)
      · change atPlace F G (.inl w) (ofFinite F G b) ∈ (⊥ : Subgroup _)
        rw [atPlace_inl_ofFinite]
        exact Subgroup.one_mem _
      · have himg : atPlace F G (.inr v) (ofFinite F G b) ∈ finiteLocalImage C.toSubgroup v :=
          ⟨b, hbC, rfl⟩
        change atPlace F G (.inr v) (ofFinite F G b) ∈ K (.inr v)
        by_cases hv : v ∈ Ω
        · simp only [K, hv, ↓reduceIte]
          exact ⟨himg, hbU v hv⟩
        · simp only [K, hv, ↓reduceIte]
          exact himg
    exact Subgroup.isOpen_of_mem_nhds L (Filter.mem_of_superset (hNo.mem_nhds hN1) hNL)
  refine ⟨L, hLopen, fun T hT => ?_⟩
  obtain ⟨x, hxT, hx0, hx⟩ := hall T hT
  exact ⟨x, hxT, hx0, fun b hb => hx _ hb⟩

end CommonLevel

end Langlands.Global
