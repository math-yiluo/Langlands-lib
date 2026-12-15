import Langlands.Representation.RealReductive.GKCompositionClassStatement
import Langlands.Representation.RealReductive.FiniteLengthTraceExtension

/-! # Successive quotients and the Harish-Chandra Grothendieck group -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.VirtualRepresentation GKModule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace GKModule

/-- An injective intertwiner embeds the stable lattice, so both chain conditions descend. -/
theorem HasFiniteLength.of_injective {X Y : GKModule.{u, v, w} R} (h : Y.HasFiniteLength)
    (f : X.Space →ₗ[ℂ] Y.Space) (hf : X.IsIntertwiner Y f) (hi : Function.Injective f) :
    X.HasFiniteLength := by
  have hm : StrictMono (stableMap f hf) := fun _ _ hlt =>
    (Submodule.map_lt_map_iff_of_injective hi).mpr hlt
  exact ⟨(InvImage.wf _ h.1).mono (fun _ _ hlt => hm hlt),
    (InvImage.wf _ h.2).mono (fun _ _ hlt => hm hlt)⟩

/-- The pullback along a surjection embeds the stable lattice of the quotient. -/
theorem HasFiniteLength.of_surjective {X Y : GKModule.{u, v, w} R} (h : X.HasFiniteLength)
    (f : X.Space →ₗ[ℂ] Y.Space) (hf : X.IsIntertwiner Y f) (hs : Function.Surjective f) :
    Y.HasFiniteLength := by
  have hm : StrictMono (stableComap f hf) := (stableComap_mono f hf).strictMono_of_injective
    (Function.LeftInverse.injective (stableMap_stableComap_of_surjective f hf hs))
  exact ⟨(InvImage.wf _ h.1).mono (fun _ _ hlt => hm hlt),
    (InvImage.wf _ h.2).mono (fun _ _ hlt => hm hlt)⟩

theorem admissible_finiteLength_ofStable {X : GKModule.{u, v, w} R}
    (h : X.IsAdmissible ∧ X.HasFiniteLength) (U : X.StableLattice) :
    (X.ofStable U).IsAdmissible ∧ (X.ofStable U).HasFiniteLength :=
  ⟨h.1.of_injective (U.val.subtype.intertwiningMap_of_isIntertwiningMap
      (X.ofStable U).compactAction X.compactAction fun _ _ => rfl) Subtype.val_injective,
    h.2.of_injective (X := X.ofStable U) U.val.subtype ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      Subtype.val_injective⟩

theorem admissible_finiteLength_subquotient {X : GKModule.{u, v, w} R}
    (h : X.IsAdmissible ∧ X.HasFiniteLength) (U V : X.StableLattice) :
    (X.subquotient U V).IsAdmissible ∧ (X.subquotient U V).HasFiniteLength := by
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isMaximalCompact.1
  let S := U.val.comap V.val.subtype
  have hV := admissible_finiteLength_ofStable h V
  exact ⟨hV.1.of_surjective (X.ofStable V).compatible.1 (X.ofStable V).compatible.2.1
      (S.mkQ.intertwiningMap_of_isIntertwiningMap (X.ofStable V).compactAction
        (X.subquotient U V).compactAction fun _ _ => rfl) S.mkQ_surjective,
    hV.2.of_surjective (Y := X.subquotient U V) S.mkQ ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      S.mkQ_surjective⟩

/-- A covering pair of stable subspaces gives an irreducible subquotient. -/
theorem isIrreducible_subquotient {X : GKModule.{u, v, w} R} {U V : X.StableLattice}
    (h : U ⋖ V) : (X.subquotient U V).IsIrreducible := by
  have hf : (X.ofStable V).IsIntertwiner X V.val.subtype := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  let S := stableComap (M := X.ofStable V) (N := X) V.val.subtype hf U
  have htop : stableMap (M := X.ofStable V) (N := X) V.val.subtype hf ⊤ = V := by
    refine Subtype.ext ?_
    change (⊤ : Submodule ℂ V.val).map V.val.subtype = V.val
    rw [Submodule.map_top, Submodule.range_subtype]
  have hS : S ⋖ ⊤ := by
    apply covBy_of_map_covBy (stableMap (M := X.ofStable V) (N := X) V.val.subtype hf)
      (stableComap (M := X.ofStable V) (N := X) V.val.subtype hf)
      (stableMap_mono _ hf) (stableComap_mono _ hf)
      (stableComap_stableMap _ hf Subtype.val_injective)
    rw [htop, show stableMap (M := X.ofStable V) (N := X) V.val.subtype hf S = U from
      stableMap_stableComap _ hf U (fun x hx => ⟨⟨x, h.le hx⟩, rfl⟩)]
    exact h
  exact isIrreducible_of_covBy_top (X := X.ofStable V) S.val.mkQ
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ S.val.mkQ_surjective S (Submodule.ker_mkQ _) hS

end GKModule

namespace grothendieckGroup

variable {X Y Z : FiniteLengthHarishChandraModule.{u, v, w} R}

theorem ofObject_congr (h : X.val.IsEquivalent Y.val) : ofObject R X = ofObject R Y := by
  have e : harishChandraIsoClass X = harishChandraIsoClass Y := Quotient.sound h
  unfold ofObject
  rw [e]

/-- The defining relation of the Grothendieck group. -/
theorem ofObject_add_of_shortExact {f : X.val.Space →ₗ[ℂ] Y.val.Space}
    {g : Y.val.Space →ₗ[ℂ] Z.val.Space} (h : GKModule.IsShortExact f g) :
    ofObject R Y = ofObject R X + ofObject R Z := by
  have hm : generator (harishChandraIsoClass Y) - generator (harishChandraIsoClass X) -
      generator (harishChandraIsoClass Z) ∈ grothendieckRelations R :=
    Submodule.subset_span ⟨X, Y, Z, f, g, h, rfl⟩
  have he := (Submodule.Quotient.mk_eq_zero (grothendieckRelations R)).mpr hm
  change (grothendieckRelations R).mkQ (_ - _ - _) = 0 at he
  rw [map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add, add_comm] at he
  exact he

theorem ofObject_eq_zero_of_subsingleton (X : FiniteLengthHarishChandraModule.{u, v, w} R)
    [Subsingleton X.val.Space] : ofObject R X = 0 := by
  have h := ofObject_add_of_shortExact (X := X) (Y := X) (Z := X)
    (f := LinearMap.id) (g := LinearMap.id)
    ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
      Function.injective_id, Function.surjective_id, by
        ext x
        rw [Subsingleton.elim x 0]
        exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)⟩
  exact add_left_cancel ((add_zero _).trans h).symm

end grothendieckGroup

open grothendieckGroup

private theorem class_subquotient (X : FiniteLengthHarishChandraModule.{u, v, w} R)
    {U V : X.val.StableLattice} (h : U ≤ V) :
    ofObject R ⟨X.val.subquotient U V, admissible_finiteLength_subquotient X.prop U V⟩ =
      ofObject R ⟨X.val.ofStable V, admissible_finiteLength_ofStable X.prop V⟩ -
      ofObject R ⟨X.val.ofStable U, admissible_finiteLength_ofStable X.prop U⟩ := by
  rw [eq_sub_iff_add_eq, add_comm, eq_comm]
  let S := U.val.comap V.val.subtype
  refine ofObject_add_of_shortExact (f := Submodule.inclusion h) (g := S.mkQ)
    ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
      Submodule.inclusion_injective h, S.mkQ_surjective, ?_⟩
  change LinearMap.range (Submodule.inclusion (show U.val ≤ V.val from h)) = LinearMap.ker S.mkQ
  rw [Submodule.ker_mkQ]
  ext x
  change (∃ y : U.val, Submodule.inclusion h y = x) ↔ x.val ∈ U.val
  exact ⟨by rintro ⟨y, rfl⟩; exact y.prop, fun hx => ⟨⟨x.val, hx⟩, rfl⟩⟩

/-- The sum of the irreducible factor classes of a full series is the class of the module. -/
theorem gkCompositionClass (R : RealReductiveGroup 𝔸 G) : GKCompositionClassStatement.{u,v,w} R := by
  intro X s hh hl F
  refine ⟨fun i => admissible_finiteLength_subquotient X.prop _ _,
    fun i => isIrreducible_subquotient (covBy_step s i), ?_⟩
  let c := fun U : X.val.StableLattice =>
    ofObject R ⟨X.val.ofStable U, admissible_finiteLength_ofStable X.prop U⟩
  have hb : c ⊥ = 0 := by
    have : Subsingleton (X.val.ofStable ⊥).Space := by
      refine ⟨fun x y => Subtype.ext ?_⟩
      exact (Submodule.mem_bot ℂ |>.mp x.prop).trans (Submodule.mem_bot ℂ |>.mp y.prop).symm
    exact ofObject_eq_zero_of_subsingleton ⟨_, admissible_finiteLength_ofStable X.prop ⊥⟩
  have ht : c ⊤ = ofObject R X := by
    refine ofObject_congr (X := ⟨_, admissible_finiteLength_ofStable X.prop ⊤⟩)
      ⟨Submodule.topEquiv, fun _ _ => rfl, fun _ _ => rfl⟩
  let a := fun i => c (s i)
  have ha := (Fin.sum_univ_succ a).symm.trans (Fin.sum_univ_castSucc a)
  have h0 : a 0 = 0 := (congrArg c hh).trans hb
  have hlast : a (Fin.last s.length) = ofObject R X := (congrArg c hl).trans ht
  rw [h0, zero_add, hlast] at ha
  symm
  calc
    _ = ∑ i : Fin s.length, (a i.succ - a i.castSucc) :=
      Finset.sum_congr rfl fun i _ => class_subquotient X (covBy_step s i).le
    _ = _ := by rw [Finset.sum_sub_distrib, ha]; abel

end Langlands.RealReductive
