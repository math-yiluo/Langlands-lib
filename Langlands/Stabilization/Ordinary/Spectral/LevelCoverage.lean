import Langlands.Stabilization.Ordinary.Spectral.LevelSlice
import Langlands.Global.AdelicRestrictedProductTest
import Langlands.Global.AdelicL2CommonLevel
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Varying the places in the ordinary projected test space. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory IsDedekindDomain Filter
open NumberField hiding FinitePlace InfinitePlace
open scoped CategoryTheory.MonObj CompactlySupported Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary CentralFibre

namespace Langlands.Stabilization.Ordinary.Spectral

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

local notation "B" => AdelicGroupPoints F G
local notation "Bf" => FiniteAdelicGroupPoints F G

/-- All points obtained by independently choosing local coordinates from `C`. -/
def coordinateHull (C : Set B) : Set B :=
  {y | ∀ i, atPlace F G i y ∈ atPlace F G i '' C}

theorem isCompact_coordinateHull {C : Set B} (hc : IsCompact C) :
    IsCompact (coordinateHull C) := by
  classical
  refine isCompact_setOf_forall_atPlace_mem F G (fun i => atPlace F G i '' C) ?_
    (fun i => hc.image (atPlace F G i).continuous)
  intro a
  let ev : B → FiniteAdeleRing (𝓞 F) F := fun x =>
    (G.affinePointEvaluation (CommAlgCat.of F (AdeleRing (𝓞 F) F)) x a).2
  have he : Continuous ev := continuous_snd.comp
    (G.continuous_affinePointEvaluation (CommAlgCat.of F (AdeleRing (𝓞 F) F)) a)
  let N (S : Finset (FinitePlace F)) :=
    ev ⁻¹' {x | ∀ v, v ∉ S → x.1 v ∈ v.adicCompletionIntegers F}
  have ho : ∀ S, IsOpen (N S) := fun S =>
    (RestrictedProduct.isOpen_forall_imp_mem
      (fun v => Valued.isOpen_valuationSubring (FiniteCompletion F v))).preimage he
  have hcov : C ⊆ ⋃ S, N S := by
    intro x _
    have hs := (ev x).2
    rw [eventually_cofinite] at hs
    refine Set.mem_iUnion.mpr ⟨hs.toFinset, fun v hv => ?_⟩
    exact of_not_not fun hn => hv (hs.mem_toFinset.mpr hn)
  have hdir : Directed (· ⊆ ·) N := fun S T =>
    ⟨S ∪ T, fun _ hx v hv => hx v fun h => hv (Finset.mem_union_left _ h),
      fun _ hx v hv => hx v fun h => hv (Finset.mem_union_right _ h)⟩
  obtain ⟨S, hS⟩ := hc.elim_directed_cover N ho hcov hdir
  filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv k hk
  obtain ⟨x, hx, rfl⟩ := hk
  rw [atPlace_evaluation, adeleProjection_inr]
  exact hS hx v hv

/-- On a compact set the identity can be separated from the complement of
any neighbourhood by testing for equality at finitely many places. -/
theorem eventually_away_mem {C U : Set B} (hc : IsCompact C) (hu : IsOpen U) (h1 : 1 ∈ U) :
    ∀ᶠ V : Finset (Place F) in atTop, ∀ x ∈ C, x ∈ awaySubgroup F G V → x ∈ U := by
  classical
  let O (v : Place F) := {x : B | atPlace F G v x ≠ 1}
  have ho : ∀ v, IsOpen (O v) := fun v =>
    (isClosed_eq (atPlace F G v).continuous continuous_const).isOpen_compl
  have hcov : C ∩ Uᶜ ⊆ ⋃ v, O v := by
    intro x hx
    by_contra hn
    have he : x = 1 := by
      apply ext_atPlace F G
      intro v
      rw [map_one]
      exact of_not_not fun h => hn (Set.mem_iUnion.mpr ⟨v, h⟩)
    exact hx.2 (he.symm ▸ h1)
  obtain ⟨S, hS⟩ := (hc.inter_right hu.isClosed_compl).elim_finite_subcover O ho hcov
  filter_upwards [eventually_ge_atTop S] with V hv x hx hw
  by_contra hn
  obtain ⟨v, ht⟩ := Set.mem_iUnion.mp (hS ⟨hx, hn⟩)
  obtain ⟨h, hne⟩ := Set.mem_iUnion.mp ht
  exact hne ((mem_awaySubgroup F G V).mp hw v (hv h))

/-- The coordinates away from increasingly large sets of places approach the
identity uniformly for points of a fixed compact set. -/
theorem eventually_awayPart_mem {C U : Set B} (hc : IsCompact C) (hu : IsOpen U) (h1 : 1 ∈ U) :
    ∀ᶠ V : Finset (Place F) in atTop, ∀ x ∈ C, (awayPart F G V x).val ∈ U := by
  filter_upwards [eventually_away_mem (isCompact_coordinateHull (hc.insert 1)) hu h1]
    with V hV x hx
  refine hV _ (fun i => ?_) (awayPart F G V x).property
  by_cases hi : i ∈ V
  · refine ⟨1, Set.mem_insert _ _, ?_⟩
    rw [map_one, (mem_awaySubgroup F G V).mp (awayPart F G V x).property i hi]
  · exact ⟨x, Set.mem_insert_of_mem _ hx, (atPlace_awayPart_of_notMem F G V hi x).symm⟩

/-- The outside part of a finite adelic level. -/
def outsideLevel (U : OpenSubgroup Bf) (V : Finset (Place F)) : Subgroup (awaySubgroup F G V) :=
  U.toSubgroup.comap ((finite F G).toMonoidHom.comp (awaySubgroup F G V).subtype)

theorem isOpen_outsideLevel (U : OpenSubgroup Bf) (V : Finset (Place F)) :
    IsOpen (outsideLevel U V : Set (awaySubgroup F G V)) :=
  U.isOpen.preimage ((finite F G).continuous.comp continuous_subtype_val)

theorem ofFinite_away {V : Finset (Place F)} (ha : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (k : awaySubgroup F G V) : ofFinite F G (finite F G k.val) = k.val :=
  ofFinite_finite_of_atPlace_inl fun w => (mem_awaySubgroup F G V).mp k.property _ (ha w)

theorem isCompact_outsideLevel {U : OpenSubgroup Bf} (hu : IsCompact (U : Set Bf))
    {V : Finset (Place F)} (ha : ∀ w : InfinitePlace F, Sum.inl w ∈ V) :
    IsCompact (outsideLevel U V : Set (awaySubgroup F G V)) := by
  have he : (outsideLevel U V : Set (awaySubgroup F G V)) =
      Subtype.val ⁻¹' (ofFinite F G '' (U : Set Bf)) := by
    ext k
    constructor
    · exact fun hk => ⟨finite F G k.val, hk, ofFinite_away ha k⟩
    · rintro ⟨x, hx, he⟩
      change finite F G k.val ∈ U
      rwa [← he, finite_ofFinite]
  rw [he]
  exact (isClosed_awaySubgroup F G V).isClosedEmbedding_subtypeVal.isCompact_preimage
    (hu.image (ofFinite F G).continuous)

variable (A : CentralDatum F G)

theorem eventually_unramified {U : OpenSubgroup Bf} (hu : IsCompact (U : Set Bf)) :
    ∀ᶠ V : Finset (Place F) in atTop, ∀ z : awayCenter V A.Z,
      z.val ∈ outsideLevel U V → A.ζ (awayInclusion V A.Z z) = 1 := by
  classical
  obtain ⟨O, ho, he⟩ := isOpen_induced_iff.mp
    ((Circle.isOpen_centeredArc (Real.pi / 2)).preimage A.continuous)
  have h1 : (1 : B) ∈ O := by
    change (1 : A.Z) ∈ (Subtype.val : A.Z → B) ⁻¹' O
    rw [he]
    change A.ζ 1 ∈ Circle.centeredArc (Real.pi / 2)
    rw [map_one]
    exact ⟨0, by simpa using (half_pos Real.pi_pos), Circle.exp_zero⟩
  have ha : ∀ᶠ V : Finset (Place F) in atTop, ∀ w : InfinitePlace F, Sum.inl w ∈ V := by
    filter_upwards [eventually_ge_atTop (Finset.univ.image
      (Sum.inl : InfinitePlace F → Place F))] with V hv w
    exact hv (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  filter_upwards [ha, eventually_away_mem (hu.image (ofFinite F G).continuous) ho h1]
    with V hV hO z hz
  apply Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two
  intro n _
  rw [← map_pow, ← map_pow]
  change awayInclusion V A.Z (z ^ n) ∈ A.ζ ⁻¹' Circle.centeredArc (Real.pi / 2)
  rw [← he]
  let k := (z ^ n).val
  exact hO k.val ⟨finite F G k.val, (outsideLevel U V).pow_mem hz n,
    ofFinite_away hV k⟩ k.property

theorem eventually_fitsLevel {U : OpenSubgroup Bf} (hu : IsCompact (U : Set Bf))
    (hs : ∀ V, ∀ x ∈ A.Z, ofPlaces F G V (atPlaces F G V x) ∈ A.Z) (f : A.D.normOne) :
    ∀ᶠ V : Finset (Place F) in atTop,
      ∃ L : A.Level, L.V = V ∧ L.K = outsideLevel U L.V ∧ FitsLevel L f := by
  classical
  obtain ⟨g, rfl⟩ := A.D.toNormOne_surjective f
  obtain ⟨_, _, _, b, _, _, _, hr⟩ := g.property
  have hc : IsCompact ((Subtype.val : normOneSubgroup F G → B) ''
      tsupport (A.D.toNormOne g).val) :=
    (A.D.toNormOne g).val.hasCompactSupport.image continuous_subtype_val
  have ho := U.isOpen.preimage (finite F G).continuous
  have h0 : (1 : B) ∈ finite F G ⁻¹' (U : Set Bf) := by
    change finite F G 1 ∈ U
    rw [map_one]
    exact U.one_mem
  have h1 : (1 : B) ∈ finite F G ⁻¹' (b.level : Set Bf) := by
    change finite F G 1 ∈ b.level
    rw [map_one]
    exact b.level.one_mem
  have hr' := eventually_away_mem (hu.image (ofFinite F G).continuous)
    (b.level.isOpen.preimage (finite F G).continuous) h1
  filter_upwards [eventually_unramified A hu, eventually_awayPart_mem hc ho h0, hr',
    eventually_ge_atTop (Finset.univ.image (Sum.inl : InfinitePlace F → Place F))]
    with V hz hV hV' hv
  have ha : ∀ w : InfinitePlace F, Sum.inl w ∈ V := fun w =>
    hv (Finset.mem_image_of_mem _ (Finset.mem_univ w))
  let L : A.Level := ⟨V, outsideLevel U V, isCompact_outsideLevel hu ha,
    isOpen_outsideLevel U V, hz, hs V⟩
  refine ⟨L, rfl, rfl, ?_, ?_⟩
  · exact fun y hy => hV y.val ⟨y, subset_closure hy, rfl⟩
  · intro k hk y
    have he := hr (finite F G k.val)
      (hV' k.val ⟨finite F G k.val, hk, ofFinite_away ha k⟩ k.property) y.val
    change g.val (y.val * ofFinite F G (finite F G k.val)) = g.val y.val at he
    rw [ofFinite_away ha k] at he
    exact he

variable [LocallyOfFiniteType G.X.hom]

theorem eventually_adelic {U : OpenSubgroup Bf} (hu : IsCompact (U : Set Bf))
    (hs : ∀ V, ∀ x ∈ A.Z, ofPlaces F G V (atPlaces F G V x) ∈ A.Z)
    (hd : IsClosed (domain A.Z : Set B)) (f : A.D.normOne) :
    ∀ᶠ V : Finset (Place F) in atTop,
      ∃ L : A.Level, L.V = V ∧ L.K = outsideLevel U L.V ∧
        ∃ g : L.space, A.project f = (L.adelic g).val := by
  filter_upwards [eventually_fitsLevel A hu hs f] with V hV
  obtain ⟨L, rfl, he, hf⟩ := hV
  exact ⟨L, rfl, he, exists_adelic_of_fitsLevel L hd hf⟩

/-- The tests at levels above `S` with outside unit determined by `U`. -/
abbrev LevelTests (U : OpenSubgroup Bf) (S : Finset (Place F)) :=
  Σ L : {L : A.Level // S ⊆ L.V ∧ L.K = outsideLevel U L.V}, L.val.space

/-- The chosen lift on each of the levels above `S`. -/
def levelLift {U : OpenSubgroup Bf} {S : Finset (Place F)}
    (t : LevelTests A U S) : C_c(normOneSubgroup F G, ℂ) :=
  (t.1.val.lift t.2).val

attribute [local instance] CentralDatum.invariant

theorem levelLift_coverage {U : OpenSubgroup Bf} (hu : IsCompact (U : Set Bf))
    (hs : ∀ V, ∀ x ∈ A.Z, ofPlaces F G V (atPlaces F G V x) ∈ A.Z)
    (hd : IsClosed (domain A.Z : Set B)) (S : Finset (Place F)) :
    ∀ f ∈ A.D.normOne, ∃ t ∈ (Set.univ : Set (LevelTests A U S)),
      CentralLift.project A.dz (A.ζ.comp (inclusion A.Z)) f =
        CentralLift.project A.dz (A.ζ.comp (inclusion A.Z)) (levelLift A t) := by
  intro f hf
  obtain ⟨V, ⟨L, rfl, hL, g, hg⟩, hv⟩ :=
    ((eventually_adelic A hu hs hd ⟨f, hf⟩).and (eventually_ge_atTop S)).exists
  exact ⟨⟨⟨L, hv, hL⟩, g⟩, Set.mem_univ _,
    (project_eq_iff A.Z A.dz A.ζ f (L.lift g).val).mp (hg.trans (L.project_lift g).symm)⟩

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem isClosed_domain_map {J : GroupScheme (Spec (CommRingCat.of F))}
    (hJ : IsConnectedReductive J) (i : J ⟶ G) :
    IsClosed (domain (AdelicGroupPoints.map F J G i).toMonoidHom.range : Set B) := by
  obtain ⟨T, j, hj⟩ := (splitComponentStatement F J hJ).1
  have hinj := characterRestrict_injective_of_centralSplitTorusCharacter
    centralSplitTorusCharacter hJ hj
  let := characterRestrictionFiniteIndexStatement F J hJ T j hj
  obtain ⟨I, hI, ⟨e⟩⟩ := hj.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let E := realCharacterDualRestrictionEquiv F J T.toGrp j hinj
  have : FiniteDimensional ℝ (RealCharacterDual F J) :=
    (E.toLinearEquiv.symm.trans (PositiveRealTorus.dualCoordinatesEquiv F T I e)).symm.finiteDimensional
  have he : (domain (AdelicGroupPoints.map F J G i).toMonoidHom.range : Set B) =
      characterLog F G ⁻¹' (LinearMap.range (realCharacterDualMap F J G i) : Set _) :=
    Set.ext (mem_domain_map hJ i)
  rw [he]
  exact (LinearMap.range (realCharacterDualMap F J G i)).closed_of_finiteDimensional.preimage
    (continuous_characterLog F G)

theorem levelLift_coverage_of_map {J : GroupScheme (Spec (CommRingCat.of F))}
    (hJ : IsConnectedReductive J) (i : J ⟶ G)
    (hZ : A.Z = (AdelicGroupPoints.map F J G i).toMonoidHom.range)
    {U : OpenSubgroup Bf} (hu : IsCompact (U : Set Bf)) (S : Finset (Place F)) :
    ∀ f ∈ A.D.normOne, ∃ t ∈ (Set.univ : Set (LevelTests A U S)),
      CentralLift.project A.dz (A.ζ.comp (inclusion A.Z)) f =
        CentralLift.project A.dz (A.ζ.comp (inclusion A.Z)) (levelLift A t) := by
  have := hJ.isAffineHom
  let : IsAffine J.X.left := isAffine_of_isAffineHom J.X.hom
  apply levelLift_coverage A hu _ _ S
  · rw [hZ]
    exact fun V x hx => ofPlaces_atPlaces_mem_map V i hx
  · rw [hZ]
    exact isClosed_domain_map hJ i

end Langlands.Stabilization.Ordinary.Spectral
