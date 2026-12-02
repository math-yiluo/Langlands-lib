import Langlands.AbelianScheme.SemistableNodeNeighborhood
import Langlands.AbelianScheme.DiscreteValuationSmooth
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! # Relative normalization in the smooth locus -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.RingTheory

namespace Langlands.AbelianScheme

variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
  [LocallyOfFinitePresentation p] [IsLocallyNoetherian X]

local notation "j" => p.smoothLocus.ι

/-- The relative normalization of a scheme over a field in its smooth locus. -/
abbrev smoothLocusNormalization : Scheme.{u} := (j).normalization

local notation "Y" => smoothLocusNormalization p

/-- The morphism from the relative normalization in the smooth locus. -/
abbrev fromSmoothLocusNormalization : Y ⟶ X := (j).fromNormalization

local notation "ν" => fromSmoothLocusNormalization p
local notation "τ" => Scheme.Hom.toNormalization (p.smoothLocus.ι)

/-- The smooth locus of the original scheme pulls back isomorphically to the normalization. -/
theorem isPullback_smoothLocusNormalization : IsPullback τ (𝟙 _) ν j := by
  let r := pullback.snd j j
  have : IsIso r := (IsPullback.of_hasPullback j j).isIso_snd_iso_of_mono
  have hf : pullback.fst j j = r := (cancel_mono j).mp pullback.condition
  let e := (asIso r).symm ≪≫ asIso r.toNormalization ≪≫ asIso ((j).normalizationPullback j)
  refine IsPullback.of_iso_pullback ⟨by simp⟩ e ?_ ?_
  · change inv r ≫ ((pullback.snd j j).toNormalization ≫ (j).normalizationPullback j) ≫
      pullback.fst _ _ = τ
    simp only [Category.assoc]
    rw [Scheme.Hom.toNormalization_normalizationPullback_fst, hf]
    simp
  · change inv r ≫ (r.toNormalization ≫ (j).normalizationPullback j) ≫ pullback.snd _ _ = 𝟙 _
    simp only [Category.assoc, Scheme.Hom.normalizationPullback_snd]
    change inv r ≫ r.toNormalization ≫ r.fromNormalization = 𝟙 _
    simp

private theorem toNormalization_factor :
    (isPullback_smoothLocusNormalization p).isoPullback.hom ≫ pullback.fst ν j = τ :=
  (isPullback_smoothLocusNormalization p).isoPullback_hom_fst

/-- The smooth locus embeds as an open subscheme of the relative normalization. -/
instance : IsOpenImmersion τ := by
  rw [← toNormalization_factor p]
  infer_instance

@[simp]
theorem opensRange_toNormalization : (τ).opensRange = ν ⁻¹ᵁ p.smoothLocus := by
  apply TopologicalSpace.Opens.ext
  rw [Scheme.Hom.coe_opensRange, ← toNormalization_factor p, ← Scheme.Hom.coe_opensRange,
    Scheme.Hom.opensRange_comp_of_isIso,
    Scheme.Hom.opensRange_pullbackFst, Scheme.Opens.opensRange_ι]

/-- Pullback of functions on an open in the smooth locus is an isomorphism. -/
theorem isIso_app_fromSmoothLocusNormalization {U : X.Opens} (hU : U ≤ p.smoothLocus) :
    IsIso ((ν).app U) := by
  have hτ : IsIso ((τ).app (ν ⁻¹ᵁ U)) := by
    apply (τ).isIso_app
    rw [opensRange_toNormalization]
    exact (ν).preimage_mono hU
  have hj : IsIso ((j).app U) := (j).isIso_app U ((Scheme.Opens.opensRange_ι _).symm ▸ hU)
  have : IsIso ((ν).app U ≫ (τ).app (ν ⁻¹ᵁ U)) := by
    rw [← Scheme.Hom.comp_app, Scheme.Hom.congr_app (j).toNormalization_fromNormalization]
    simp only [eqToHom_op]
    exact IsIso.comp_isIso' hj (Functor.map_isIso _ _)
  exact IsIso.of_isIso_comp_right _ ((τ).app (ν ⁻¹ᵁ U))

namespace SemistableNodeNeighborhood

variable {p} {x : X} (V : SemistableNodeNeighborhood p x)

set_option quotPrecheck false in
local notation "B" => Γ(X, V.U)
set_option quotPrecheck false in
local notation "Rⱼ" => Γ(p.smoothLocus, j ⁻¹ᵁ V.U)
set_option quotPrecheck false in
local notation "A" => Γ(Y, ν ⁻¹ᵁ V.U)
set_option quotPrecheck false in
local notation "m" => (V.isAffineOpen.primeIdealOf ⟨x, V.mem⟩).asIdeal

/-- On a node chart, the normalization ring is the integral closure in the localization
away from the sum of the chart coordinates. -/
private theorem exists_nodeSplitting [IsReduced X] :
    letI := ((ν).app V.U).hom.toAlgebra
    ∃ e₁ e₂, NodeSplitting V.a V.b A e₁ e₂ := by
  let : Algebra B A := ((ν).app V.U).hom.toAlgebra
  let : Algebra B Rⱼ := ((j).app V.U).hom.toAlgebra
  let W := X.basicOpen (V.a + V.b)
  let : Algebra B Γ(X, W) := (X.presheaf.map (homOfLE (X.basicOpen_le (V.a + V.b))).op).hom.toAlgebra
  have hW : (j).opensRange ⊓ V.U = W := by
    rw [Scheme.Opens.opensRange_ι, inf_comm]
    exact V.inf_smoothLocus_eq
  let F : Γ(X, W) ≅ Rⱼ :=
    X.presheaf.mapIso (eqToIso hW).op ≪≫ (IsOpenImmersion.ΓIso j V.U).symm
  have hF : X.presheaf.map (homOfLE (X.basicOpen_le (V.a + V.b))).op ≫ F.hom = (j).app V.U := by
    simp only [F, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, Iso.symm_hom,
      ← Functor.map_comp_assoc]
    exact IsOpenImmersion.map_ΓIso_inv j V.U
  let F' : Γ(X, W) ≃ₐ[B] Rⱼ :=
    { F.commRingCatIsoToRingEquiv with
      commutes' := fun t ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hF) t }
  have : IsLocalization.Away (V.a + V.b) Γ(X, W) := V.isAffineOpen.isLocalization_basicOpen _
  have : IsLocalization.Away (V.a + V.b) Rⱼ :=
    IsLocalization.isLocalization_of_algEquiv _ F'
  let E := (j).normalizationObjIso V.isAffineOpen
  let C := integralClosure B Rⱼ
  let i : A ⟶ Rⱼ := E.hom ≫ CommRingCat.ofHom C.val.toRingHom
  let : Algebra A Rⱼ := i.hom.toAlgebra
  have hE := (j).fromNormalization_app V.isAffineOpen
  have ht : ((ν).app V.U) ≫ E.hom = CommRingCat.ofHom (algebraMap B C) := by
    change (j).fromNormalization.app V.U ≫ E.hom = _
    rw [hE, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have : IsScalarTower B A Rⱼ := by
    apply IsScalarTower.of_algebraMap_eq'
    have he : (ν).app V.U ≫ i = (j).app V.U := by
      rw [show i = E.hom ≫ CommRingCat.ofHom C.val.toRingHom from rfl, ← Category.assoc, ht]
      rfl
    exact (congrArg CommRingCat.Hom.hom he).symm
  have : IsIntegralClosure A B Rⱼ := by
    refine ⟨Subtype.val_injective.comp E.commRingCatIsoToRingEquiv.injective, ?_⟩
    intro t
    constructor
    · intro ht
      refine ⟨E.inv (⟨t, ht⟩ : C), ?_⟩
      change (E.hom (E.inv (⟨t, ht⟩ : C)) : Rⱼ) = t
      simp
    · rintro ⟨s, rfl⟩
      exact (E.hom s).2
  exact V.isNodeChart.exists_nodeSplitting (Q := Rⱼ) A

/-- The coordinate ring of the normalization on a node chart is finite over the chart ring. -/
theorem finite_app [IsReduced X] : ((ν).app V.U).hom.Finite := by
  let : Algebra B A := ((ν).app V.U).hom.toAlgebra
  obtain ⟨e₁, e₂, h⟩ := V.exists_nodeSplitting
  exact IsNodeChart.moduleFinite h

set_option quotPrecheck false in
local notation "W̃" => ν ⁻¹ᵁ V.U
set_option quotPrecheck false in
local notation "hW̃" => V.isAffineOpen.preimage ν
set_option quotPrecheck false in
local notation "ιV" => ((ν).app V.U).hom

private theorem mapsTo_node_iff_comap (y : W̃) :
    (ν : Y ⟶ X) y = x ↔ ((hW̃).primeIdealOf y).asIdeal.comap ιV = m := by
  have he : ((hW̃).primeIdealOf y).asIdeal.comap ιV =
      (V.isAffineOpen.primeIdealOf ⟨ν y, y.2⟩).asIdeal := by
    have h := IsAffineOpen.comap_primeIdealOf_appLE (f := ν) (x := y.1)
      V.U V.isAffineOpen W̃ hW̃ le_rfl y.2
    rw [Scheme.Hom.appLE_eq_app] at h
    exact congrArg PrimeSpectrum.asIdeal h
  rw [he]
  constructor
  · intro hy
    exact congrArg (fun z : V.U ↦ (V.isAffineOpen.primeIdealOf z).asIdeal) (Subtype.ext hy)
  · intro hy
    simpa only [V.isAffineOpen.fromSpec_primeIdealOf] using
      congrArg V.isAffineOpen.fromSpec (PrimeSpectrum.ext hy)

private theorem primeIdealOf_isoSpec_inv (q : PrimeSpectrum A) :
    (hW̃).primeIdealOf ((hW̃).isoSpec.inv q) = q := by
  exact congrArg (fun f : Spec A ⟶ Spec A ↦ f q) (hW̃).isoSpec.inv_hom_id

include V in
/-- The fibre over the node consists of two distinct points. -/
theorem exists_nodeBranchPoints [IsReduced X] :
    ∃ branchPoints : Bool → Y, Function.Injective branchPoints ∧
      ∀ y, (ν : Y ⟶ X) y = x ↔ y ∈ Set.range branchPoints := by
  let : Algebra B A := (ιV).toAlgebra
  obtain ⟨e₁, e₂, hS⟩ := V.exists_nodeSplitting
  let q₀ : PrimeSpectrum A :=
    ⟨(m).map ιV ⊔ Ideal.span {e₂}, (V.isNodeChart.isMaximal_branch₁ hS).isPrime⟩
  let q₁ : PrimeSpectrum A :=
    ⟨(m).map ιV ⊔ Ideal.span {e₁}, (V.isNodeChart.isMaximal_branch₂ hS).isPrime⟩
  let q : Bool → PrimeSpectrum A := fun b ↦ if b then q₁ else q₀
  have hq : Function.Injective q := by
    intro b c hbc
    have hne : q₀ ≠ q₁ := fun he ↦ V.isNodeChart.branch_ne hS (congrArg PrimeSpectrum.asIdeal he)
    cases b <;> cases c
    · rfl
    · exact (hne hbc).elim
    · exact (hne hbc.symm).elim
    · rfl
  let z : Bool → W̃ := fun b ↦ (hW̃).isoSpec.inv (q b)
  have hqmap (b : Bool) : (q b).asIdeal.comap ιV = m := by
    cases b
    · exact V.isNodeChart.comap_eq_of_le (V.isNodeChart.isMaximal_branch₁ hS) le_sup_left
    · exact V.isNodeChart.comap_eq_of_le (V.isNodeChart.isMaximal_branch₂ hS) le_sup_left
  refine ⟨fun b ↦ (z b : Y), Subtype.val_injective.comp ((hW̃).isoSpec.inv.injective.comp hq), ?_⟩
  intro y
  constructor
  · intro hy
    let w : W̃ := ⟨y, show ν y ∈ V.U from hy.symm ▸ V.mem⟩
    let n := (hW̃).primeIdealOf w
    have hle : (m).map ιV ≤ n.asIdeal :=
      Ideal.map_le_iff_le_comap.mpr ((V.mapsTo_node_iff_comap w).mp hy).ge
    rcases V.isNodeChart.branches hS n.isPrime hle with he | he
    · refine ⟨false, ?_⟩
      exact congrArg (hW̃).fromSpec (PrimeSpectrum.ext he.symm) |>.trans
        ((hW̃).fromSpec_primeIdealOf w)
    · refine ⟨true, ?_⟩
      exact congrArg (hW̃).fromSpec (PrimeSpectrum.ext he.symm) |>.trans
        ((hW̃).fromSpec_primeIdealOf w)
  · rintro ⟨b, rfl⟩
    apply (V.mapsTo_node_iff_comap (z b)).mpr
    rw [V.primeIdealOf_isoSpec_inv, hqmap]

include V in
/-- A stalk over the node is a discrete valuation ring. -/
theorem isDvr_stalk [IsReduced X] {y : Y} (hy : ν y = x) :
    ∃ _ : IsDomain ((Y).presheaf.stalk y), IsDiscreteValuationRing ((Y).presheaf.stalk y) := by
  let : Algebra B A := (ιV).toAlgebra
  obtain ⟨e₁, e₂, hS⟩ := V.exists_nodeSplitting
  let w : W̃ := ⟨y, show ν y ∈ V.U from hy.symm ▸ V.mem⟩
  let n := (hW̃).primeIdealOf w
  let : Algebra A ((Y).presheaf.stalk y) := TopCat.Presheaf.algebra_section_stalk (Y).presheaf w
  have := (hW̃).isLocalization_stalk w
  have : n.asIdeal.IsPrime := n.isPrime
  have : IsNoetherianRing B := IsLocallyNoetherian.component_noetherian ⟨V.U, V.isAffineOpen⟩
  have hle : (m).map ιV ≤ n.asIdeal :=
    Ideal.map_le_iff_le_comap.mpr ((V.mapsTo_node_iff_comap w).mp hy).ge
  exact V.isNodeChart.isDiscreteValuationRing_atPrime hS _ hle _

/-- A section vanishing at both branches is the pullback of a section on the chart. -/
theorem exists_app_eq_of_vanishes [IsReduced X] (g : A)
    (hg : ∀ y : Y, ν y = x → y ∉ (Y).basicOpen g) :
    ∃ f : B, (ν).app V.U f = g := by
  let : Algebra B A := (ιV).toAlgebra
  obtain ⟨e₁, e₂, hS⟩ := V.exists_nodeSplitting
  have hmem (q : PrimeSpectrum A) (hq : q.asIdeal.comap ιV = m) : g ∈ q.asIdeal := by
    let w : W̃ := (hW̃).isoSpec.inv q
    have hw : ν w = x := (V.mapsTo_node_iff_comap w).mpr (by
      rw [V.primeIdealOf_isoSpec_inv, hq])
    by_contra hn
    apply hg ↑w hw
    change (hW̃).fromSpec q ∈ (Y).basicOpen g
    change q ∈ (hW̃).fromSpec ⁻¹ᵁ (Y).basicOpen g
    rw [(hW̃).fromSpec_preimage_basicOpen]
    exact hn
  have hn₀ := V.isNodeChart.isMaximal_branch₁ hS
  have hn₁ := V.isNodeChart.isMaximal_branch₂ hS
  have hboth : g ∈ ((m).map ιV ⊔ Ideal.span {e₂}) ⊓ ((m).map ιV ⊔ Ideal.span {e₁}) :=
    ⟨hmem ⟨_, hn₀.isPrime⟩ (V.isNodeChart.comap_eq_of_le hn₀ le_sup_left),
      hmem ⟨_, hn₁.isPrime⟩ (V.isNodeChart.comap_eq_of_le hn₁ le_sup_left)⟩
  obtain ⟨f, -, hf⟩ := (V.isNodeChart.mem_map_iff hS).mp ((V.isNodeChart.branch_inf hS).le hboth)
  exact ⟨f, hf⟩

end SemistableNodeNeighborhood

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The relative normalization of a proper semistable curve in the smooth locus is finite. -/
theorem isFinite_fromSmoothLocusNormalization [IsProper p] (h : IsSemistableCurveOverField p) :
    IsFinite ν := by
  have := h.1
  have localFinite (U : X.Opens) (hU : IsAffineOpen U) (hf : ((ν).app U).hom.Finite) :
      IsFinite (ν ∣_ U) := by
    have : IsAffine U := hU
    rw [HasAffineProperty.iff_of_isAffine (P := @AlgebraicGeometry.IsFinite.{u}) (f := ν ∣_ U)]
    refine ⟨hU.preimage ν, ?_⟩
    rw [morphismRestrict_appTop, CommRingCat.hom_comp,
      RingHom.finite_respectsIso.cancel_right_isIso]
    exact Eq.mpr (congrArg (fun V : X.Opens ↦ ((ν).app V).hom.Finite) U.ι_image_top) hf
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := @AlgebraicGeometry.IsFinite.{u}) (f := ν)
  intro x
  by_cases hx : x ∈ p.smoothLocus
  · obtain ⟨U, hU, hxU, hle⟩ := exists_isAffineOpen_mem_and_subset hx
    have := isIso_app_fromSmoothLocusNormalization p hle
    exact ⟨U, hxU, localFinite U hU
      (.of_surjective _ (ConcreteCategory.bijective_of_isIso ((ν).app U)).surjective)⟩
  · obtain ⟨U, -⟩ := exists_semistableNodeNeighborhood p h hx ⊤ (by trivial)
    exact ⟨U.U, U.mem, localFinite U.U U.isAffineOpen U.finite_app⟩

/-- The relative normalization of a proper semistable curve covers the whole curve. -/
theorem surjective_fromSmoothLocusNormalization [IsProper p] (h : IsSemistableCurveOverField p) :
    Function.Surjective (ν : Y ⟶ X) := by
  have := h.1
  intro x
  by_cases hx : x ∈ p.smoothLocus
  · refine ⟨τ ⟨x, hx⟩, ?_⟩
    exact congrArg (fun f : p.smoothLocus.toScheme ⟶ X ↦ f ⟨x, hx⟩)
      ((j).toNormalization_fromNormalization)
  · obtain ⟨V, -⟩ := exists_semistableNodeNeighborhood p h hx ⊤ (by trivial)
    obtain ⟨y, -, hy⟩ := V.exists_nodeBranchPoints
    exact ⟨y false, (hy (y false)).mpr (Set.mem_range_self false)⟩

/-- The smooth locus is dense in a proper semistable curve. -/
theorem isDominant_smoothLocus [IsProper p] (h : IsSemistableCurveOverField p) :
    IsDominant j := by
  have : IsDominant ν := ⟨(surjective_fromSmoothLocusNormalization p h).denseRange⟩
  rw [← (j).toNormalization_fromNormalization]
  infer_instance

/-- Pullback of sections to the normalization is injective. -/
theorem injective_app_fromSmoothLocusNormalization [IsProper p] (h : IsSemistableCurveOverField p)
    (U : X.Opens) : Function.Injective ((ν).app U) := by
  have := h.1
  have : IsDominant ν := ⟨(surjective_fromSmoothLocusNormalization p h).denseRange⟩
  have : IsSchemeTheoreticallyDominant ν := .of_isDominant ν
  exact (ν).app_injective U

/-- Points over a closed point of the curve are closed in its finite normalization. -/
theorem isClosed_of_fromSmoothLocusNormalization [IsFinite ν] {y : Y}
    (hy : IsClosed ({ν y} : Set X)) : IsClosed {y} := by
  let S : Set Y := (ν : Y ⟶ X) ⁻¹' {ν y}
  have hS : IsClosed S := hy.preimage (ν).continuous
  have : DiscreteTopology S :=
    isDiscrete_iff_discreteTopology.mp ((ν).isDiscrete_preimage_singleton (ν y))
  let z : S := ⟨y, rfl⟩
  simpa only [Set.image_singleton] using
    hS.isClosedMap_subtype_val ({z} : Set S) (isClosed_discrete _)

set_option backward.isDefEq.respectTransparency false in
/-- The relative normalization is smooth of relative dimension one. -/
theorem smoothOfRelativeDimension_smoothLocusNormalization [IsAlgClosed k] [IsProper p]
    (h : IsSemistableCurveOverField p) : SmoothOfRelativeDimension 1 (ν ≫ p) := by
  have := h.1
  have : IsFinite ν := isFinite_fromSmoothLocusNormalization p h
  let c : Y ⟶ Spec (.of k) := ν ≫ p
  have : LocallyOfFiniteType c := inferInstanceAs (LocallyOfFiniteType (ν ≫ p))
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace c
  have hc : Smooth (τ ≫ c) := by
    dsimp only [c]
    rw [← Category.assoc, (j).toNormalization_fromNormalization]
    have := h.smoothOfRelativeDimension_smoothLocus p
    exact SmoothOfRelativeDimension.smooth 1 _
  have hclosed (y : Y) (hy : IsClosed ({y} : Set Y)) :
      y ∈ c.smoothLocus ∧ ringKrullDim ((Y).presheaf.stalk y) = 1 := by
    by_cases hx : ν y ∈ p.smoothLocus
    · have hmem : y ∈ (τ).opensRange := by rw [opensRange_toNormalization]; exact hx
      obtain ⟨z, rfl⟩ := hmem
      have he : ν (τ z) = j z := congrArg (fun f : p.smoothLocus.toScheme ⟶ X ↦ f z)
        ((j).toNormalization_fromNormalization)
      refine ⟨?_, ?_⟩
      · change z ∈ τ ⁻¹ᵁ c.smoothLocus
        rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top (τ ≫ c)]
        trivial
      · have hy' : IsClosed ({j z} : Set X) :=
          he ▸ ((ν).closedPoints_subset_preimage_closedPoints hy)
        calc
          ringKrullDim ((Y).presheaf.stalk (τ z)) =
              ringKrullDim (p.smoothLocus.toScheme.presheaf.stalk z) :=
            ringKrullDim_eq_of_ringEquiv (asIso ((τ).stalkMap z)).commRingCatIsoToRingEquiv
          _ = ringKrullDim (X.presheaf.stalk (j z)) :=
            ringKrullDim_eq_of_ringEquiv (p.smoothLocus.stalkIso z).commRingCatIsoToRingEquiv
          _ = 1 := h.ringKrullDim_stalk_of_isClosed p hy'
    · obtain ⟨V, -⟩ := exists_semistableNodeNeighborhood p h hx ⊤ (by trivial)
      obtain ⟨hD, hV⟩ := V.isDvr_stalk rfl
      exact ⟨mem_smoothLocus_of_discreteValuationStalk c y hy,
        IsDiscreteValuationRing.ringKrullDim_eq_one _⟩
  have : Smooth c := by
    apply Scheme.Hom.smoothLocus_eq_top_iff.mp
    apply top_unique
    intro y _
    by_contra hn
    obtain ⟨z, hz, hz'⟩ := nonempty_inter_closedPoints (Z := (c.smoothLocus : Set Y)ᶜ)
      ⟨y, hn⟩ c.smoothLocus.isOpen.isClosed_compl.isLocallyClosed
    exact hz (hclosed z hz').1
  exact Langlands.AlgebraicGeometry.smoothOfRelativeDimension_of_ringKrullDim_stalk c 1
    fun y hy ↦ (hclosed y hy).2

end Langlands.AbelianScheme
