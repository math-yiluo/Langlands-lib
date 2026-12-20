import Langlands.AlgebraicGeometry.SerreDeltaSpecialization
import Langlands.AlgebraicGeometry.NormalizationModuliProof
import Langlands.AlgebraicGeometry.NormalizationQuotient.Sections
import Langlands.AlgebraicGeometry.Modules.ClosedPushforwardSupport
import Langlands.AlgebraicGeometry.Modules.FiniteSupportSectionsDecomposition
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricRank

/-! # Degree of the numerator and normalization defect -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.AlgebraicGeometry.SerreDelta
open NormalizationModuli Modules Modules.DerivedSections

private theorem chart_rank {K R C D E Q : Type u} [Field K] [CommRing R] [CommRing C]
    [Algebra R C] [AddCommGroup D] [AddCommGroup E] [AddCommGroup Q]
    [Module R D] [Module R E] [Module R Q] (k : K →+* R)
    {I : Ideal R} {d : R} (h : IsBounded (algebraMap R C) d I)
    (g : R →ₗ[R] D) (t : R →ₗ[R] E) (π : C →ₗ[R] Q)
    (hg : Function.Surjective g) (ht : Function.Surjective t) (hπ : Function.Surjective π)
    (eg : g.ker = Ideal.span {d}) (et : t.ker = I) (eπ : Function.Exact (algebraMap R C) π) :
    letI := Module.compHom D k
    letI := Module.compHom E k
    letI := Module.compHom Q k
    Module.Finite K D → Module.Finite K Q ∧
      Module.finrank K Q + Module.finrank K E = Module.finrank K D := by
  obtain ⟨e, he⟩ := h.exists_linearEquiv
  let u := g ∘ₗ I.subtype ∘ₗ e.toLinearMap
  have eu : π.ker = u.ker := by
    ext c
    rw [LinearMap.mem_ker, eπ]
    change _ ↔ (e c).val ∈ g.ker
    rw [eg, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, h.injective (by rw [he, map_mul])⟩
    · rintro ⟨a, ha⟩
      have hh := he c
      rw [ha, map_mul] at hh
      exact ⟨a, h.regular hh⟩
  obtain ⟨i, hi⟩ := LinearMap.exists_comp_eq_of_ker_le hπ eu.le
  obtain ⟨p, hp⟩ := LinearMap.exists_comp_eq_of_ker_le hg (g' := t) (by
    rw [eg, et, Ideal.span_singleton_le_iff_mem]; exact h.mem)
  have hinj : Function.Injective i := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨c, rfl⟩ := hπ q
    change π c = 0
    rw [← LinearMap.mem_ker, eu, ← hi]
    exact hq
  have surj : Function.Surjective p := by
    intro z
    obtain ⟨a, rfl⟩ := ht z
    exact ⟨g a, DFunLike.congr_fun hp a⟩
  have hex : Function.Exact i p := by
    intro b
    obtain ⟨r, rfl⟩ := hg b
    change (p ∘ₗ g) r = 0 ↔ _
    rw [hp, ← LinearMap.mem_ker, et]
    constructor
    · intro hr
      obtain ⟨c, hc⟩ := e.surjective ⟨r, hr⟩
      exact ⟨π c, (DFunLike.congr_fun hi c).trans (congrArg (fun x : I => g x) hc)⟩
    · rintro ⟨q, hq⟩
      obtain ⟨c, rfl⟩ := hπ q
      have hr : (e c).val - r ∈ g.ker := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact (DFunLike.congr_fun hi c).symm.trans hq
      rw [eg] at hr
      have hle : Ideal.span {d} ≤ I := by rw [Ideal.span_singleton_le_iff_mem]; exact h.mem
      have hr' := hle hr
      simpa using I.sub_mem (e c).property hr'
  let := k.toAlgebra
  let := Module.compHom D k
  let := Module.compHom E k
  let := Module.compHom Q k
  have : IsScalarTower K R D := IsScalarTower.of_compHom _ _ _
  have : IsScalarTower K R E := IsScalarTower.of_compHom _ _ _
  have : IsScalarTower K R Q := IsScalarTower.of_compHom _ _ _
  let i' := i.restrictScalars K
  let p' := p.restrictScalars K
  intro hD
  refine ⟨Module.Finite.of_injective i' hinj, ?_⟩
  have he' : Function.Exact i' p' := hex
  rw [add_comm, ← p'.finrank_range_add_finrank_ker, LinearMap.exact_iff.mp he',
    LinearMap.finrank_range_of_inj (f := i') hinj,
    LinearMap.range_eq_top.mpr (show Function.Surjective p' from surj), finrank_top]

variable {K : Type u} [Field K] {Y Z : Scheme.{u}} (y : Y ⟶ Spec (.of K))
  {ξ : Z ⟶ Y} {J I : Y.IdealSheafData}

private abbrev quotient (I : Y.IdealSheafData) :=
  (Scheme.Modules.pushforward I.subschemeι).obj (SheafOfModules.unit I.subscheme.ringCatSheaf)

private abbrev localSections (G : Y.Modules) (U : Y.Opens) :=
  (relativeGlobalSections (U.ι ≫ y)).obj ((Scheme.Modules.restrictFunctor U.ι).obj G)

private theorem local_rank [IsFinite ξ] (U : Y.Opens) (hu : IsAffineOpen U)
    (hb : ∃ d, J.ideal ⟨U, hu⟩ = Ideal.span {d} ∧ IsBounded (ξ.app U).hom d (I.ideal ⟨U, hu⟩))
    (hf : Module.Finite K (localSections y (quotient J) U)) :
    Module.Finite K (localSections y (normalizationQuotient ξ) U) ∧
    Module.finrank K (localSections y (normalizationQuotient ξ) U) +
    Module.finrank K (localSections y (quotient I) U) =
    Module.finrank K (localSections y (quotient J) U) := by
  let V := U.ι ''ᵁ ⊤
  have hv : IsAffineOpen V := by simpa [V] using hu
  have hb' : ∃ d, J.ideal ⟨V, hv⟩ = Ideal.span {d} ∧ IsBounded (ξ.app V).hom d (I.ideal ⟨V, hv⟩) := by
    exact (show ∀ W : Y.Opens, W = U → ∀ hW : IsAffineOpen W, ∃ d, J.ideal ⟨W, hW⟩ = Ideal.span {d} ∧
      IsBounded (ξ.app W).hom d (I.ideal ⟨W, hW⟩) from by rintro _ rfl _; exact hb) V U.ι_image_top hv
  obtain ⟨d, hd, h⟩ := hb'
  let := (ξ.app V).hom.toAlgebra
  let k : K →+* Γ(Y, V) := (U.ι.appIso ⊤).inv.hom.comp (structureRingHom (U.ι ≫ y))
  let g (L : Y.IdealSheafData) : Γ(Y, V) →ₗ[Γ(Y, V)] Γ(quotient L, V) :=
    ((structureToPushforward L.subschemeι).val.app (.op V)).hom
  let π : Γ(Z, ξ ⁻¹ᵁ V) →ₗ[Γ(Y, V)] Γ(normalizationQuotient ξ, V) :=
    ((normalizationQuotientπ ξ).val.app (.op V)).hom
  have := Modules.QuasicoherentLocal.isQuasicoherent_pushforward ξ (SheafOfModules.unit Z.ringCatSheaf)
  have : Epi (normalizationQuotientπ ξ) := by unfold normalizationQuotientπ; infer_instance
  exact chart_rank k (D := Γ(quotient J, V)) (E := Γ(quotient I, V))
    (Q := Γ(normalizationQuotient ξ, V)) (C := Γ(Z, ξ ⁻¹ᵁ V)) h (g J) (g I) π
    (J.subschemeι_app_surjective ⟨V, hv⟩) (I.subschemeι_app_surjective ⟨V, hv⟩)
    (QuasicoherentLocal.surjective_app_of_epi (normalizationQuotientπ ξ) V hv)
    ((J.ker_subschemeι_app ⟨V, hv⟩).trans hd) (I.ker_subschemeι_app ⟨V, hv⟩)
    (Stacks.Algebraization.affine_sections_cokernel_exact (structureToPushforward ξ) ⟨V, hv⟩) hf

private theorem quotient_finite (I : Y.IdealSheafData) [IsFinite (I.subschemeι ≫ y)] :
    Module.Finite K ((relativeGlobalSections y).obj (quotient I)) := by
  exact RingHom.Finite.comp (I.subschemeι ≫ y).finite_appTop
    (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).2)

private theorem quotient_rank (I : Y.IdealSheafData) [IsFinite (I.subschemeι ≫ y)]
    [Flat (I.subschemeι ≫ y)] (x : Spec (.of K)) :
    Module.finrank K ((relativeGlobalSections y).obj (quotient I)) = (I.subschemeι ≫ y).finrank x := by
  rw [FiniteEtale.homFinrank_eq_coordinateFinrank _ x]
  rfl

open Scheme.IdealSheafData

private theorem refined_chart (h : IsBoundedMap ξ J I) (x : Y) (O : Y.Opens) (ho : x ∈ O) :
    ∃ V : Y.affineOpens, x ∈ V.1 ∧ V.1 ≤ O ∧ ∃ d,
      J.ideal V = Ideal.span {d} ∧ IsBounded (ξ.app V.1).hom d (I.ideal V) := by
  have := h.affine
  obtain ⟨U, hx, d, hd, hb⟩ := h.chart x
  obtain ⟨V, hv, hxv, he⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := U.1 ⊓ O) ⟨hx, ho⟩
  have i : V ≤ U.1 := he.trans inf_le_left
  have hr : J.ideal ⟨V, hv⟩ = Ideal.span {(Y.presheaf.map (homOfLE i).op).hom d} := by
    rw [← J.map_ideal' (V := U) (homOfLE i).op, hd, Ideal.map_span, Set.image_singleton]
  refine ⟨⟨V, hv⟩, hxv, he.trans inf_le_right, _, hr, ?_⟩
  obtain ⟨_, hs⟩ := isPushout_app (IsPullback.id_horiz ξ) U.2 hv i
  rw [← I.map_ideal' (V := U) (homOfLE i).op]
  refine (hb.pushout hs (regular_of_le_span h.cartier _ hr.le)).2.2 ?_
  apply regular_of_le_span h.cartier_comap ⟨_, hv.preimage ξ⟩
  rw [ideal_comap_app ⟨V, hv⟩, hr, Ideal.map_span, Set.image_singleton]
  exact le_rfl

private theorem supported (I : Y.IdealSheafData) : stalkSupport (quotient I) ⊆ I.support := by
  rw [quotient, stalkSupport_pushforward _ (IsClosedImmersion.isClosedEmbedding _),
    ← I.range_subschemeι]
  exact Set.image_subset_range _ _

private theorem decompose (S : Finset Y) (hc : ∀ x ∈ S, IsClosed ({x} : Set Y))
    (V : Y → Y.Opens) (hv : ∀ x ∈ S, x ∈ V x) (he : ∀ x ∈ S, ∀ z ∈ S, z ∈ V x → z = x)
    (G : Y.Modules) (hs : stalkSupport G ⊆ S) :
    Nonempty (((relativeGlobalSections y).obj G) ≃ₗ[K] (∀ x : S, localSections y G (V x))) :=
  ⟨LinearEquiv.ofBijective _ (sectionsRestrictPi_bijective y G S hc hs V hv he)⟩

/-- The defect is the difference between the degrees of the denominator and numerator
subschemes. This uses only the local bound and finiteness. -/
theorem degree_identity [IsFinite ξ] (h : IsBoundedMap ξ J I)
    [IsFinite (J.subschemeι ≫ y)] [Flat (J.subschemeι ≫ y)]
    [IsFinite (I.subschemeι ≫ y)] [Flat (I.subschemeι ≫ y)] (a : Spec (.of K)) :
    serreDelta y ξ + (I.subschemeι ≫ y).finrank a = (J.subschemeι ≫ y).finrank a := by
  classical
  have hArt : IsLocallyArtinian J.subscheme := IsLocallyArtinian.of_locallyQuasiFinite (J.subschemeι ≫ y)
  have ht : (Set.univ : Set J.subscheme).Finite := by
    refine ((J.subschemeι ≫ y).finite_preimage_singleton a).subset fun z _ => ?_
    exact Subsingleton.elim _ _
  have hs : (J.support : Set Y).Finite := by
    rw [← J.range_subschemeι, ← Set.image_univ]
    exact ht.image _
  let S := hs.toFinset
  have es : (S : Set Y) = J.support := hs.coe_toFinset
  have hc : ∀ x ∈ S, IsClosed ({x} : Set Y) := by
    intro x hx
    have : x ∈ (S : Set Y) := hx
    rw [es, ← J.range_subschemeι] at this
    obtain ⟨z, rfl⟩ := this
    simpa using (IsClosedImmersion.isClosedEmbedding J.subschemeι).isClosedMap _
      (isClosed_singleton (X := J.subscheme) (x := z))
  have ho (x : Y) : IsClosed ((S.erase x : Finset Y) : Set Y) :=
    isClosed_finset_of_isClosed_singleton _ fun z hz => hc z (Finset.mem_of_mem_erase hz)
  let O (x : Y) : Y.Opens := ⟨_, (ho x).isOpen_compl⟩
  choose U hm hu hb using fun x => refined_chart h x (O x) (by
    change x ∉ S.erase x
    simp)
  let V (x : Y) := (U x).1
  have hv : ∀ x ∈ S, x ∈ V x := fun x _ => hm x
  have he : ∀ x ∈ S, ∀ z ∈ S, z ∈ V x → z = x := fun x _ z hz hzv =>
    Classical.byContradiction fun hne => (hu x hzv) (Finset.mem_erase.mpr ⟨hne, hz⟩)
  have hsQ : stalkSupport (normalizationQuotient ξ) ⊆ S := by
    rw [es]
    intro x hx
    by_contra hn
    have : IsIso (ξ ∣_ denominatorOpen J) := h.isIso_restrict _
      ((disjoint_support_iff_comap_ι_eq_top J _).mp (Set.disjoint_left.mpr fun _ hv hs => hv hs))
    apply NormalizationQuotient.outside_support ξ (denominatorOpen J) x hn
    rw [range_subschemeι, NormalizationQuotient.supportIdeal,
      ← Scheme.Modules.supp_eq_support_schemeTheoreticSupport,
      SheafOfModules.mem_supp_iff_nontrivial_stalk]
    exact mem_stalkSupport_iff_nontrivial.mp hx
  obtain ⟨eQ⟩ := decompose y S hc V hv he _ hsQ
  obtain ⟨eJ⟩ := decompose y S hc V hv he (quotient J) (by rw [es]; exact supported _)
  obtain ⟨eI⟩ := decompose y S hc V hv he (quotient I) (by
    rw [es]; exact (supported _).trans (support_antitone h.le))
  have hJ := quotient_finite y J
  have hI := quotient_finite y I
  have := Module.Finite.of_surjective eJ.toLinearMap eJ.surjective
  have hfJ : ∀ x : S, Module.Finite K (localSections y (quotient J) (V x)) :=
    Module.Finite.of_pi (fun x : S => localSections y (quotient J) (V x))
  have := Module.Finite.of_surjective eI.toLinearMap eI.surjective
  have hfI : ∀ x : S, Module.Finite K (localSections y (quotient I) (V x)) :=
    Module.Finite.of_pi (fun x : S => localSections y (quotient I) (V x))
  have hr (x : S) := local_rank y (ξ := ξ) (I := I) (J := J) (V x) (U x).2 (hb x) (hfJ x)
  have hfQ : ∀ x : S, Module.Finite K (localSections y (normalizationQuotient ξ) (V x)) :=
    fun x => (hr x).1
  change Module.finrank K ((relativeGlobalSections y).obj (normalizationQuotient ξ)) + _ = _
  rw [← quotient_rank y I a, ← quotient_rank y J a, eQ.finrank_eq, eI.finrank_eq, eJ.finrank_eq,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => (hr x).2

open scoped nonZeroDivisors
open Langlands.GroupScheme.Dilatation

private theorem normal_extension {R C : Type u} [CommRing R] [CommRing C]
    [Algebra R C] [Module.Finite R C] (hn : IsIntegrallyClosed R)
    {d : R} {L : Ideal R} (hd : d ∈ R⁰) (h : IsBounded (algebraMap R C) d L) :
    L ≤ Ideal.span {d} := by
  let g := algebraMap R (FractionRing R)
  have hu : IsUnit (g d) := IsLocalization.map_units (FractionRing R) (⟨d, hd⟩ : R⁰)
  have hle : L ≤ numeratorIdeal g d := by
    rw [numeratorIdeal, Ideal.span_singleton_eq_top.mpr hu, Ideal.comap_top]
    exact le_top
  obtain ⟨φ, hφ, -⟩ := (h.existsUnique_lift g hu.isRegular.left).mpr hle
  let ψ : C →ₐ[R] FractionRing R := { φ with commutes' := DFunLike.congr_fun hφ }
  intro b hb
  obtain ⟨z, hz⟩ := mem_numeratorIdeal.mp (h.numerators.ge hb)
  have hi : IsIntegral R (ψ z) := (show IsIntegral R z from Algebra.IsIntegral.isIntegral z).map ψ
  obtain ⟨r, he⟩ := (isIntegrallyClosed_iff (FractionRing R)).mp hn hi
  refine Ideal.mem_span_singleton.mpr ⟨r, IsFractionRing.injective R (FractionRing R) ?_⟩
  have eq := congrArg ψ hz
  rw [map_mul, ψ.commutes, ψ.commutes] at eq
  rw [map_mul, he]
  exact eq

private theorem normal_bound {R : Type u} [CommRing R] [IsNoetherianRing R]
    (hn : IsNormalRing R) {d : R} {L : Ideal R} (hr : IsLeftRegular d)
    (hd : d ∈ L) (hs : L ^ 2 ≤ Ideal.span {d} * L) : L ≤ Ideal.span {d} := by
  have hd' : d ∈ R⁰ := isRegular_iff_mem_nonZeroDivisors.mp (isLeftRegular_iff_isRegular.mp hr)
  have h := isBounded_coordinateAlgebra hd' hd hs
  have : Module.Finite R (coordinateAlgebra d L) := h.finite (IsNoetherian.noetherian L)
  exact normal_extension (C := coordinateAlgebra d L) hn.isIntegrallyClosed hd' h

/-- A bounded map from a normal scheme realizes the largest numerator ideal. -/
theorem maximal [IsLocallyNoetherian Z] [IsNormal Z] (h : IsBoundedMap ξ J I)
    {L : Y.IdealSheafData} (hL : IsNumeratorIdeal J L) : L ≤ I := by
  rw [← h.numerator, le_map_iff_comap_le]
  have hle := comap_mono ξ hL.2.1
  have hs := comap_mono ξ hL.2.2
  dsimp only at hs
  rw [comap_pow, comap_mul] at hs
  choose U hx d hd hr using Picard.RelativeEffectiveCartierLocus.hasLocalEquation_of_isEffectiveCartierIdeal
    h.cartier_comap
  refine le_of_iSup_eq_top U (eq_top_iff.mpr fun x _ => ?_) fun x => ?_
  · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
  have hm := hle (U x)
  have hs' := hs (U x)
  rw [ideal_pow, Pi.pow_apply, ideal_mul, Pi.mul_apply, hd] at hs'
  rw [hd] at hm ⊢
  have : IsNoetherianRing Γ(Z, (U x).1) := IsLocallyNoetherian.component_noetherian (U x)
  have hn : ∀ V : Z.affineOpens, IsNormalRing Γ(Z, V.1) :=
    ((isNormal_tfae Z).out 1 2).mp ‹IsNormal Z›
  exact normal_bound (hn (U x)) (hr x)
    (hm (Ideal.mem_span_singleton_self _)) hs'

end Langlands.AlgebraicGeometry.SerreDelta
