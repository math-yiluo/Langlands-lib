import Langlands.AbelianScheme.PointedGenusZeroSemistableModelStatement
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import WeilConjectures.AlgebraicGeometry.Curve.RiemannRoch
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.Line
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.LineSmooth

/-! # The projective-line model of a pointed genus-zero curve -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

private theorem projectiveLine_isSemistableCurve (S : Scheme.{u}) :
    IsSemistableCurve (ProjectiveLine S ↘ S) := by
  let f := ProjectiveLine S ↘ S
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  refine ⟨inferInstanceAs (IsProper f), inferInstanceAs (Flat f), ?_⟩
  intro s
  let k := AlgebraicClosure (S.residueField s)
  let g : Spec (.of k) ⟶ S := geometricPointAt S s
  let p := pullback.snd f g
  let h := ProjectiveSpace.isPullback_map (ULift.{u} (Fin 2)) g
  have : ConnectedSpace (↥(Limits.pullback f g)) :=
    (Scheme.homeoOfIso h.isoPullback).connectedSpace_iff.mp inferInstance
  have : SmoothOfRelativeDimension 1 p :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback f g) inferInstance
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have : GeometricallyReduced p := Smooth.geometricallyReduced p
  have : IsReduced (Limits.pullback f g) :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian p
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · exact_mod_cast topologicalKrullDim_eq_of_smoothOfRelativeDimension p 1
  · intro y
    apply Or.inl
    exact (Scheme.Hom.mem_smoothLocus (f := p)).mp (by simp [p.smoothLocus_eq_top])

private theorem projectiveLine_hasNormalStalks (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] :
    Langlands.AlgebraicGeometry.HasNormalStalks (ProjectiveLine (Spec (.of R))) := by
  let S := Spec (.of R)
  let e := AffineSpace.SpecIso PUnit.{u + 1} (.of R)
  have onChart (j : AffineSpace PUnit.{u + 1} S ⟶ ProjectiveLine S)
      [IsOpenImmersion j] (y : j.opensRange) :
      IsDomain ((ProjectiveLine S).presheaf.stalk y.1) ∧
        IsIntegrallyClosed ((ProjectiveLine S).presheaf.stalk y.1) := by
    obtain ⟨a, ha⟩ := y.2
    obtain ⟨b, rfl⟩ := e.inv.surjective a
    rw [← ha]
    let j' := e.inv ≫ j
    have hb := Langlands.AlgebraicGeometry.spec_hasNormalStalks
      (.of (MvPolynomial PUnit.{u + 1} R)) b
    let iso := (asIso (j'.stalkMap b)).commRingCatIsoToRingEquiv
    have : IsIntegrallyClosed _ := hb.2
    exact ⟨iso.toMulEquiv.isDomain_iff.mpr hb.1, IsIntegrallyClosed.of_equiv iso.symm⟩
  intro x
  have hx : x ∈ (ProjectiveLine.affineChart S).opensRange ⊔
      (ProjectiveLine.infinityChart S).opensRange := by
    rw [ProjectiveLine.opensRange_affineChart_sup_opensRange_infinityChart]
    trivial
  rcases Opens.mem_sup.mp hx with hx | hx
  · exact onChart (ProjectiveLine.affineChart S) ⟨x, hx⟩
  · exact onChart (ProjectiveLine.infinityChart S) ⟨x, hx⟩

open Scheme.Modules in
/-- A basis of a two-dimensional space of global sections of a very ample module
gives a closed immersion into the projective line. -/
private theorem exists_closedImmersion_projectiveLine {k : Type u} [Field k]
    {C : Scheme.{u}} [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    (L : C.Modules) [L.IsInvertible] (hL : IsVeryAmple (C ↘ Spec (.of k)) L)
    (hdim : L.finrankH k 0 = 2) :
    ∃ φ : C ⟶ ProjectiveLine (Spec (.of k)), IsClosedImmersion φ ∧
      φ ≫ ProjectiveLine (Spec (.of k)) ↘ Spec (.of k) = C ↘ Spec (.of k) := by
  classical
  let S := Spec (.of k)
  let c := C ↘ S
  let m := ULift.{u} (Fin 2)
  have : FiniteDimensional k (L.H 0) := FiniteDimensional.of_finrank_pos (by
    change 0 < L.finrankH k 0
    omega)
  have := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible L
  let basis : Module.Basis m k (L.H 0) :=
    (Module.finBasisOfFinrankEq k (L.H 0) hdim).reindex Equiv.ulift.symm
  let v : m → Γ(L, ⊤) := fun j ↦ H.zeroLinearEquiv L (basis j)
  obtain ⟨n, i, _, hi, hiS, ⟨e⟩⟩ := hL
  have htop : (⊤ : C.Opens) ≤ i ⁻¹ᵁ ⊤ := by simp
  let t (l : n) : Γ(L, i ⁻¹ᵁ ⊤) :=
    e.hom.app _ (pullbackSection i (ProjectiveSpace.twistOneSection n S l))
  let w (l : n) : Γ(L, ⊤) := L.presheaf.map (homOfLE htop).op (t l)
  have hw (l : n) : e.hom.app _ (pullbackSection i (ProjectiveSpace.twistOneSection n S l)) =
      L.presheaf.map (homOfLE (le_top : i ⁻¹ᵁ ⊤ ≤ ⊤)).op (w l) := by
    exact ((presheaf_map_homOfLE_map_homOfLE htop le_top (t l)).trans
      (presheaf_map_id_apply _ (t l))).symm
  let a (l : n) (r : m) : Γ(S, ⊤) :=
    (Scheme.ΓSpecIso (.of k)).inv (basis.repr ((H.zeroLinearEquiv L).symm (w l)) r)
  have hlin (l : n) : w l = ∑ r, c.appTop (a l r) • v r := by
    let z := (H.zeroLinearEquiv L).symm (w l)
    have he := congrArg (H.zeroLinearEquiv L) (basis.sum_repr z)
    rw [map_sum, LinearEquiv.apply_symm_apply] at he
    refine he.symm.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [smul_H_eq_globalSectionsRingHom_smul, LinearEquiv.map_smul]
    rfl
  have hcover : ⨆ r, generatingLocus (v r) = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨l, hl⟩ := Opens.mem_iSup.mp
      ((ProjectiveSpace.iSup_standardOpen n S).ge (Set.mem_univ (i x)))
    have hgen : GeneratesAt (w l) x := by
      rw [← mem_generatingLocus,
        ProjectiveSpace.generatingLocus_eq_preimage_standardOpen e.hom hw l]
      exact hl
    obtain ⟨W, hxW, _, t, ht⟩ := exists_isFreeGenerator L (x := x) (W := ⊤) trivial
    let res := L.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op
    let b (r : m) : Γ(C, W.1) := ht.coeff (res (v r))
    have hb (r : m) : res (v r) = b r • t := (ht.coeff_smul _).symm
    let d (r : m) : Γ(C, W.1) := C.presheaf.map (homOfLE le_top).op (c.appTop (a l r))
    have hsum : res (w l) = (∑ r, d r * b r) • t := by
      change L.presheaf.map _ (w l) = _
      rw [hlin, map_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Scheme.Modules.map_smul, show L.presheaf.map _ (v r) = b r • t from hb r, smul_smul]
    have hmem := mem_basicOpen_of_generatesAt ht hsum hxW hgen
    have hle (s : Finset m) : C.basicOpen (∑ r ∈ s, d r * b r) ≤
        ⨆ r ∈ s, C.basicOpen (b r) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert r s hr ih =>
        rw [Finset.sum_insert hr]
        refine (C.basicOpen_add_le _ _).trans (sup_le ?_ (ih.trans ?_))
        · rw [C.basicOpen_mul]
          exact inf_le_right.trans (le_iSup₂_of_le r (Finset.mem_insert_self r s) le_rfl)
        · exact iSup₂_le fun j hj ↦ le_iSup₂_of_le j (Finset.mem_insert_of_mem hj) le_rfl
    obtain ⟨r, hr⟩ := Opens.mem_iSup.mp (hle Finset.univ hmem)
    obtain ⟨_, hr⟩ := Opens.mem_iSup.mp hr
    exact Opens.mem_iSup.mpr ⟨r, generatesAt_of_mem_basicOpen ht (hb r) hr⟩
  obtain ⟨φ, hφ, ε, hε, hsections⟩ := ProjectiveSpace.exists_hom_twistRestrict v
    (fun r ↦ generatingLocus (v r)) (fun r ↦ isFreeGenerator_generatingLocus (v r)) c hcover
  have : Mono i := ((IsClosedImmersion.iff_isFinite_and_mono i).mp hi).2
  have : Mono φ := ProjectiveSpace.mono_of_eq_sum_smul ε hsections e.hom hw hφ hlin hiS
  have : IsProper (φ ≫ ProjectiveLine S ↘ S) := by
    rw [hφ]
    infer_instance
  have : IsProper φ := IsProper.of_comp φ (ProjectiveLine S ↘ S)
  have : LocallyOfFiniteType φ := locallyOfFiniteType_of_comp φ (ProjectiveLine S ↘ S)
  have : IsFinite φ := IsFinite.of_isProper_of_locallyQuasiFinite φ
  exact ⟨φ, (IsClosedImmersion.iff_isFinite_and_mono φ).mpr ⟨inferInstance, inferInstance⟩, hφ⟩

/-- A rational point on a smooth proper genus-zero curve defines a degree-one
line bundle, whose complete linear system identifies the curve with the projective line. -/
private theorem pointedGenusZero_projectiveLine {k : Type u} [Field k] {C : Scheme.{u}}
    (c : C ⟶ Spec (.of k)) (hc : IsSmoothProperCurve c) (hg : c.genus = 0)
    (s : Spec (.of k) ⟶ C) (hs : s ≫ c = 𝟙 _) :
    ∃ e : C ≅ ProjectiveLine (Spec (.of k)),
      e.hom ≫ ProjectiveLine (Spec (.of k)) ↘ Spec (.of k) = c := by
  let : C.Over (Spec (.of k)) := ⟨c⟩
  obtain ⟨hsmooth, hproper, hconn⟩ := hc
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of k)) := hsmooth
  have : IsProper (C ↘ Spec (.of k)) := hproper
  have : GeometricallyConnected (C ↘ Spec (.of k)) := hconn
  have : Smooth (C ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 _
  have : GeometricallyIntegral (C ↘ Spec (.of k)) :=
    GeometricallyIntegral.of_smooth_of_geometricallyConnected _
  have : Scheme.GlobalSectionsBijective k C :=
    Scheme.GlobalSectionsBijective.of_geometricallyIntegral
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of k))
  have hgenus : Scheme.arithmeticGenus k C = 0 :=
    (Scheme.genus_eq_arithmeticGenus (k := k) (X := C)).symm.trans hg
  let point : c.fieldPoints k := ⟨s, by simpa using hs⟩
  have hJ : s.ker.IsInvertible := Scheme.Hom.isInvertible_ker_fieldPoints point
  let L : C.Modules := s.ker.toModulesᵛ
  have : L.IsInvertible := hJ.isInvertible_dual_toModules
  have hdegree : L.degree k = 1 := hJ.degree_dual_toModules_eq_one
    (c.finrankΓ_subschemeι_ker_fieldPoints point)
  have hdim : L.finrankH k 0 = 2 := by
    have hh := Scheme.finrankH_zero_eq (k := k) L (by omega)
    omega
  let K := AlgebraicClosure k
  let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let Cbar := Limits.pullback (C ↘ Spec (.of k)) g
  let cbar := Cbar ↘ Spec (.of K)
  let Lbar := (Scheme.Modules.pullback (pullback.fst (C ↘ Spec (.of k)) g)).obj L
  have : SmoothOfRelativeDimension 1 cbar := Scheme.smoothOfRelativeDimension_baseChange K 1
  have : IsProper cbar := Scheme.isProper_baseChange K
  have : Scheme.GlobalSectionsBijective K Cbar := Scheme.GlobalSectionsBijective.pullback K
  have hdbar : Lbar.degree K = 1 := (Scheme.Modules.degree_pullback k K L).trans hdegree
  have hgbar : Scheme.arithmeticGenus K Cbar = 0 :=
    (Scheme.arithmeticGenus_pullback K).trans hgenus
  have hample : IsVeryAmple cbar Lbar :=
    Scheme.isVeryAmple_of_degree (k := K) (X := Cbar) Lbar (by simp [hgbar, hdbar])
  obtain ⟨φ, hφ, hφc⟩ := exists_closedImmersion_projectiveLine L
    (IsVeryAmple.of_pullback c K L hample) hdim
  have hCdim : topologicalKrullDim C = 1 := by
    exact_mod_cast topologicalKrullDim_eq_of_smoothOfRelativeDimension c 1
  have hgeneric : ¬ IsClosed ({genericPoint C} : Set C) := by
    intro hclosed
    have hu := hclosed.closure_eq.symm.trans (genericPoint_closure C)
    have : Subsingleton C := Set.subsingleton_univ_iff.mp (hu ▸ Set.subsingleton_singleton)
    have h := topologicalKrullDim_zero_of_discreteTopology C
    rw [hCdim] at h
    exact (not_le_of_gt zero_lt_one) h
  have himage : ¬ IsClosed ({φ (genericPoint C)} : Set (ProjectiveLine (Spec (.of k)))) := by
    intro h
    apply hgeneric
    exact φ.isClosedEmbedding.isClosed_iff_image_isClosed.mpr (by simpa using h)
  have hη := Scheme.eq_genericPoint_of_not_isClosed (topologicalKrullDim_projectiveLine_le_one k) himage
  have : AlgebraicGeometry.Surjective φ := by
    constructor
    have hr := φ.isClosedEmbedding.isClosed_range.closure_eq
    have hsubset : ({genericPoint (ProjectiveLine (Spec (.of k)))} : Set _) ⊆ Set.range φ := by
      simpa using ⟨genericPoint C, hη⟩
    have hall := closure_mono hsubset
    rw [genericPoint_closure, hr] at hall
    exact fun y ↦ hall (Set.mem_univ y)
  have : IsIso φ := isIso_of_isClosedImmersion_of_surjective φ
  exact ⟨asIso φ, hφc⟩

/-- Pointed semistable reduction in genus zero, with the projective line as the model. -/
theorem pointedGenusZeroSemistableModel : PointedGenusZeroSemistableModelStatement.{u} := by
  intro R K _ _ _ _ _ _ C c hc hg hpoint
  obtain ⟨s, hs⟩ := hpoint
  obtain ⟨e, he⟩ := pointedGenusZero_projectiveLine c hc hg s hs
  let g := Spec.algebraMap R K
  let m := ProjectiveSpace.map (ULift.{u} (Fin 2)) g
  refine ⟨ProjectiveLine (Spec (.of R)), ProjectiveLine (Spec (.of R)) ↘ Spec (.of R),
    e.hom ≫ m, projectiveLine_isSemistableCurve _, projectiveLine_hasNormalStalks R, ?_⟩
  exact (ProjectiveSpace.isPullback_map (ULift.{u} (Fin 2)) g).of_iso' e
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [m]) (by simpa using he) (by simp) (by simp [g])

end Langlands.AbelianScheme
