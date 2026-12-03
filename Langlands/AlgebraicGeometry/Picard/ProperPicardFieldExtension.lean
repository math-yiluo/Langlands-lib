import Langlands.AlgebraicGeometry.Modules.FieldGlobalFunctionsAlgebra
import Langlands.AlgebraicGeometry.Modules.LineBundleFrameOpen
import Langlands.AlgebraicGeometry.Modules.LineBundleSectionSupport
import Langlands.AlgebraicGeometry.Modules.SectionPullbackBridge
import Langlands.AlgebraicGeometry.Modules.TensorContractionSections
import Langlands.AlgebraicGeometry.Modules.TensorSectionGenerationLocusProof
import Langlands.AlgebraicGeometry.Picard.FieldPicardFunctorRepresentabilityProof
import Langlands.AlgebraicGeometry.Picard.LineBundleDualEvaluation
import Mathlib.RingTheory.Artinian.Algebra
import WeilConjectures.AlgebraicGeometry.Picard.Group

/-! # Picard groups of proper schemes under extension of the ground field -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.AlgebraicGeometry.Modules Langlands.AlgebraicGeometry.Modules.DerivedSections
open scoped TensorProduct ChangeOfRings

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry.Picard

private theorem exists_isUnit_of_span_pairings {A P Q : Type*} [CommRing A]
    [Finite (MaximalSpectrum A)] [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]
    (b : P →ₗ[A] Q →ₗ[A] A)
    (h : Ideal.span (Set.range fun x : P × Q ↦ b x.1 x.2) = ⊤) :
    ∃ x y, IsUnit (b x y) := by
  classical
  let J := MaximalSpectrum A
  letI : Fintype J := Fintype.ofFinite J
  let q (j : J) := Ideal.Quotient.mk j.asIdeal
  have hw (j : J) : ∃ x y, q j (b x y) ≠ 0 := by
    by_contra! hzero
    have hl : Ideal.span (Set.range fun x : P × Q ↦ b x.1 x.2) ≤ j.asIdeal :=
      Ideal.span_le.mpr (by
        rintro _ ⟨⟨x, y⟩, rfl⟩
        exact Ideal.Quotient.eq_zero_iff_mem.mp (hzero x y))
    exact j.isMaximal.ne_top (top_unique (h ▸ hl))
  choose x y hxy using hw
  have hc' (i : J) : ∃ r : A, ∀ j : J, q j r = if i = j then 1 else 0 := by
    let v (j : J) : A ⧸ j.asIdeal := if i = j then 1 else 0
    obtain ⟨z, hz⟩ := Ideal.quotientInfToPiQuotient_surj
      (I := fun j : J ↦ j.asIdeal) (fun _ _ hij ↦ MaximalSpectrum.isCoprime_of_ne hij) v
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨r, fun j ↦ congrFun hz j⟩
  choose c hc using hc'
  let s : P := ∑ j : J, c j • x j
  let t : Q := ∑ j : J, c j • y j
  have hleft (j : J) (z : Q) : q j (b s z) = q j (b (x j) z) := by
    change q j (b.flip z s) = q j (b.flip z (x j))
    change q j (b.flip z (∑ i : J, c i • x i)) = _
    simp only [map_sum, map_smul, smul_eq_mul, map_mul, hc]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · simp
  have hright (j : J) (z : P) : q j (b z t) = q j (b z (y j)) := by
    change q j (b z (∑ i : J, c i • y i)) = _
    simp only [map_sum, map_smul, smul_eq_mul, map_mul, hc]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · simp
  refine ⟨s, t, Ideal.span_singleton_eq_top.mp ?_⟩
  by_contra hs
  obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal _ hs
  let j : J := ⟨I, hI⟩
  have hz : q j (b s t) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (hle (Ideal.subset_span (Set.mem_singleton _)))
  exact hxy j (by rw [← hright j (x j), ← hleft j t, hz])

private theorem apply_eq_zero_of_span {A B P : Type*} [CommRing A] [CommRing B]
    [AddCommGroup P] [Module A P] (q : A →+* B) (b : P →ₗ[A] A) {S : Set P}
    (hS : Submodule.span A S = ⊤) (h : ∀ x ∈ S, q (b x) = 0) (x : P) : q (b x) = 0 := by
  have hx : x ∈ Submodule.span A S := by rw [hS]; trivial
  refine Submodule.span_induction (p := fun y _ ↦ q (b y) = 0) h (by simp) ?_ ?_ hx
  · intro y z _ _ hy hz
    simp [hy, hz]
  · intro a y _ hy
    simp [smul_eq_mul, hy]

/-- Evaluation of a tensor pairing on two global sections, linear in each section over
the ring of global functions. -/
def sectionPairing {X : Scheme.{u}} {M N : X.Modules}
    (e : tensorObj M N ⟶ structureSheaf X) :
    Γ(M, ⊤) →ₗ[Γ(X, ⊤)] Γ(N, ⊤) →ₗ[Γ(X, ⊤)] Γ(X, ⊤) := by
  let l : Γ(tensorObj M N, ⊤) →ₗ[Γ(X, ⊤)] Γ(X, ⊤) :=
    { toFun := fun x ↦ e.app ⊤ x
      map_add' := fun x y ↦ map_add (e.app ⊤).hom x y
      map_smul' := fun a x ↦ e.app_smul a x }
  refine
    { toFun := fun s ↦
        { toFun := fun t ↦ l (pureSection M N ⊤ s t)
          map_add' := fun t t' ↦
            (congrArg l (BiCech.tsec_add_right s t t')).trans (l.map_add _ _)
          map_smul' := fun a t ↦
            (congrArg l (BiCech.tsec_smul_right a s t)).trans (l.map_smul a _) }
      map_add' := fun s s' ↦ LinearMap.ext fun t ↦
        (congrArg l (BiCech.tsec_add_left s s' t)).trans (l.map_add _ _)
      map_smul' := fun a s ↦ LinearMap.ext fun t ↦
        (congrArg l (BiCech.tsec_smul a s t)).trans (l.map_smul a _) }

private theorem span_sectionPullback_eq_top
    {k K : Type u} [Field k] [Field K] [Algebra k K] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p] (r : Y ⟶ Spec (.of K)) (g : Y ⟶ X)
    [IsAffineHom g] (h : IsPullback g r p (Spec.algebraMap k K)) (L : LineBundle X) :
    Submodule.span Γ(Y, ⊤) (Set.range (pullbackSection g L.obj)) = ⊤ := by
  let φ : CommRingCat.of k ⟶ CommRingCat.of K := CommRingCat.ofHom (algebraMap k K)
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have hflat : φ.hom.Flat := RingHom.Flat.of_isField (Field.toIsField k) φ.hom
  let E := CechResolution.lineBundleSectionsScalarBaseChangeIso φ p r g h.w L h hflat
  let S := Submodule.span Γ(Y, ⊤) (Set.range (pullbackSection g L.obj))
  haveI : IsIso E.hom := inferInstance
  apply top_unique
  intro z hz
  obtain ⟨w, hw⟩ := (ConcreteCategory.bijective_of_isIso E.hom).surjective
    (show (relativeGlobalSections r).obj ((Scheme.Modules.pullback g).obj L.obj) from z)
  change z ∈ S
  rw [← hw]
  clear hw hz z
  induction w using TensorProduct.inductionOn with
  | tmul a s =>
    have he := scalarSectionsBaseChangeMap_one_tmul φ p r g h.w L.obj s
    have ht : a ⊗ₜ[k,φ.hom] s = (show K from a) • ((1 : K) ⊗ₜ[k,φ.hom] s :
        (ModuleCat.extendScalars φ.hom).obj ((relativeGlobalSections p).obj L.obj)) := by
      rw [ModuleCat.ExtendScalars.smul_tmul, mul_one]
    rw [ht, map_smul]
    change (structureRingHom r).hom a • (show Γ((Scheme.Modules.pullback g).obj L.obj, ⊤)
      from E.hom ((1 : K) ⊗ₜ[k,φ.hom] s)) ∈ S
    apply S.smul_mem
    exact Submodule.subset_span ⟨s, (pullbackSection_eq_sectionPullback g L.obj s).trans he.symm⟩
  | add w w' hw hw' =>
    rw [map_add]
    exact S.add_mem hw hw'

private def pullbackPairingIso {X Y : Scheme.{u}} (g : Y ⟶ X) {M N : X.Modules}
    (ε : tensorObj M N ≅ structureSheaf X) :
    tensorObj ((Scheme.Modules.pullback g).obj M) ((Scheme.Modules.pullback g).obj N) ≅
      structureSheaf Y :=
  letI := pullbackTensorComparisonIsIso g
  (asIso ((pullbackTensorComparison g).app (M, N))).symm ≪≫
    (Scheme.Modules.pullback g).mapIso ε ≪≫ pullbackUnitIso g

private theorem tensorRightUnitor_inv_app {X : Scheme.{u}} (M : X.Modules) (s : Γ(M, ⊤)) :
    (tensorRightUnitor M).inv.app ⊤ s = pureSection M (structureSheaf X) ⊤ s (1 : Γ(X, ⊤)) := by
  haveI : IsIso ((tensorRightUnitor M).hom.app ⊤) :=
    Scheme.Modules.Hom.isIso_iff_isIso_app.mp (inferInstance : IsIso (tensorRightUnitor M).hom) ⊤
  apply (ConcreteCategory.bijective_of_isIso ((tensorRightUnitor M).hom.app ⊤)).1
  change (((tensorRightUnitor M).inv.app ⊤) ≫ ((tensorRightUnitor M).hom.app ⊤)) s = _
  rw [tensorRightUnitor_pureSection, one_smul, ← Scheme.Modules.Hom.comp_app,
    Iso.inv_hom_id, Scheme.Modules.Hom.id_app] <;> rfl

private theorem exists_pairing_eq_one_of_trivial_right {X : Scheme.{u}} {M N : X.Modules}
    (ε : tensorObj M N ≅ structureSheaf X) (e : N ≅ structureSheaf X) :
    ∃ (s : Γ(M, ⊤)) (t : Γ(N, ⊤)), sectionPairing ε.hom s t = 1 := by
  let d := (tensorRightUnitor M).symm ≪≫ (tensorFunctor X).mapIso ((Iso.refl M).prod e.symm) ≪≫ ε
  let s := d.inv.app ⊤ (1 : Γ(X, ⊤))
  let t := e.inv.app ⊤ (1 : Γ(X, ⊤))
  have hp := tensorRightUnitor_inv_app M s
  have he : (tensorMap (𝟙 M) e.inv).app ⊤
        (pureSection M (structureSheaf X) ⊤ s (1 : Γ(X, ⊤))) = pureSection M N ⊤ s t := by
    simpa only [t, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] using
      tensorMap_pureSection (𝟙 M) e.inv ⊤ s (1 : Γ(X, ⊤))
  refine ⟨s, t, ?_⟩
  change ε.hom.app ⊤ (pureSection M N ⊤ s t) = (1 : Γ(X, ⊤))
  rw [← he, ← hp]
  change (d.inv.app ⊤ ≫ d.hom.app ⊤) (1 : Γ(X, ⊤)) = (1 : Γ(X, ⊤))
  rw [← Scheme.Modules.Hom.comp_app, d.inv_hom_id, Scheme.Modules.Hom.id_app] <;> rfl

private theorem tensorSection_eq_pureSection {X : Scheme.{u}} (M N : X.Modules)
    (s : Γ(M, ⊤)) (t : Γ(N, ⊤)) : tensorSection M N s t = pureSection M N ⊤ s t := by
  have hu : (tensorLeftUnitor (structureSheaf X)).inv.app ⊤ (1 : Γ(X, ⊤)) =
      pureSection (structureSheaf X) (structureSheaf X) ⊤ (1 : Γ(X, ⊤)) (1 : Γ(X, ⊤)) := by
    have h : tensorLeftUnitor (structureSheaf X) = tensorRightUnitor (structureSheaf X) :=
      Iso.ext (tensorUnitors_equal X)
    rw [h]
    exact tensorRightUnitor_inv_app _ _
  simpa [sectionHom_app_one, hu, Scheme.Modules.Hom.comp_app, tensorMap_pureSection] using
    tensorSection_restrict M N s t ⊤

private theorem pullbackPairing_app {X Y : Scheme.{u}} (g : Y ⟶ X) {M N : X.Modules}
    (ε : tensorObj M N ≅ structureSheaf X) (s : Γ(M, ⊤)) (t : Γ(N, ⊤)) :
    sectionPairing (pullbackPairingIso g ε).hom
      (pullbackSection g M s) (pullbackSection g N t) =
        g.appTop (sectionPairing ε.hom s t) := by
  let P := Scheme.Modules.pullback g
  let c := pullbackTensorComparisonApp g M N
  haveI : IsIso (pullbackTensorComparison g) := pullbackTensorComparisonIsIso g
  haveI : IsIso c := inferInstanceAs (IsIso ((pullbackTensorComparison g).app (M, N)))
  let s' := sectionPullback g M ⊤ s
  let t' := sectionPullback g N ⊤ t
  let a := pureSection M N ⊤ s t
  erw [pullbackSection_eq_sectionPullback g M s, pullbackSection_eq_sectionPullback g N t]
  have h := pullback_tensorSection g M N s t
  simp only [pullbackSection_eq_sectionPullback, tensorSection_eq_pureSection] at h
  change c.app ⊤ (sectionPullback g (tensorObj M N) ⊤ a) =
    pureSection (P.obj M) (P.obj N) ⊤ s' t' at h
  change ((pullbackUnitIso g).hom.app ⊤) ((P.map ε.hom).app ⊤
    ((inv c).app ⊤ (pureSection (P.obj M) (P.obj N) ⊤ s' t'))) = g.appTop (ε.hom.app ⊤ a)
  rw [← h]
  change ((pullbackUnitIso g).hom.app ⊤) ((P.map ε.hom).app ⊤
    ((c.app ⊤ ≫ (inv c).app ⊤) (sectionPullback g (tensorObj M N) ⊤ a))) = _
  rw [← Scheme.Modules.Hom.comp_app, IsIso.hom_inv_id c, Scheme.Modules.Hom.id_app,
    ConcreteCategory.id_apply]
  erw [← sectionPullback_naturality g ε.hom ⊤ a]
  exact congrArg (fun m ↦ m.app ⊤ (ε.hom.app ⊤ a)) (FieldGlobalFunctions.pullbackUnitIso_unit g)

private theorem nonempty_iso_structureSheaf_of_isUnit_pairing {X : Scheme.{u}}
    (M N : LineBundle X) (ε : tensorObj M.obj N.obj ≅ structureSheaf X)
    (s : Γ(M.obj, ⊤)) (t : Γ(N.obj, ⊤)) (h : IsUnit (sectionPairing ε.hom s t)) :
    Nonempty (N.obj ≅ structureSheaf X) := by
  let v := sectionPairing ε.hom s t
  have hv : IsIso (sectionHom (structureSheaf X) v) := by
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro U
    apply unitEnd_app_isIso
    erw [unitEndCoefficient, sectionHom_app_one]
    exact h.map (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom
  have hs : IsIso (sectionHom (tensorObj M.obj N.obj) (tensorSection M.obj N.obj s t)) := by
    haveI : IsIso (sectionHom (tensorObj M.obj N.obj) (tensorSection M.obj N.obj s t) ≫ ε.hom) := by
      rw [← sectionHom_naturality, tensorSection_eq_pureSection]
      exact hv
    exact IsIso.of_isIso_comp_right _ ε.hom
  have htop := trivializationOpen_eq_top_of_isIso _ _ hs
  rw [tensorSectionGenerationLocus X M N s t] at htop
  have he := isIso_sectionHom_of_trivializationOpen_eq_top _ t
    (top_unique (htop ▸ inf_le_right))
  exact ⟨(asIso (sectionHom N.obj t)).symm⟩

/-- A line bundle on a proper scheme over a field is trivial if its pullback along a
field extension is trivial. -/
theorem properFieldBaseChangeTrivialityDescent {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p] (L : LineBundle X)
    (h : Nonempty ((Scheme.Modules.pullback (pullback.fst p (Spec.algebraMap k K))).obj L.obj ≅
      structureSheaf (pullback p (Spec.algebraMap k K)))) :
    Nonempty (L.obj ≅ structureSheaf X) := by
  classical
  let φ : CommRingCat.of k ⟶ CommRingCat.of K := CommRingCat.ofHom (algebraMap k K)
  let Y := pullback p (Spec.map φ)
  let g : Y ⟶ X := pullback.fst p (Spec.map φ)
  let r : Y ⟶ Spec (.of K) := pullback.snd p (Spec.map φ)
  let sq : IsPullback g r p (Spec.map φ) := IsPullback.of_hasPullback p (Spec.map φ)
  haveI : IsAffineHom g := MorphismProperty.of_isPullback (P := @IsAffineHom) sq.flip inferInstance
  obtain ⟨e⟩ := h
  obtain ⟨M, ⟨ε₀⟩⟩ := L.exists_tensorObj_iso_structureSheaf
  let ε := tensorComm M.obj L.obj ≪≫ ε₀
  let P := Scheme.Modules.pullback g
  let ε' := pullbackPairingIso g ε
  let b := sectionPairing ε.hom
  let b' := sectionPairing ε'.hom
  have hM := span_sectionPullback_eq_top p r g sq M
  have hL := span_sectionPullback_eq_top p r g sq L
  let I := Ideal.span (Set.range fun x : Γ(M.obj, ⊤) × Γ(L.obj, ⊤) ↦ b x.1 x.2)
  letI := GlobalFunctionsAlgebra.algebra p
  letI := GlobalFunctionsAlgebra.algebra r
  letI : Algebra k K := φ.hom.toAlgebra
  let eA := FieldGlobalFunctions.baseChangeAlgebraEquiv p φ r g sq
  let q : Γ(Y, ⊤) →+* K ⊗[k] (Γ(X, ⊤) ⧸ I) :=
    (Algebra.TensorProduct.map (AlgHom.id k K) (Ideal.Quotient.mkₐ k I)).toRingHom.comp
      eA.symm.toRingHom
  have hq (a : Γ(X, ⊤)) : q (g.appTop a) = (1 : K) ⊗ₜ[k] Ideal.Quotient.mk I a := by
    have ha := FieldGlobalFunctions.baseChangeAlgebraEquiv_tmul p φ r g sq (1 : K) a
    simp only [map_one, one_mul] at ha
    rw [← ha]
    change (Algebra.TensorProduct.map (AlgHom.id k K) (Ideal.Quotient.mkₐ k I))
      (eA.symm (eA ((1 : K) ⊗ₜ[k] a))) = _
    simp [Ideal.Quotient.mkₐ_eq_mk]
  have hzero (s : Γ(P.obj M.obj, ⊤)) (t : Γ(P.obj L.obj, ⊤)) : q (b' s t) = 0 := by
    apply apply_eq_zero_of_span q (b'.flip t) hM
    rintro _ ⟨s₀, rfl⟩
    apply apply_eq_zero_of_span q (b' (pullbackSection g M.obj s₀)) hL
    rintro _ ⟨t₀, rfl⟩
    change q (b' (pullbackSection g M.obj s₀) (pullbackSection g L.obj t₀)) = 0
    erw [pullbackPairing_app g ε, hq]
    have hi : Ideal.Quotient.mk I (b s₀ t₀) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(s₀, t₀), rfl⟩)
    change (1 : K) ⊗ₜ[k] Ideal.Quotient.mk I (b s₀ t₀) = 0
    rw [hi, TensorProduct.tmul_zero]
  obtain ⟨s, t, ht⟩ := exists_pairing_eq_one_of_trivial_right ε' e
  have h1 := hzero s t
  change q (sectionPairing ε'.hom s t) = 0 at h1
  rw [ht, map_one] at h1
  have hi : I = ⊤ := by
    apply Ideal.eq_top_of_isUnit_mem _ ?_ (isUnit_one : IsUnit (1 : Γ(X, ⊤)))
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    let j : (Γ(X, ⊤) ⧸ I) →ₐ[k] K ⊗[k] (Γ(X, ⊤) ⧸ I) := Algebra.TensorProduct.includeRight
    have hj : Function.Injective j := Algebra.TensorProduct.includeRight_injective
      (algebraMap k K).injective
    apply hj
    simpa only [map_one, map_zero] using h1
  have : Module.Finite k Γ(X, ⊤) := FieldGlobalFunctions.finite_algebra p
  have : IsArtinianRing Γ(X, ⊤) := isArtinian_of_tower k inferInstance
  obtain ⟨x, y, hxy⟩ := exists_isUnit_of_span_pairings b hi
  exact nonempty_iso_structureSheaf_of_isUnit_pairing M L ε x y hxy

/-- Pullback along a field extension is injective on the Picard group of a proper scheme. -/
theorem injective_pic_map_fieldExtension_of_isProper {k K : Type u} [Field k] [Field K]
    [Algebra k K] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p] :
    Function.Injective (Scheme.Pic.map (pullback.fst p (Spec.algebraMap k K))) := by
  let g := pullback.fst p (Spec.algebraMap k K)
  change Function.Injective (Scheme.Pic.mapHom g)
  apply (injective_iff_map_eq_one _).mpr
  intro L hL
  let M := (fromSkeleton X.Modules).obj L.val
  let B : LineBundle X := ⟨M, (isLocallyFreeRankOne_iff_isInvertible M).mpr L.isInvertible⟩
  have h₁ : Scheme.Pic.map g L = 1 := hL
  obtain ⟨e⟩ := Scheme.Pic.eq_iff_nonempty_iso.mp h₁
  have hB : Nonempty ((Scheme.Modules.pullback g).obj M ≅ structureSheaf (pullback p (Spec.algebraMap k K))) :=
    ⟨(fromSkeletonToSkeletonIso _).symm ≪≫ e ≪≫ Scheme.Pic.oneIso⟩
  obtain ⟨e'⟩ := properFieldBaseChangeTrivialityDescent p B hB
  exact Scheme.Pic.eq_iff_nonempty_iso.mpr ⟨e' ≪≫ Scheme.Pic.oneIso.symm⟩

end Langlands.AlgebraicGeometry.Picard
