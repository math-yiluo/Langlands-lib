import Langlands.AlgebraicGeometry.SerreDelta.Comparison
import Langlands.AlgebraicGeometry.NormalizationDefect.Local
import StacksFrontier.AlgebraicGeometry.CoherentFinite.Basic
import StacksFrontier.AlgebraicGeometry.Flatness.SubschemeFinitePresentation
import StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentation.Basic

/-! # Quotient sections of a bounded partial normalization -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.AlgebraicGeometry.DefectSpecialization
open NormalizationModuli Scheme.IdealSheafData NormalizationQuotient Defect
open Modules.DerivedSections Langlands.Scheme.Modules

variable {R : Type u} [CommRing R] {Y Z S T : Scheme.{u}}
  {ξ : Z ⟶ Y} {I J : Y.IdealSheafData}

private lemma finite_flat_lfp [IsLocalRing R] (f : Y ⟶ Spec (.of R)) [IsFinite f] [Flat f] :
    LocallyOfFinitePresentation f := by
  have : IsAffine Y := isAffine_of_isAffineHom f
  rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)]
  let A := Γ(Spec (.of R), ⊤)
  let e := Scheme.ΓSpecIso (CommRingCat.of R)
  have : Nontrivial A := Function.Injective.nontrivial
    (ConcreteCategory.bijective_of_isIso e.inv).1
  have : IsLocalRing A := IsLocalRing.of_surjective' e.inv.hom
    (ConcreteCategory.bijective_of_isIso e.inv).2
  let := f.appTop.hom.toAlgebra
  have : Module.Finite A Γ(Y, ⊤) := f.finite_appTop
  have : Module.Flat A Γ(Y, ⊤) := f.flat_appTop
  have : Module.Free A Γ(Y, ⊤) := Module.free_of_flat_of_isLocalRing
  exact (Module.FinitePresentation.iff_finitePresentation_of_finite A Γ(Y, ⊤)).mp
    (Module.finitePresentation_of_projective A Γ(Y, ⊤))

variable {y : Y ⟶ Spec (.of R)}

lemma finite_blowup [IsLocalRing R] [LocallyOfFiniteType y]
    (hJ : IsFiniteRelativeDivisor y J) (hI : IsFlatNumeratorIdeal y J I) :
    IsFinite I.blowupMap := by
  have := hJ.finite_of_le hI.1.2.1
  have := hI.2.2
  have := finite_flat_lfp (I.subschemeι ≫ y)
  exact hI.1.finite_blowup ((Stacks.Flatness.locallyOfFinitePresentation_subschemeι_iff I).mp
    (stacks_locallyOfFinitePresentation_of_comp I.subschemeι y))

lemma finite_support [IsFinite ξ] [IsProper y] (hJ : IsFiniteRelativeDivisor y J)
    (h : IsBoundedMap ξ J I) : IsFinite ((supportIdeal ξ).subschemeι ≫ y) := by
  let i := (supportIdeal ξ).subschemeι
  have := hJ.2.1
  have : IsIso (ξ ∣_ denominatorOpen J) := h.isIso_restrict _
    ((disjoint_support_iff_comap_ι_eq_top J _).mp (Set.disjoint_left.mpr fun _ hv hs => hv hs))
  have : LocallyQuasiFinite (i ≫ y) := by
    rw [locallyQuasiFinite_iff_finite_preimage_singleton]
    intro s
    apply ((((J.subschemeι ≫ y).finite_preimage_singleton s).image J.subschemeι).preimage
      i.isClosedEmbedding.injective.injOn).subset
    intro z hz
    have hz' : i z ∈ Set.range J.subschemeι := by
      rw [range_subschemeι]
      by_contra hn
      exact outside_support ξ (denominatorOpen J) (i z) hn ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := hz'
    exact ⟨w, show y (J.subschemeι w) = s by rw [hw]; exact hz, hw⟩
  exact IsFinite.of_isProper_of_locallyQuasiFinite (i ≫ y)

private lemma finite_on_support (p : T ⟶ Spec (.of R)) [IsFinite p]
    (N : T.Modules) [N.IsQuasicoherent] [N.IsFiniteType] :
    Module.Finite R ((relativeGlobalSections p).obj N) := by
  have : IsAffine T := isAffine_of_isAffineHom p
  let := (Modules.DerivedSections.structureRingHom p).hom.toAlgebra
  let := Module.compHom Γ(N, ⊤) (Modules.DerivedSections.structureRingHom p).hom
  have : IsScalarTower R Γ(T, ⊤) Γ(N, ⊤) := IsScalarTower.of_compHom _ _ _
  have : Module.Finite R Γ(T, ⊤) := RingHom.Finite.comp p.finite_appTop
    (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).2)
  have := Stacks.AlgebraicGeometry.CoherentFinite.finite_sections N (isAffineOpen_top T)
  exact Module.Finite.trans Γ(T, ⊤) Γ(N, ⊤)

lemma finite_sections (y : Y ⟶ Spec (.of R)) (ξ : Z ⟶ Y) [IsFinite ξ]
    [IsFinite ((supportIdeal ξ).subschemeι ≫ y)] : Module.Finite R (Sections y ξ) := by
  obtain ⟨N, hN, hft, ⟨e⟩⟩ := Scheme.Modules.exists_module_on_schemeTheoreticSupport
    (normalizationQuotient ξ)
  let i := (supportIdeal ξ).subschemeι
  have : Module.Finite R (moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward (i ≫ y)).obj N)) :=
    finite_on_support (i ≫ y) N
  exact Module.Finite.equiv (moduleSpecΓFunctor.mapIso
    (((Scheme.Modules.pushforwardComp i y).app N).symm ≪≫
      (Scheme.Modules.pushforward y).mapIso e)).toLinearEquiv

private lemma iso_transport (y : Y ⟶ S) (ξ : Z ⟶ Y) [IsFinite ξ]
    [IsFinite ((supportIdeal ξ).subschemeι ≫ y)] (t : T ⟶ S) :
    IsIso (pushforwardBaseChangeOf y t (pullback.snd y t) (pullback.fst y t) pullback.condition
      (normalizationQuotientTransport _ _ _ _ (fst_comp_eq_normalizationBaseChange_comp_fst y ξ t))) := by
  obtain ⟨N, hN, _, ⟨E⟩⟩ := Scheme.Modules.exists_module_on_schemeTheoreticSupport
    (normalizationQuotient ξ)
  have := isIso_of_affine_support t y _ _ (supportIdeal ξ).subschemeι
    (IsPullback.of_hasPullback y t) N _ E
  obtain ⟨e, he⟩ := quotient_comparison y ξ t
  rw [← transport_adjunction y ξ t e he, Adjunction.homEquiv_unit,
    ← pushforwardBaseChange_comp_pushforward_map]
  infer_instance

/-- Scalar extension of the relative sections is realized by the actual
transport morphism along the base change square. -/
lemma sections_equiv (y : Y ⟶ Spec (.of R)) (ξ : Z ⟶ Y) [IsFinite ξ]
    [IsFinite ((supportIdeal ξ).subschemeι ≫ y)]
    (K : Type u) [Field K] (φ : CommRingCat.of R ⟶ CommRingCat.of K) :
    letI := φ.hom.toAlgebra
    let t := Spec.map φ
    ∃ e : K ⊗[R] (Sections y ξ) ≃ₗ[K]
        (Sections (pullback.snd y t) (normalizationBaseChange y ξ t)),
      ∀ x, e (1 ⊗ₜ[R] x) = pull (fst_comp_eq_normalizationBaseChange_comp_fst y ξ t) x := by
  let := φ.hom.toAlgebra
  let t := Spec.map φ
  let F := (Scheme.Modules.pushforward y).obj (normalizationQuotient ξ)
  obtain ⟨N, hN, _, ⟨e⟩⟩ := Scheme.Modules.exists_module_on_schemeTheoreticSupport
    (normalizationQuotient ξ)
  have := directImage_qc y (supportIdeal ξ).subschemeι N _ e
  have : F.IsQuasicoherent := inferInstance
  let u := normalizationQuotientTransport _ _ _ _ (fst_comp_eq_normalizationBaseChange_comp_fst y ξ t)
  let a := pushforwardBaseChangeOf y t (pullback.snd y t) (pullback.fst y t) pullback.condition u
  have : IsIso a := iso_transport y ξ t
  let E := affineScalarSectionsIso φ F ≪≫ moduleSpecΓFunctor.mapIso (asIso a)
  refine ⟨E.toLinearEquiv, fun x => ?_⟩
  change (moduleSpecΓFunctor.map a) (affineScalarSectionsMap φ F
    ((1 : K) ⊗ₜ[R] x)) = _
  have h := affineScalarSectionsMap_one_tmul φ F x
  refine (congrArg (fun z => moduleSpecΓFunctor.map a z) h).trans ?_
  have hz := pushforwardBaseChangeOf_adjoint_app_top φ y (pullback.snd y t)
    (pullback.fst y t) pullback.condition u x
  rw [Adjunction.homEquiv_unit] at hz
  exact hz

lemma local_zero (M : Y.Modules) (s : Γ(M, ⊤))
    (h : ∀ x : Y, ∃ U : Y.Opens, x ∈ U ∧
      M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s = 0) : s = 0 := by
  choose U hx he using h
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, M.isSheaf⟩ U ⊤
    (fun _ => homOfLE le_top) ?_ _ _ ?_
  · intro x _
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨x, hx x⟩
  · intro x
    exact (he x).trans (map_zero _).symm

private lemma chart_zero {B C Q : Type u} [CommRing B] [CommRing C] [Algebra B C]
    [AddCommGroup Q] [Module B Q] {d : B} {H : Ideal B} (h : IsBounded (algebraMap B C) d H)
    (π : C →ₗ[B] Q) (hs : Function.Surjective π) (he : Function.Exact (algebraMap B C) π)
    (k : R →+* B) (hk : ((Ideal.Quotient.mk (Ideal.span {d})).comp k).Flat)
    {r : R} (hr : r ∈ nonZeroDivisors R) (q : Q) (hq : k r • q = 0) : q = 0 := by
  obtain ⟨c, rfl⟩ := hs q
  rw [← map_smul, he, Algebra.smul_def] at hq
  obtain ⟨b, hb⟩ := hq
  obtain ⟨a, ha⟩ := h.bound c
  have heq : k r * a = d * b := by
    apply h.injective
    rw [map_mul, map_mul, ha, hb, mul_left_comm]
  let m := Ideal.Quotient.mk (Ideal.span {d})
  let := (m.comp k).toAlgebra
  have : Module.Flat R (B ⧸ Ideal.span {d}) := hk
  have hz : m a = 0 := by
    apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B ⧸ Ideal.span {d}) hr
    dsimp only
    rw [smul_zero]
    change m (k r) * m a = 0
    rw [← map_mul, heq, map_mul, show m d = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self d), zero_mul]
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  refine (he c).mpr ⟨z, h.regular ?_⟩
  dsimp only
  rw [← map_mul, ← hz, ha]

lemma free_sections [IsDomain R] [ValuationRing R] [IsFinite ξ] [IsProper y]
    (hJ : IsFiniteRelativeDivisor y J) (h : IsBoundedMap ξ J I) :
    Module.Free R (Sections y ξ) := by
  have := finite_support hJ h
  have := finite_sections y ξ
  suffices Module.Flat R (Sections y ξ) from Module.free_of_flat_of_isLocalRing
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
  intro s hs
  obtain ⟨⟨r, hr⟩, he⟩ := (Submodule.mem_torsion_iff s).mp hs
  rw [Submodule.mem_bot]
  let M := normalizationQuotient ξ
  change (Modules.DerivedSections.structureRingHom y).hom r • (show Γ(M, ⊤) from s) = 0 at he
  apply local_zero M
  intro x
  obtain ⟨U, hx, d, hd, hb⟩ := h.chart x
  refine ⟨U.1, hx, ?_⟩
  let := (ξ.app U.1).hom.toAlgebra
  let π : Γ(Z, ξ ⁻¹ᵁ U.1) →ₗ[Γ(Y, U.1)] Γ(M, U.1) :=
    ((normalizationQuotientπ ξ).val.app (.op U.1)).hom
  have := Modules.QuasicoherentLocal.isQuasicoherent_pushforward ξ (SheafOfModules.unit Z.ringCatSheaf)
  have : Epi (normalizationQuotientπ ξ) := by unfold normalizationQuotientπ; infer_instance
  have := hJ.1.2
  let e := (Scheme.ΓSpecIso (CommRingCat.of R)).inv
  let k := (y.appLE ⊤ U.1 le_top).hom.comp e.hom
  refine chart_zero (C := Γ(Z, ξ ⁻¹ᵁ U.1)) hb π
    (Modules.QuasicoherentLocal.surjective_app_of_epi (normalizationQuotientπ ξ) U.1 U.2)
    (Stacks.Algebraization.affine_sections_cokernel_exact (structureToPushforward ξ) U)
    k ?_ hr _ ?_
  · rw [← hd]
    have hf : e.hom.Flat := RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso e)
    have hg := Picard.RelativeEffectiveCartierLocus.flat_quotient (q := y) J
      ⟨⊤, isAffineOpen_top _⟩ U le_top
    have hh := RingHom.Flat.comp hf hg
    exact hh
  · have ht := congrArg (fun t => M.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op t) he
    dsimp only at ht
    rw [Scheme.Modules.map_smul, map_zero] at ht
    exact ht

end Langlands.AlgebraicGeometry.DefectSpecialization
