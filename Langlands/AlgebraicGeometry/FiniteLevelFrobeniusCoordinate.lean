import Langlands.MathlibBase
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Etale.Field
import WeilConjectures.AlgebraicGeometry.Sites.EtaleTopologicalInvariance.Section
import WeilConjectures.WeilSheaf.CondensedModelFiniteLevel

/-! # Cyclic coordinates on a split finite level of the geometric fibre -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Langlands.ProEtale

variable {k K : Type u} [Field k] [Fintype k] [Field K] [Algebra k K] [FiniteDimensional k K]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (s : X ⟶ f.finiteLevel K) (hs : s ≫ f.finiteLevelProj K = 𝟙 X)

/-- The section obtained by following a section by a finite-level Galois automorphism. -/
def finiteLevelSectionTranslate (σ : Gal(K/k)) : X ⟶ f.finiteLevel K :=
  s ≫ f.finiteLevelGaloisMap σ

section Translate

include hs

omit [Fintype k] [FiniteDimensional k K] in
@[reassoc]
lemma finiteLevelSectionTranslate_proj (σ : Gal(K/k)) :
    finiteLevelSectionTranslate f s σ ≫ f.finiteLevelProj K = 𝟙 X := by
  simp [finiteLevelSectionTranslate, hs]

lemma finiteLevelSectionTranslate_open (σ : Gal(K/k)) :
    IsOpenImmersion (finiteLevelSectionTranslate f s σ) := by
  have : Algebra.Etale k K :=
    ⟨Algebra.FormallyEtale.of_isSeparable k K,
      Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  have : Etale (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).2
      (RingHom.etale_algebraMap.mpr inferInstance)
  have : Etale (f.finiteLevelProj K) := by
    change Etale (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    infer_instance
  exact IsOpenImmersion.of_section_of_etale _ _ (finiteLevelSectionTranslate_proj f s hs σ)

private theorem finiteLevelSectionTranslate_injective (x : X) :
    Function.Injective (fun σ : Gal(K/k) ↦ finiteLevelSectionTranslate f s σ x) := by
  intro σ τ h
  let a := X.fromSpecResidueField x
  let sσ := finiteLevelSectionTranslate f s σ
  let sτ := finiteLevelSectionTranslate f s τ
  have : IsOpenImmersion sτ := finiteLevelSectionTranslate_open f s hs τ
  have hr : Set.range (a ≫ sσ).base ⊆ Set.range sτ.base := by
    rintro _ ⟨z, rfl⟩
    refine ⟨x, ?_⟩
    simpa only [a, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] using h.symm
  let b := IsOpenImmersion.lift sτ (a ≫ sσ) hr
  have hb : b ≫ sτ = a ≫ sσ := IsOpenImmersion.lift_fac _ _ _
  have hba : b = a := by
    have hb' := congrArg (fun c ↦ c ≫ f.finiteLevelProj K) hb
    simpa only [Category.assoc, sσ, sτ, finiteLevelSectionTranslate_proj f s hs,
      Category.comp_id] using hb'
  have hc : a ≫ sσ = a ≫ sτ := hb.symm.trans (congrArg (· ≫ sτ) hba)
  let r := a ≫ s ≫ f.finiteLevelToSpec K
  have hr' : r ≫ Spec.map (CommRingCat.ofHom (σ : K →+* K)) =
      r ≫ Spec.map (CommRingCat.ofHom (τ : K →+* K)) := by
    have := congrArg (fun c ↦ c ≫ f.finiteLevelToSpec K) hc
    simpa only [sσ, sτ, finiteLevelSectionTranslate, Category.assoc,
      Scheme.Hom.finiteLevelGaloisMap_comp_finiteLevelToSpec,
      Scheme.Hom.finiteLevelGaloisMap_comp_finiteLevelToSpec_assoc, r] using this
  rw [← Spec.map_preimage r, ← Spec.map_comp, ← Spec.map_comp] at hr'
  apply AlgEquiv.ext
  intro c
  apply (Spec.preimage r).hom.injective
  exact congrArg (fun e ↦ e.hom c) (Spec.map_injective hr')

private theorem finiteLevelSectionTranslate_surjective (y : f.finiteLevel K) :
    ∃ σ : Gal(K/k), finiteLevelSectionTranslate f s σ (f.finiteLevelProj K y) = y := by
  obtain ⟨U, hU, hcover⟩ :=
    AlgebraicGeometry.ProEtale.isGaloisAction_finiteLevelFrobeniusPow f K _
      (f.finiteLevelProj K ≫ s) (𝟙 _) (by simp [hs])
  obtain ⟨i, hi⟩ := hU y
  refine ⟨FiniteField.geometricFrobeniusAlgEquivOfAlgebraic k K ^ (i.down + 1), ?_⟩
  have hc := congrArg (fun m : (U i : Scheme) ⟶ f.finiteLevel K ↦ m ⟨y, hi⟩) (hcover i)
  exact hc.symm

end Translate

private abbrev frob := FiniteField.geometricFrobeniusAlgEquivOfAlgebraic k K

private lemma orderOf_frob : orderOf (frob (k := k) (K := K)) = Module.finrank k K := by
  have : Finite K := Module.finite_of_finite k
  rw [frob, FiniteField.geometricFrobeniusAlgEquivOfAlgebraic_eq_inv, orderOf_inv,
    FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]

local instance : NeZero (Module.finrank k K) := ⟨Module.finrank_pos.ne'⟩

private lemma frob_pow_natCast (n : ℕ) :
    frob (k := k) (K := K) ^ (n : ZMod (Module.finrank k K)).val = frob ^ n := by
  rw [ZMod.val_natCast, ← orderOf_frob (k := k) (K := K), pow_mod_orderOf]

private theorem bijective_frobPow : Function.Bijective
    (fun i : ZMod (Module.finrank k K) ↦ frob (k := k) (K := K) ^ i.val) := by
  constructor
  · intro i j h
    apply ZMod.val_injective _
    apply pow_injOn_Iio_orderOf (x := frob (k := k) (K := K)) _ _ h
    · rw [Set.mem_Iio, orderOf_frob]
      exact i.val_lt
    · rw [Set.mem_Iio, orderOf_frob]
      exact j.val_lt
  · intro σ
    obtain ⟨n, hn⟩ := FiniteField.exists_geometricFrobeniusAlgEquivOfAlgebraic_pow_succ_eq K σ
    exact ⟨(n + 1 : ℕ), (frob_pow_natCast (n + 1)).trans hn⟩

/-- The cyclic coordinate is the exponent of the geometric Frobenius carrying the
chosen section to the point over the same base point. -/
def finiteLevelCoordinate (y : f.finiteLevel K) : ZMod (Module.finrank k K) :=
  (Equiv.ofBijective _ bijective_frobPow).symm
    (finiteLevelSectionTranslate_surjective f s hs y).choose

lemma finiteLevelCoordinate_spec (y : f.finiteLevel K) :
    finiteLevelSectionTranslate f s (frob (k := k) (K := K) ^ (finiteLevelCoordinate f s hs y).val)
      (f.finiteLevelProj K y) = y := by
  have h := (Equiv.ofBijective _ bijective_frobPow).apply_symm_apply
    (finiteLevelSectionTranslate_surjective f s hs y).choose
  exact (congrArg (fun σ ↦ finiteLevelSectionTranslate f s σ (f.finiteLevelProj K y)) h).trans
    (finiteLevelSectionTranslate_surjective f s hs y).choose_spec

lemma finiteLevelCoordinate_eq_iff (y : f.finiteLevel K) (i : ZMod (Module.finrank k K)) :
    finiteLevelCoordinate f s hs y = i ↔
      finiteLevelSectionTranslate f s (frob (k := k) (K := K) ^ i.val) (f.finiteLevelProj K y) = y := by
  constructor
  · rintro rfl
    exact finiteLevelCoordinate_spec f s hs y
  · intro hi
    apply bijective_frobPow.1
    apply finiteLevelSectionTranslate_injective f s hs (f.finiteLevelProj K y)
    exact (finiteLevelCoordinate_spec f s hs y).trans hi.symm

lemma isLocallyConstant_finiteLevelCoordinate : IsLocallyConstant (finiteLevelCoordinate f s hs) := by
  apply IsLocallyConstant.iff_isOpen_fiber.mpr
  intro i
  let σ : Gal(K/k) := frob (k := k) (K := K) ^ i.val
  let t := finiteLevelSectionTranslate f s σ
  have h : finiteLevelCoordinate f s hs ⁻¹' {i} = Set.range t.base := by
    ext y
    rw [Set.mem_preimage, Set.mem_singleton_iff, finiteLevelCoordinate_eq_iff]
    refine ⟨fun hy ↦ ⟨f.finiteLevelProj K y, hy⟩, ?_⟩
    rintro ⟨x, rfl⟩
    have hp : f.finiteLevelProj K (t x) = x := congrArg (fun j ↦ j x)
      (finiteLevelSectionTranslate_proj f s hs σ)
    rw [hp]
  rw [h]
  have : IsOpenImmersion t := finiteLevelSectionTranslate_open f s hs σ
  exact IsOpenImmersion.isOpen_range t

lemma finiteLevelCoordinate_section (x : X) : finiteLevelCoordinate f s hs (s x) = 0 := by
  apply (finiteLevelCoordinate_eq_iff f s hs _ _).mpr
  have hp : f.finiteLevelProj K (s x) = x := congrArg (fun j ↦ j x) hs
  simp only [hp, ZMod.val_zero, pow_zero, finiteLevelSectionTranslate]
  have h : f.finiteLevelGaloisMap (1 : Gal(K/k)) = 𝟙 _ := by
    have h₁ : CommRingCat.ofHom ((1 : Gal(K/k)) : K →+* K) = 𝟙 (CommRingCat.of K) := rfl
    apply f.finiteLevel_hom_ext K <;> simp [h₁]
  rw [h, Category.comp_id]

lemma finiteLevelCoordinate_frobenius (y : f.finiteLevel K) :
    finiteLevelCoordinate f s hs (f.finiteLevelFrobenius K y) = finiteLevelCoordinate f s hs y + 1 := by
  let i := finiteLevelCoordinate f s hs y
  change finiteLevelCoordinate f s hs (f.finiteLevelFrobenius K y) = i + 1
  have hi := finiteLevelCoordinate_spec f s hs y
  have hp : f.finiteLevelProj K (f.finiteLevelFrobenius K y) = f.finiteLevelProj K y :=
    congrArg (fun j ↦ j y) (f.finiteLevelFrobenius_comp_finiteLevelProj K)
  have hpow : frob (k := k) (K := K) ^ (i + 1).val = frob ^ i.val * frob := by
    have h : ((i.val + 1 : ℕ) : ZMod (Module.finrank k K)) = i + 1 := by simp
    rw [← h, frob_pow_natCast, pow_succ]
  apply (finiteLevelCoordinate_eq_iff f s hs _ _).mpr
  rw [hp, hpow]
  change (s ≫ f.finiteLevelGaloisMap (_ * _)) _ = _
  rw [← Scheme.Hom.finiteLevelGaloisMap_comp, ← Category.assoc, Scheme.Hom.comp_apply]
  exact congrArg (f.finiteLevelFrobenius K) hi

end Langlands.ProEtale
