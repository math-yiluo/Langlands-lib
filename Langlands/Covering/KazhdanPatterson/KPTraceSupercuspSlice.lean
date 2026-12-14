import Langlands.Covering.KazhdanPatterson.KPTraceBlockPeriod
import Langlands.Covering.KazhdanPatterson.KPTraceComparisonStatement
import Langlands.TraceFormula.GeneralLinearCuspFormLocalVanishingProof
import Langlands.Covering.KazhdanPatterson.KPLocalUnipotentLifts
import Langlands.ClassFieldTheory.Global.Artin.AdicComparison

/-! # Supercusp forms on local slices of a covering test -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
universe w
open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global Langlands.TraceFormula Langlands.GeneralLinear
open Langlands.Covering.CentralCover Langlands.Shahidi
open CoverStandardRadicalLifts

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection projection_surjective)
open GlobalClassFieldTheory.Reciprocity IsDedekindDomain Langlands.ClassFieldTheory.Global.Artin
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open private twoBlockUnipotentEquiv from Langlands.TraceFormula.GeneralLinearCuspFormLocalVanishingProof

section Local
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : Type w} [CommGroup A] {r : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) A}
  [TopologicalSpace σ.Extension] [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
  [IsTopologicalGroup σ.Extension] {R : Type} [Field R] [TopologicalSpace R] [IsTopologicalRing R]

/-- The supercusp condition gives vanishing in additive matrix coordinates for any
continuous homomorphic lift of a two-block group. -/
theorem IsCoverSupercuspForm.block_integral {f : σ.Extension → ℂ}
    (hf : IsCoverSupercuspForm σ f) (hp : Continuous (projection σ))
    {a b : ℕ} (h : a + b = r) (ha : 0 < a) (hb : 0 < b)
    (eR : R ≃ₜ F) (t : Multiplicative (Matrix (Fin a) (Fin b) R) →* σ.Extension) (ht : Continuous t)
    (htp : ∀ Z, projection σ (t Z) = blockUnipotent h (Z.toAdd.map eR)) :
    letI : MeasurableSpace (Matrix (Fin a) (Fin b) R) := borel _
    ∀ ν : Measure (Matrix (Fin a) (Fin b) R), ν.IsAddHaarMeasure →
      ∫ Z, f (t (Multiplicative.ofAdd Z)) ∂ν = 0 := by
  subst r
  intro ν hν
  let M := Matrix (Fin a) (Fin b) R
  let B := twoBlocks a b ha hb
  let d₀ : Multiplicative M ≃ₜ Multiplicative (Matrix (Fin a) (Fin b) F) :=
    { toFun := fun z => Multiplicative.ofAdd (z.toAdd.map eR)
      invFun := fun z => Multiplicative.ofAdd (z.toAdd.map eR.symm)
      left_inv := fun z => congrArg Multiplicative.ofAdd (Matrix.ext fun i j => eR.symm_apply_apply _)
      right_inv := fun z => congrArg Multiplicative.ofAdd (Matrix.ext fun i j => eR.apply_symm_apply _)
      continuous_toFun := continuous_ofAdd.comp (continuous_matrix fun i j =>
        eR.continuous.comp (continuous_toAdd.matrix_elem i j))
      continuous_invFun := continuous_ofAdd.comp (continuous_matrix fun i j =>
        eR.symm.continuous.comp (continuous_toAdd.matrix_elem i j)) }
  let e := d₀.trans (twoBlockUnipotentEquiv (R := F) ha hb).toHomeomorph
  have he : (projection σ) ∘ t = Subtype.val ∘ e := funext htp
  have hemb : IsEmbedding t := by
    apply IsEmbedding.of_comp ht hp
    rw [he]
    exact IsEmbedding.subtypeVal.comp e.isEmbedding
  have hmap : t.range.map (projection σ) = B.unipotentSubgroup F := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      rw [htp]
      exact (e z).property
    · intro hx
      obtain ⟨z, hz⟩ := e.surjective ⟨x, hx⟩
      exact ⟨t z, ⟨z, rfl⟩, (htp z).trans (congrArg Subtype.val hz)⟩
  have hinj : Set.InjOn (projection σ) t.range := by
    rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ hw
    apply congrArg t
    apply e.injective
    exact Subtype.ext ((htp z).symm.trans (hw.trans (htp w)))
  let : MeasurableSpace (Multiplicative M) := borel M
  let : BorelSpace (Multiplicative M) := ⟨rfl⟩
  let νmul : Measure (Multiplicative M) := ν
  let : νmul.IsHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := hν.toIsFiniteMeasureOnCompacts
      toIsOpenPosMeasure := hν.toIsOpenPosMeasure
      map_mul_left_eq_self := fun z => hν.map_add_left_eq_self z.toAdd }
  let e₀ : Multiplicative M ≃* t.range := MonoidHom.ofInjective hemb.injective
  let eTop := e₀.toEquiv.toHomeomorphOfIsInducing
    (hemb.codRestrict (t.range : Set σ.Extension) fun z => ⟨z, rfl⟩).isInducing
  let d : Multiplicative M ≃ₜ* t.range :=
    { toMulEquiv := e₀
      continuous_toFun := eTop.continuous
      continuous_invFun := eTop.symm.continuous }
  have hzero : (∫ g : t.range, f g.val ∂νmul.map d) = 0 := by
    simpa only [one_mul, mul_one] using
      hf B (Nat.le_refl 2) t.range hmap hinj _ (d.isHaarMeasure_map νmul) 1 1
  exact (integral_map_equiv («μ» := νmul) d.toHomeomorph.toMeasurableEquiv
    (fun g : t.range => f g.val)).symm.trans hzero

end Local

variable {K : Type} [Field K] [NumberField K] {r : ℕ} {v : Global.FinitePlace K}
  {C : Type*} [Group C] [TopologicalSpace C] {A : Type w} [CommGroup A]
  {σ : CentralTwoCocycle (GeneralLinear r (HeightOneSpectrum.adicAbv K v).Completion) A}
  [TopologicalSpace σ.Extension] [MeasurableSpace σ.Extension]

/-- All two-sided local slices of a global test satisfy the local supercusp condition. -/
def HasSupercuspSlices (σ : CentralTwoCocycle (GeneralLinear r (HeightOneSpectrum.adicAbv K v).Completion) A)
    [TopologicalSpace σ.Extension] [MeasurableSpace σ.Extension]
    (i : σ.Extension →* C) (f : C → ℂ) : Prop :=
  ∀ x y : C, IsCoverSupercuspForm σ (fun u => f (x * i u * y))

local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin r) (CommRingCat.of K)
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme _ _

/-- A local copy of the cover containing the whole central kernel detects the
one-place block condition. -/
theorem HasSupercuspSlices.hasZeroBlockIntegrals [BorelSpace σ.Extension] [T2Space C]
    [IsTopologicalGroup σ.Extension]
    {i : σ.Extension →* C} {f : C → ℂ} (hf : HasSupercuspSlices σ i f)
    {π : C →* AdelicGroupPoints K G} (hπ : Continuous π)
    (hi : Continuous i) (hinj : Function.Injective i) (hker : π.ker ≤ i.range)
    (hp : IsProperMap (projection σ))
    (he : ∀ u, kpAdelicGLEval r (.inl v) (GeneralLinearGroupPoints.adelicHomeomorph K r (π (i u))) =
      projection σ u)
    (hoff : ∀ w : KTheory.NumberFieldPlace K, w ≠ .inl v → ∀ u,
      kpAdelicGLEval r w (GeneralLinearGroupPoints.adelicHomeomorph K r (π (i u))) = 1) :
    HasZeroBlockIntegrals π v f := by
  let E := GeneralLinearGroupPoints.adelicHomeomorph K r
  let p := fun x => kpAdelicGLEval r (.inl v) (E (π x))
  have hc : Continuous p := by
    have hc := (RestrictedProduct.continuous_eval (Sum.inl v)).comp
      (kpNumberFieldAdelicLinearHomeomorph (K := K) 1 r).symm.continuous
    exact (hc.congr fun g => kpNumberFieldAdelicLinearHomeomorph_symm_apply 1 r _ g).comp
      (E.continuous.comp hπ)
  have hpi : p ∘ i = projection σ := funext he
  have hiemb : IsClosedEmbedding i := .of_continuous_injective_isClosedMap hi hinj
    (isProperMap_of_comp_of_t2 hi hc (hpi.symm ▸ hp)).isClosedMap
  intro a b h ha hb L hL hproj ν hν x y
  let eR : FiniteCompletion K v ≃ₜ (HeightOneSpectrum.adicAbv K v).Completion :=
    { toEquiv := (adicComparison v).symm.toEquiv
      continuous_toFun := continuous_adicComparison_symm v
      continuous_invFun := continuous_adicComparison v }
  have hev (w : Global.FinitePlace K) (g : AdelicGL K r) :
      kpAdelicGLEval r (.inl w) g = Matrix.GeneralLinearGroup.map (adicComparison w).symm.toRingHom
        (FiniteAdelicGL.localProjection K r w (AdelicGL.finite K r g)) :=
    Units.ext (Matrix.ext fun _ _ => rfl)
  have hblock (Z) : p (L Z) = blockUnipotent h (Z.toAdd.map eR) := by
    simp only [p, E, hproj, hev, AdelicGL.finite_ofFinite,
      FiniteAdelicGL.localProjection_localInclusion, map_blockUnipotent]
    rfl
  have hmem (Z) : L Z ∈ i.range := by
    obtain ⟨u, hu⟩ := projection_surjective σ (p (L Z))
    have hz : L Z * (i u)⁻¹ ∈ π.ker := by
      apply MonoidHom.mem_ker.mpr
      rw [map_mul, map_inv, mul_inv_eq_one]
      apply E.injective
      apply kpAdelicGL_ext
      intro w
      by_cases hw : w = .inl v
      · subst w
        exact (he u |>.trans hu).symm
      rw [hoff w hw u, hproj]
      cases w with
      | inl w =>
        rw [hev, AdelicGL.finite_ofFinite, FiniteAdelicGL.localProjection_localInclusion_of_ne
          K r v w (fun eq => hw (congrArg Sum.inl eq)), map_one]
      | inr w =>
        rw [← map_one (kpAdelicGLEval r (.inr w))]
        apply Units.ext
        ext l m
        change AdelicGL.infinite K r (AdelicGL.ofFinite K r (FiniteAdelicGL.localInclusion K r v (blockUnipotent h Z.toAdd))) l m w = AdelicGL.infinite K r 1 l m w
        rw [AdelicGL.infinite_ofFinite, map_one]
    simpa using i.range.mul_mem (hker hz) (show i u ∈ i.range from ⟨u, rfl⟩)
  choose t ht using show ∀ Z, ∃ u, i u = L Z from hmem
  let T : Multiplicative (Matrix (Fin a) (Fin b) (FiniteCompletion K v)) →* σ.Extension :=
    { toFun := t
      map_one' := hinj (by rw [ht, map_one, map_one])
      map_mul' := fun Z W => hinj (by rw [ht, map_mul, map_mul, ht, ht]) }
  have heq : i ∘ T = L := funext ht
  have hT : Continuous T := hiemb.isInducing.continuous_iff.mpr (heq.symm ▸ hL)
  have hTp (Z) : projection σ (T Z) = blockUnipotent h (Z.toAdd.map eR) := by
    rw [← hpi, Function.comp_apply, show i (T Z) = L Z from ht Z]
    exact hblock Z
  refine (integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)).trans
    ((hf x y).block_integral hp.continuous h ha hb eR T hT hTp ν hν)
  simp only [T, MonoidHom.coe_mk, OneHom.coe_mk, ht]

end Langlands.KazhdanPatterson
