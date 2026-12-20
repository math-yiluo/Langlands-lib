import Langlands.Endoscopy.Weighted.RadicalChange
import Langlands.Representation.Aubert.General.DynamicUnipotentDisplacementHaar
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant

/-! # Displacement by a Levi element on the rational unipotent radical -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HaarModulus Langlands.HaarModulus.VectorFiltration Langlands.QuotientIntegration
open Langlands.Aubert.General.RationalPointFamily
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie ENNReal
open scoped Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v

/-- Lift a solution one vector quotient at a time. For target `t` and approximation `x`,
the error `α(x) t x⁻¹` changes to `α(y) (α(x) t x⁻¹) y⁻¹` on replacing `x` by `y x`. -/
private theorem bijective_displacement_of_filtration
    {k : Type u} [Field k] {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (N : ℕ) (F : ℕ → Subgroup H) (hFN : F N = ⊥) (hle : ∀ r < N, F (r + 1) ≤ F r)
    (g : H) (hg : ∀ r, g ∈ Subgroup.normalizer (F r : Set H))
    (n : ℕ → ℕ) (q : ∀ r, F r → Fin (n r) → k)
    (hmul : ∀ r < N, ∀ x y : F r, q r (x * y) = q r x + q r y)
    (hker : ∀ r < N, ∀ x : F r, q r x = 0 ↔ (x : H) ∈ F (r + 1))
    (hsur : ∀ r < N, Function.Surjective (q r))
    (D : ∀ r, (Fin (n r) → k) ≃ₗ[k] (Fin (n r) → k))
    (hD : ∀ r < N, ∀ x y : F r, (y : H) = g * x * g⁻¹ → D r (q r x) = q r x - q r y) :
    Function.Bijective (twistedConjugationMap (normalizerConj (F 0) ⟨g, hg 0⟩)) := by
  let α := MulAut.conj g
  have hle0 (r : ℕ) (hr : r ≤ N) : F r ≤ F 0 := by
    induction r with
    | zero => exact le_rfl
    | succ r ih => exact (hle r hr).trans (ih (by omega))
  constructor
  · intro x y hxy
    have he : (α (x : H))⁻¹ * x = (α (y : H))⁻¹ * y := congrArg Subtype.val hxy
    have hfix : α ((x : H) * (y : H)⁻¹) = (x : H) * (y : H)⁻¹ := by
      rw [map_mul, map_inv]
      calc
        _ = α (x : H) * ((α (y : H))⁻¹ * y) * (y : H)⁻¹ := by group
        _ = _ := by rw [← he]; group
    have hmem (r : ℕ) (hr : r ≤ N) : (x : H) * (y : H)⁻¹ ∈ F r := by
      induction r with
      | zero => exact (F 0).mul_mem x.2 ((F 0).inv_mem y.2)
      | succ r ih =>
        let w : F r := ⟨_, ih (by omega)⟩
        have hw := hD r hr w w hfix.symm
        rw [sub_self] at hw
        exact (hker r hr w).1 ((D r).injective (hw.trans (map_zero _).symm))
    have h := hmem N le_rfl
    rw [hFN, Subgroup.mem_bot, mul_inv_eq_one] at h
    exact Subtype.ext h
  · intro t
    have solve (r : ℕ) (hr : r ≤ N) : ∃ x : F 0, α (x : H) * t * (x : H)⁻¹ ∈ F r := by
      induction r with
      | zero => exact ⟨1, by simp [t.property]⟩
      | succ r ih =>
        obtain ⟨x, hx⟩ := ih (by omega)
        let e : F r := ⟨_, hx⟩
        obtain ⟨y, hy⟩ := hsur r hr ((D r).symm (q r e))
        let a : F r := normalizerConj (F r) ⟨g, hg r⟩ y
        have hq := hD r hr y a rfl
        rw [hy, LinearEquiv.apply_symm_apply, ← hy] at hq
        have hinv : q r y⁻¹ + q r y = 0 := by
          rw [← hmul r hr, inv_mul_cancel]
          exact (hker r hr 1).2 (F (r + 1)).one_mem
        have hnext : ((a * e * y⁻¹ : F r) : H) ∈ F (r + 1) := by
          apply (hker r hr _).1
          rw [hmul r hr, hmul r hr, hq, eq_neg_of_add_eq_zero_left hinv]
          abel
        refine ⟨⟨(y : H) * x, (F 0).mul_mem (hle0 r (by omega) y.2) x.2⟩, ?_⟩
        change α ((y : H) * x) * t * ((y : H) * x)⁻¹ ∈ F (r + 1)
        change α (y : H) * (α (x : H) * t * (x : H)⁻¹) * (y : H)⁻¹ ∈ F (r + 1) at hnext
        simpa only [map_mul, mul_inv_rev, mul_assoc] using hnext
    obtain ⟨x, hx⟩ := solve N le_rfl
    rw [hFN, Subgroup.mem_bot, mul_inv_eq_one] at hx
    refine ⟨x, Subtype.ext ?_⟩
    change (α (x : H))⁻¹ * (x : H) = (t : H)
    exact inv_mul_eq_iff_eq_mul.mpr hx.symm

/-- The same sequence of vector quotients computes the Haar factor. Allow any
Borel presentation of the measurable space of the initial subgroup. -/
private theorem displacement_of_filtration
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
    (N : ℕ) (F : ℕ → Subgroup H) (hFN : F N = ⊥) (hle : ∀ r < N, F (r + 1) ≤ F r)
    (g : H) (hg : ∀ r, g ∈ Subgroup.normalizer (F r : Set H))
    (n : ℕ → ℕ) (q : ∀ r, F r → Fin (n r) → k)
    (hmul : ∀ r < N, ∀ x y : F r, q r (x * y) = q r x + q r y)
    (hker : ∀ r < N, ∀ x : F r, q r x = 0 ↔ (x : H) ∈ F (r + 1))
    (hc : ∀ r < N, Continuous (q r)) (ho : ∀ r < N, IsOpenMap (q r))
    (hsur : ∀ r < N, Function.Surjective (q r))
    (D : ∀ r, (Fin (n r) → k) ≃ₗ[k] (Fin (n r) → k))
    (hD : ∀ r < N, ∀ x y : F r, (y : H) = g * x * g⁻¹ → D r (q r x) = q r x - q r y)
    {δ : k} (hprod : (∏ r ∈ Finset.range N, (LinearEquiv.det (D r) : k)) = δ)
    {U : Subgroup H} (h0 : F 0 = U) (hg0 : g ∈ Subgroup.normalizer (U : Set H))
    (hclosed : IsClosed (U : Set H))
    (hcover : ∀ x : U, ∃ K : OpenSubgroup U, IsCompact (K : Set U) ∧ x ∈ K)
    [mU : MeasurableSpace U] [bU : BorelSpace U] (du : Measure U) [du.IsHaarMeasure] :
    Function.Bijective (twistedConjugationMap (normalizerConj U ⟨g, hg0⟩)) ∧
    du.map (twistedConjugationMap (normalizerConj U ⟨g, hg0⟩)) =
      ENNReal.ofReal ((LocalField.residueNormalizedAbsoluteValue k δ)⁻¹) • du := by
  subst U
  obtain rfl : mU = borel _ := bU.measurable_eq
  refine ⟨bijective_displacement_of_filtration N F hFN hle g hg n q hmul hker hsur D hD, ?_⟩
  rw [map_twistedConjugationMap_of_vectorFiltration N F hclosed hFN hcover hle g
    (fun r _ => hg r) n q hmul hker hc ho hsur D (fun r hr x => hD r hr x _ rfl) du]
  congr 1
  let d := ∏ r ∈ Finset.range N, LinearEquiv.det (D r)
  have hd : (d : k) = δ := by simp only [d, Units.coe_prod, hprod]
  rw [displacementFiltrationFactor, ← Finset.range_eq_Ico, ← ENNReal.prod_inv_distrib,
    ← ENNReal.ofNNReal_finsetProd, ← map_prod]
  · change ((distribHaarChar k d : ℝ≥0∞))⁻¹ = _
    rw [← ENNReal.coe_inv (distribHaarChar_pos (A := k) (g := d)).ne',
      ← ENNReal.ofReal_coe_nnreal,
      NNReal.coe_inv, HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue k, hd]
  · intro i _ j _ _
    exact Or.inr ENNReal.coe_ne_top

open Dynamic.GradedCoordinates

/-- The differential on the represented unipotent group agrees, under its
inclusion, with the rational adjoint action on the ambient Lie algebra. -/
private theorem differential_inclusion {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
    {Z U : GroupScheme (Spec (CommRingCat.of k))} {iZ : Z ⟶ G} {iU : U ⟶ G}
    (hZ : (Dynamic.centralizer χ).IsRepresentedBy iZ)
    (hU : (Dynamic.unipotent χ).IsRepresentedBy iU)
    [IsAffineHom U.X.hom] (m : rationalPoints Z) (v : RationalLie.Space U) :
    Lie.targetMapLinear iU k ((Dynamic.centralizerAdjointAction hZ hU).differential
      (toBase (baseTest k) ≫ m) v) =
        (m ≫ iZ.hom.hom : rationalPoints G) • Lie.targetMapLinear iU k v := by
  apply Additive.toMul.injective
  apply Subtype.ext
  have hm : Lie.constant Z (toBase (baseTest k) ≫ m) ≫ iZ.hom.hom =
      Lie.constant G (AffineWeil.sectionsCoeffEquiv k G (m ≫ iZ.hom.hom)) := by
    have hbase : AffineWeil.sectionsCoeffEquiv k G (m ≫ iZ.hom.hom) =
        toBase (baseTest k) ≫ m ≫ iZ.hom.hom := by
      rw [← rationalPointEquiv_eq_toBase]
      apply Over.OverMorphism.ext
      rw [AffineWeil.sectionsCoeffEquiv_left, rationalPointEquiv_left]
    rw [hbase]
    exact Category.assoc _ _ _
  change (Dynamic.centralizerAdjointAction hZ hU).act (Lie.constant Z (toBase (baseTest k) ≫ m))
    v.toMul.val ≫ iU.hom.hom = (adjoint G k (AffineWeil.sectionsCoeffEquiv k G (m ≫ iZ.hom.hom))
      (Lie.targetMapLinear iU k v)).toMul.val
  rw [Dynamic.centralizerAdjointAction_act_comp, hm, adjoint_val]
  rfl

/-- Identify the determinant on the represented Lie kernel with that on its
image in the ambient Lie algebra. -/
private theorem displacement_det_eq {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
    {χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
    [IsAffineHom (Dynamic.Affine.unipotentScheme χ).X.hom]
    {Z : GroupScheme (Spec (CommRingCat.of k))} {iZ : Z ⟶ G}
    (hZ : (Dynamic.centralizer χ).IsRepresentedBy iZ)
    (m : rationalPoints Z) (A : Module.End k (radicalSpace χ))
    (hA : ∀ v, (A v : RationalLie.Space G) = (v : RationalLie.Space G) -
      (m ≫ iZ.hom.hom : rationalPoints G) • (v : RationalLie.Space G)) :
    unipotentDisplacementDeterminant hZ (Dynamic.Affine.isRepresentedBy_unipotentHom χ) m =
      LinearMap.det A := by
  let i := Dynamic.Affine.unipotentHom χ
  have hU : (Dynamic.unipotent χ).IsRepresentedBy i := Dynamic.Affine.isRepresentedBy_unipotentHom χ
  have : Mono i.hom.hom := hU.1
  let e : RationalLie.Space (Dynamic.Affine.unipotentScheme χ) ≃ₗ[k] radicalSpace χ :=
    LinearEquiv.ofInjective (Lie.targetMapLinear i k) (Lie.targetMapLinear_injective i k)
  let L := (Dynamic.centralizerAdjointAction hZ hU).differential (toBase (baseTest k) ≫ m)
  have he : A = e.toLinearMap ∘ₗ (LinearMap.id - L.toLinearMap) ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := e.surjective v
    apply Subtype.ext
    simp only [hA, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply,
      LinearMap.sub_apply, LinearMap.id_apply]
    change Lie.targetMapLinear i k w - (m ≫ iZ.hom.hom : rationalPoints G) •
        Lie.targetMapLinear i k w = Lie.targetMapLinear i k (w - L w)
    rw [map_sub]
    exact congrArg (Lie.targetMapLinear i k w - ·) (differential_inclusion hZ hU m w).symm
  rw [he, LinearMap.det_conj]
  rfl

attribute [local instance] radicalTop radicalMeasurable

/-- The Levi commutator is a bijection with the inverse absolute Lie
displacement determinant as its Haar pushforward factor. -/
theorem radicalChangeStatement : RadicalChangeStatement.{u} := by
  intro k _ _ _ _ _ G _ _ hs χ _ z A hA hdet du _
  have : T2Space k := Langlands.HarmonicAnalysis.GeneralLocalField.t2Space k
  have : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup k G
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace k G
  have : T2Space (rationalPoints G) := rationalPoint_t2Space k G
  have : SecondCountableTopology (rationalPoints G) := rationalPoint_secondCountableTopology k G
  have : BorelSpace (rationalPoints G) := ⟨rfl⟩
  have hZ := Dynamic.Affine.isRepresentedBy_centralizerHom χ
  have hU := Dynamic.Affine.isRepresentedBy_unipotentHom χ
  have hz : (z : rationalPoints G)⁻¹ ∈ (SubgroupFunctor.range (Dynamic.Affine.centralizerHom χ)).carrier
      (Over.mk (𝟙 _)) := by
    rw [hZ.2]
    exact (RationalPoint.levi χ).inv_mem z.2
  obtain ⟨m, hm⟩ := SubgroupFunctor.mem_range.mp hz
  have he := displacement_det_eq hZ m A (by rw [hm]; exact hA)
  obtain ⟨N, F, n, q, D, h0, hN, hle, hg, hmul, hker, hc, ho, hsur, hD, hprod⟩ :=
    exists_displacementVectorFiltration_of_smooth hZ hU m hs (he.trans_ne hdet)
  rw [he] at hprod
  rw [hm] at hg hD
  have hg0 : (z : rationalPoints G)⁻¹ ∈ Subgroup.normalizer (RationalPoint.unipotent χ : Set _) :=
    RationalPoint.levi_le_normalizer_unipotent χ ((RationalPoint.levi χ).inv_mem z.2)
  have hcover (x : RationalPoint.unipotent χ) : ∃ K : OpenSubgroup (RationalPoint.unipotent χ),
      IsCompact (K : Set (RationalPoint.unipotent χ)) ∧ x ∈ K := by
    obtain ⟨K, hK, hx⟩ := BruhatTits.DynamicUnipotentContainment.exists_compactOpenSubgroup χ
      {x} isCompact_singleton
    exact ⟨K, hK, hx (Set.mem_singleton x)⟩
  exact displacement_of_filtration N F hN hle _ hg n q hmul hker hc ho hsur D hD hprod h0 hg0
    (BruhatTits.DynamicUnipotentContainment.isClosed_unipotentPoints χ) hcover du

end Langlands.Endoscopy.Weighted.Unramified
