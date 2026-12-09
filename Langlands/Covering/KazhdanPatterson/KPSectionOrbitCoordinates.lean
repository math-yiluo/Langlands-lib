import Langlands.Analysis.CompactParameterLocalModels
import Langlands.Covering.GenuineArchimedeanChartProduct
import Langlands.Covering.GenuineArchimedeanSeries
import Langlands.Covering.KazhdanPatterson.KPIntertwiningFiniteSlices
import Langlands.Global.ArchimedeanCompactOrbitSmoothness

/-! # Compact derivative coordinates of a covered right orbit -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set TopologicalSpace
open scoped Classical ContDiff Manifold Matrix.Norms.Operator Topology

namespace Langlands.Covering.GenuineAutomorphic

open Langlands.Global

variable {K : Type*} [Field K] [NumberField K] {r : ℕ} {E : Type*}
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {p : E →* AdelicGL K r}

/-- Restrict the enveloping derivative of a smooth finite-level function to a
compact set. Its natural norm is the supremum of the absolute values. -/
def compactEnvelopingCoordinate (hp : IsLocalHomeomorph p) {φ : E → ℂ}
    (hφ : IsArchimedeanSmooth p φ) (hL : HasFiniteLevel p φ)
    (T : ArchimedeanGL.EnvelopingAlgebra K r) (C : Compacts E) : C(C, ℂ) :=
  ⟨fun g => envelopingDerivative p T φ g, (continuous_of_archimedeanSmooth_of_hasFiniteLevel hp
    (hφ.envelopingDerivative hp.isOpenMap T) (hL.envelopingDerivative hp hφ T)).comp
      continuous_subtype_val⟩

@[simp]
theorem compactEnvelopingCoordinate_apply (hp : IsLocalHomeomorph p) {φ : E → ℂ}
    (hφ : IsArchimedeanSmooth p φ) (hL : HasFiniteLevel p φ)
    (T : ArchimedeanGL.EnvelopingAlgebra K r) (C : Compacts E) (g : C) :
    compactEnvelopingCoordinate hp hφ hL T C g = envelopingDerivative p T φ g := rfl

end Langlands.Covering.GenuineAutomorphic

namespace Langlands.KazhdanPatterson

open Langlands.Analysis Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.ArchimedeanGL (matrixUnitDomain isOpen_matrixUnitDomain unitsChart
  coordinateExtension coordinateExtension_contDiffOn smoothFunctionInv)
open NormalizedTwoCocycle.Extension (projection)

universe u v
attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

local notation "E" => D.cocycle.Extension
private local instance : TopologicalSpace E := D.adelicTopology
local notation "P" => kpNumberFieldAdelicProjection D
local notation "M" => ArchimedeanMatrix K r
local notation "G∞" => ArchimedeanGL K r
local notation "coords" => archimedeanGLCoordinates K r
local notation "unit" => OpenPartialHomeomorph.symm (unitsChart K r)
local notation "base" => fun x : M => AdelicGL.ofInfinite K r (ContinuousMulEquiv.symm coords (unit x))

private theorem unitsChart_symm_one : unit (1 : M) = (1 : G∞) :=
  (unitsChart K r).left_inv (show (1 : G∞) ∈ (unitsChart K r).source from Set.mem_univ _)

private theorem contMDiffOn_unitsChart_symm :
    ContMDiffOn 𝓘(ℝ, M) 𝓘(ℝ, M) ∞ (unit : M → G∞) (matrixUnitDomain K r) :=
  contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℝ, M)) Units.isOpenEmbedding_val

include hOpen hπ

/-- Lift the matrix chart of the archimedean group near the identity of the
adelic cover. The lift projects to the archimedean factor with trivial finite part. -/
theorem exists_kpArchimedeanUnitLift :
    ∃ (s : Set M) (lift : M → E), IsOpen s ∧ (1 : M) ∈ s ∧ s ⊆ matrixUnitDomain K r ∧
      ContinuousOn lift s ∧ lift 1 = 1 ∧ ∀ x ∈ s, P (lift x) = base x := by
  obtain ⟨o, ho, hp⟩ := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ 1
  have ho1 : o 1 = 1 := (congrFun hp 1).symm.trans (map_one P)
  have htarget : (1 : AdelicGL K r) ∈ o.target := ho1 ▸ o.map_source ho
  let s := matrixUnitDomain K r ∩ base ⁻¹' o.target
  let lift := o.symm ∘ base
  have hb : ContinuousOn base (matrixUnitDomain K r) :=
    ((AdelicGL.ofInfinite K r).continuous.comp (coords).symm.continuous).comp_continuousOn
      (contMDiffOn_unitsChart_symm (K := K) (r := r)).continuousOn
  have hb1 : base (1 : M) = 1 := by
    change AdelicGL.ofInfinite K r ((coords).symm (unit (1 : M))) = 1
    rw [unitsChart_symm_one, map_one, map_one]
  refine ⟨s, lift, hb.isOpen_inter_preimage (isOpen_matrixUnitDomain K r) o.open_target,
    ⟨⟨1, rfl⟩, show base (1 : M) ∈ o.target from hb1.symm ▸ htarget⟩, inter_subset_left,
    o.continuousOn_symm.comp (hb.mono inter_subset_left) (fun _ hx => hx.2), ?_, ?_⟩
  · change o.symm (base (1 : M)) = 1
    rw [hb1, ← ho1, o.left_inv ho]
  · intro x hx
    exact (congrFun hp _).trans (o.right_inv (show base x ∈ o.target from hx.2))

private theorem contDiffOn_compactRightTranslate
    {φ : E → ℂ} (hφ : IsArchimedeanSmooth P φ) (hL : HasFiniteLevel P φ)
    (hcont : Continuous φ) (C : Compacts E)
    {s : Set M} (hs : IsOpen s) (hsu : s ⊆ matrixUnitDomain K r)
    {lift : M → E} (hLift : ContinuousOn lift s) (hProj : ∀ x ∈ s, P (lift x) = base x) :
    letI := D.adelic_isTopologicalGroup hOpen
    ContDiffOn ℝ ∞ (fun x => (⟨fun g => φ (g.val * lift x),
      hcont.comp (continuous_subtype_val.mul continuous_const)⟩ : C(C, ℂ))) s := by
  let := D.adelic_isTopologicalGroup hOpen
  obtain ⟨t, B, ht, h1, htu, hB, hB1, hPB⟩ := exists_kpArchimedeanUnitLift D hOpen hπ
  apply contDiffOn_infty_compactFamily_of_localModels (H := M) hs
  intro a
  let j : C(C, M) := ⟨fun g => (coords (AdelicGL.infinite K r (P (a.val⁻¹ * g.val)))).val,
    Units.continuous_val.comp ((coords).continuous.comp ((AdelicGL.infinite K r).continuous.comp
      ((kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ).continuous.comp
        (continuous_const.mul continuous_subtype_val))))⟩
  have hj1 : j a = 1 := by
    change (coords (AdelicGL.infinite K r (P (a.val⁻¹ * a.val)))).val = 1
    rw [inv_mul_cancel, map_one, map_one, map_one, Units.val_one]
  have hj : ∀ᶠ b : C in 𝓝 a, j b ∈ t :=
    j.continuous.continuousAt.preimage_mem_nhds (hj1.symm ▸ ht.mem_nhds h1)
  let k (b : C) := (B (j b))⁻¹ * (a.val⁻¹ * b.val)
  have hk : Tendsto k (𝓝 a) (𝓝 1) := by
    have hBj : Tendsto (fun b => B (j b)) (𝓝 a) (𝓝 1) := by
      have hBc : ContinuousAt B (j a) := by
        rw [hj1]
        exact (hB 1 h1).continuousAt (ht.mem_nhds h1)
      have h := (hBc.comp (show ContinuousAt j a from j.continuous.continuousAt)).tendsto
      simpa only [Function.comp_def, hj1, hB1] using h
    have ha : Tendsto (fun b : C => a.val⁻¹ * b.val) (𝓝 a) (𝓝 1) := by
      have hc : Continuous (fun b : C => a.val⁻¹ * b.val) :=
        continuous_const.mul continuous_subtype_val
      simpa only [inv_mul_cancel] using hc.continuousAt.tendsto (x := a)
    simpa only [one_mul, inv_one] using hBj.inv.mul ha
  have hfin (b : C) (hb : j b ∈ t) : AdelicGL.infinite K r (P (k b)) = 1 := by
    change AdelicGL.infinite K r (P ((B (j b))⁻¹ * (a.val⁻¹ * b.val))) = 1
    have hcoord : unit (j b) =
        coords (AdelicGL.infinite K r (P (a.val⁻¹ * b.val))) :=
      (unitsChart K r).left_inv (by trivial)
    rw [map_mul, map_inv, hPB _ hb]
    dsimp only
    simp only [map_mul, map_inv, AdelicGL.infinite_ofInfinite, hcoord,
      ContinuousMulEquiv.symm_apply_apply, inv_mul_cancel]
  have hlev : ∀ᶠ b : C in 𝓝 a, ∀ e : E, φ (e * k b) = φ e := by
    filter_upwards [hj, hk hL] with b hb hkb
    exact hkb (hfin b hb)
  let U : Set C := {b | j b ∈ t ∧ ∀ e : E, φ (e * k b) = φ e}
  let h (z : M × M) := φ (a.val * (B z.2 * lift z.1))
  have ha := contMDiffOn_unitsChart_symm (K := K) (r := r)
  have hsm : ContDiffOn ℝ ∞ h (s ×ˢ t) := by
    have hprod := hφ.contDiffOn_comp_archimedeanLift_mul ht hs (ha.mono htu) (ha.mono hsu) hB
      hLift hPB hProj a.val 1
    simpa only [h, Function.comp_def, mul_one] using
      hprod.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun _ hz => ⟨hz.2, hz.1⟩)
  refine ⟨U, hj.and hlev, j, t, ht, fun _ hb => hb.1, h, hsm, ?_⟩
  intro x hx b hb
  have harch : AdelicGL.finite K r (P (lift x)) = 1 := by
    rw [hProj x hx, AdelicGL.finite_ofInfinite]
  have hcomm := (kpCommute_archimedean_finite D (lift x) (k b) harch (hfin b hb.1)).eq
  change φ (b.val * lift x) = φ (a.val * (B (j b) * lift x))
  have hdecomp : b.val = a.val * (B (j b) * k b) := by simp [k]
  calc
    φ (b.val * lift x) = φ ((a.val * (B (j b) * lift x)) * k b) := by
      rw [hdecomp]
      simp only [mul_assoc, ← hcomm]
    _ = _ := hb.2 _

/-- The derivative of the archimedean right orbit, restricted to any compact
set of the cover, is smooth in the supremum norm. -/
theorem contDiffOn_kpCompactEnvelopingCoordinate_rightTranslate
    {φ : E → ℂ} (hφ : IsArchimedeanSmooth P φ) (hL : HasFiniteLevel P φ)
    (T : ArchimedeanGL.EnvelopingAlgebra K r) (C : Compacts E)
    {s : Set M} (hs : IsOpen s) (hsu : s ⊆ matrixUnitDomain K r)
    {lift : M → E} (hLift : ContinuousOn lift s) (hProj : ∀ x ∈ s, P (lift x) = base x) :
    letI := D.adelic_isTopologicalGroup hOpen
    ContDiffOn ℝ ∞ (fun x => compactEnvelopingCoordinate
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)
      (hφ.comp_mul_right (lift x)) (hL.comp_mul_right (lift x)) T C) s := by
  let := D.adelic_isTopologicalGroup hOpen
  let hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  obtain ⟨m, b, c, hc⟩ := ArchimedeanGL.envelopingConjugationSmoothCoefficients K r T
  let f (i : Fin m) := envelopingDerivative P (b i) φ
  let q (i : Fin m) (x : M) : C(C, ℂ) :=
    ⟨fun g => f i (g.val * lift x), (continuous_of_archimedeanSmooth_of_hasFiniteLevel hp
      (hφ.envelopingDerivative hp.isOpenMap (b i)) (hL.envelopingDerivative hp hφ (b i))).comp
      (continuous_subtype_val.mul continuous_const)⟩
  let a (i : Fin m) := coordinateExtension K r (smoothFunctionInv K r (c i))
  have hq (i : Fin m) : ContDiffOn ℝ ∞ (q i) s :=
    contDiffOn_compactRightTranslate D hOpen hπ (hφ.envelopingDerivative hp.isOpenMap (b i))
      (hL.envelopingDerivative hp hφ (b i)) (continuous_of_archimedeanSmooth_of_hasFiniteLevel hp
        (hφ.envelopingDerivative hp.isOpenMap (b i)) (hL.envelopingDerivative hp hφ (b i)))
      C hs hsu hLift hProj
  have ha (i : Fin m) : ContDiffOn ℝ ∞ (a i) s :=
    (coordinateExtension_contDiffOn K r _).mono hsu
  refine (ContDiffOn.sum fun i (_ : i ∈ Finset.univ) => (ha i).smul (hq i)).congr ?_
  intro x hx
  ext g
  have hu : ∃ y : G∞, y.val = x := hsu hx
  obtain ⟨y, rfl⟩ := hu
  have hpx : AdelicGL.infinite K r (P (lift y.val)) = (coords).symm y := by
    rw [hProj _ hx, AdelicGL.infinite_ofInfinite]
    exact congrArg (coords).symm ((unitsChart K r).left_inv (x := y) (by trivial))
  let z := (coords).symm y
  have hcov := envelopingDerivative_comp_mul_right hp.isOpenMap hφ
    (ArchimedeanGL.envelopingConjugation K r z⁻¹ T) (lift y.val) g.val
  rw [hpx, show (coords).symm y = z from rfl, ArchimedeanGL.envelopingConjugation_inv,
    AlgEquiv.apply_symm_apply, ← ArchimedeanGL.envelopingConjugation_inv, hc z⁻¹] at hcov
  change envelopingDerivative P T (fun e => φ (e * lift y.val)) g.val = _
  rw [hcov]
  let J := envelopingDerivativeLinear hp.isOpenMap hφ
  change J (∑ i, (c i).val z⁻¹ • b i) (g.val * lift y.val) = _
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ContinuousMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (c i).val z⁻¹ * f i (g.val * lift y.val) = a i y.val * f i (g.val * lift y.val)
  rw [show a i y.val = (smoothFunctionInv K r (c i)).val z from
    ArchimedeanGL.coordinateExtension_apply K r _ y]
  rfl

end Langlands.KazhdanPatterson
