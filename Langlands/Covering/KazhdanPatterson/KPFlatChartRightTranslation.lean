import Langlands.Covering.GenuineArchimedeanChartProduct
import Langlands.Covering.KazhdanPatterson.KPFlatChartHeight
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatTranslation
import Langlands.Covering.KazhdanPatterson.KPSectionParameterCharts

/-!
# Joint smoothness of flat right translations in lifted archimedean charts
-/

noncomputable section

open Filter NumberField Set TopologicalSpace
open scoped Classical ContDiff Manifold Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace Langlands.KazhdanPatterson

open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.ArchimedeanGL
open Langlands.Global.PrimitiveAdelicHeight

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

local notation "M" => ArchimedeanMatrix K r
local notation "G∞" => ArchimedeanGL K r
local notation "V" => (Fin r → ℂ)
local notation "coords" => archimedeanGLCoordinates K r
local notation "include∞" => AdelicGL.ofInfinite K r

section Lift

variable {E : Type*} [Group E] {p : E →* AdelicGL K r}
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The height along a left translate of a lifted archimedean map is smooth
jointly with its exponent. The finite component is that of the translating element. -/
theorem contDiffOn_borelIwasawaHeightCharacter_comp_archimedeanLift
    {s : Set X} {ν : X → V} (hν : ContDiffOn ℝ ∞ ν s)
    {a : X → G∞} (ha : ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, M) ∞ a s)
    {A : X → E} (hA : ∀ x ∈ s, p (A x) = include∞ ((coords).symm (a x))) (g : E) :
    ContDiffOn ℝ ∞ (fun x => borelIwasawaHeightCharacter (ν x) (p (g * A x))) s := by
  have hm : ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, M) ∞
      (fun x => coords (AdelicGL.infinite K r (p g)) * a x) s :=
    contMDiffOn_const.mul ha
  refine (contDiffOn_borelIwasawaHeightCharacter_fixedFinite
    (AdelicGL.finite K r (p g)) s ν _ hν hm).congr ?_
  intro x hx
  have hi : (coords).symm (coords (AdelicGL.infinite K r (p g)) * a x) =
      AdelicGL.infinite K r (p (g * A x)) := by
    rw [map_mul, ContinuousMulEquiv.symm_apply_apply, map_mul, map_mul, hA x hx,
      AdelicGL.infinite_ofInfinite]
  have hf : AdelicGL.finite K r (p (g * A x)) = AdelicGL.finite K r (p g) := by
    rw [map_mul, map_mul, hA x hx, AdelicGL.finite_ofInfinite, mul_one]
  simp only [hi, ← hf, AdelicGL.pair_projections]

/-- A flat right translate evaluated in a second lifted archimedean chart is
smooth in the exponent and both chart variables. -/
theorem contDiffOn_flatBorelRightTranslate_comp_archimedeanLift_mul
    [TopologicalSpace E] [IsTopologicalGroup E] {f : E → ℂ} (hf : IsArchimedeanSmooth p f)
    {s : Set X} {t : Set Y} (hs : IsOpen s) (ht : IsOpen t)
    {a : X → G∞} {b : Y → G∞}
    (ha : ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, M) ∞ a s)
    (hb : ContMDiffOn 𝓘(ℝ, Y) 𝓘(ℝ, M) ∞ b t)
    {A : X → E} {B : Y → E} (hA : ContinuousOn A s) (hB : ContinuousOn B t)
    (hpA : ∀ x ∈ s, p (A x) = include∞ ((coords).symm (a x)))
    (hpB : ∀ y ∈ t, p (B y) = include∞ ((coords).symm (b y))) (g : E) :
    ContDiffOn ℝ ∞
      (fun z : (V × X) × Y => flatBorelRightTranslate p z.1.1 (A z.1.2) f (g * B z.2))
      ((univ ×ˢ s) ×ˢ t) := by
  let Z := (V × X) × Y
  let u : Set Z := (univ ×ˢ s) ×ˢ t
  have hν : ContDiff ℝ ∞ (fun z : Z => z.1.1) := contDiff_fst.comp contDiff_fst
  have hx : ContDiff ℝ ∞ (fun z : Z => z.1.2) := contDiff_snd.comp contDiff_fst
  have ha' : ContMDiffOn 𝓘(ℝ, Z) 𝓘(ℝ, M) ∞ (fun z : Z => a z.1.2) u :=
    ha.comp hx.contMDiff.contMDiffOn (fun _ hz => hz.1.2)
  have hb' : ContMDiffOn 𝓘(ℝ, Z) 𝓘(ℝ, M) ∞ (fun z : Z => b z.2) u :=
    hb.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Z → Y)).contMDiff.contMDiffOn
      (fun _ hz => hz.2)
  have hprod : ∀ z ∈ u, p (B z.2 * A z.1.2) =
      include∞ ((coords).symm (b z.2 * a z.1.2)) := by
    intro z hz
    rw [map_mul, hpB z.2 hz.2, hpA z.1.2 hz.1.2, map_mul, map_mul]
  have hneg := contDiffOn_borelIwasawaHeightCharacter_comp_archimedeanLift
    (p := p) (hν.neg.contDiffOn : ContDiffOn ℝ ∞ (fun z : Z => -z.1.1) u) hb'
    (A := fun z : Z => B z.2) (fun z hz => hpB z.2 hz.2) g
  have hpos := contDiffOn_borelIwasawaHeightCharacter_comp_archimedeanLift
    (p := p) hν.contDiffOn (hb'.mul ha') hprod g
  have hamp := hf.contDiffOn_comp_archimedeanLift_mul ht hs hb ha hB hA hpB hpA g 1
  have hperm : ContDiff ℝ ∞ (fun z : Z => (z.2, z.1.2)) := contDiff_snd.prodMk hx
  have hvalue : ContDiffOn ℝ ∞ (fun z : Z => f ((g * B z.2) * A z.1.2)) u := by
    simpa only [Function.comp_def, mul_one, mul_assoc] using
      hamp.comp hperm.contDiffOn (fun z (hz : z ∈ u) => ⟨hz.2, hz.1.2⟩)
  simpa only [flatBorelRightTranslate, flatBorelFamily_eq_borelIwasawaHeightCharacter, mul_assoc]
    using hneg.mul (hpos.mul hvalue)

end Lift

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {n : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}

local notation "E" => D.cocycle.Extension
local notation "P" => kpNumberFieldAdelicProjection D
private local instance : TopologicalSpace E := D.adelicTopology
local notation "unit" => OpenPartialHomeomorph.symm (unitsChart K r)
local notation "base" => fun x : M => include∞ (ContinuousMulEquiv.symm coords (unit x))

set_option maxHeartbeats 600000 in
/-- The flat right translates in a lifted archimedean chart have a common
finite level for all exponents and right chart points. -/
theorem exists_commonFiniteLevel_flatBorelRightTranslate {f : E → ℂ} (hf : HasFiniteLevel P f)
    {s : Set M} {lift : M → E} (hProj : ∀ x ∈ s, P (lift x) = base x)
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) :
    ∃ L : Set E, L ∈ 𝓝 (1 : E) ∧
      ∀ k ∈ L, AdelicGL.infinite K r (P k) = 1 →
        ∀ ν : V, ∀ x ∈ s, ∀ g : E,
          flatBorelRightTranslate P ν (lift x) f (g * k) =
            flatBorelRightTranslate P ν (lift x) f g := by
  let L : Set E := {k | (AdelicGL.infinite K r (P k) = 1 → ∀ e, f (e * k) = f e) ∧
    (AdelicGL.infinite K r (P k) = 1 → P k ∈ standardCompact K r)}
  have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  refine ⟨L, hf.and (eventually_mem_standardCompact hp.continuous), ?_⟩
  intro k hk hkinf ν x hx g
  have hkC := hk.2 hkinf
  have harch : AdelicGL.finite K r (P (lift x)) = 1 := by
    rw [hProj x hx, AdelicGL.finite_ofInfinite]
  have hcomm := (kpCommute_archimedean_finite D (lift x) k harch hkinf).eq
  let F := flatBorelFamily P f ν
  have htF (y : E) : F (y * k) = F y := by
    change flatBorelFamily P f ν (y * k) = flatBorelFamily P f ν y
    rw [← congrFun (flatBorelFamily_comp_right_of_mem_standardCompact P ν f hkC) y]
    rw [show (fun e => f (e * k)) = f from funext (hk.1 hkinf)]
  let G : E → ℂ := fun y => F (y * lift x)
  have htG : (fun y => G (y * k)) = G := by
    funext y
    change F ((y * k) * lift x) = F (y * lift x)
    rw [mul_assoc, ← hcomm, ← mul_assoc, htF]
  change flatBorelFamily P G (-ν) (g * k) = flatBorelFamily P G (-ν) g
  rw [← congrFun (flatBorelFamily_comp_right_of_mem_standardCompact P (-ν) G hkC) g, htG]

variable {c : ℤ} {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ω₀ : kpPowerCenterPreimage D c →* ℂˣ}

local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "translated" f:arg l:arg z:arg => flatBorelRightTranslate_mem_kpEisensteinSections
  (D := D) (c := c) (σ := σ) (hOpen := hOpen) (hπ := hπ) (hA := hA) (hσ := hσ)
  («ω» := ω₀) f (Prod.fst z) (l (Prod.snd z))

include hOpen hπ hA hσ

set_option maxHeartbeats 600000 in
/-- The compact enveloping derivative coordinates of a flat right translate
are jointly smooth in the exponent and the archimedean chart variable. -/
def KPFlatChartDerivativeSmoothnessStatement : Prop :=
  ∀ {f : E → ℂ} (hf : f ∈ S ω₀)
    {s : Set M} (_hs : IsOpen s) (_hs1 : (1 : M) ∈ s) (_hsu : s ⊆ matrixUnitDomain K r)
    {lift : M → E} (_hLift : ContinuousOn lift s) (_hLift1 : lift 1 = 1)
    (_hProj : ∀ x ∈ s, P (lift x) = base x) (d : EnvelopingAlgebra K r) (C : Compacts E),
    letI := D.adelic_isTopologicalGroup hOpen
    ContDiffOn ℝ ∞ (fun z : V × M =>
      let hz := translated hf lift z
      compactEnvelopingCoordinate (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)
        hz.1.2.1 hz.1.2.2.1 d C) (univ ×ˢ s)

set_option maxHeartbeats 600000 in
theorem contDiffOn_kpCompactEnvelopingCoordinate_flatBorelRightTranslate :
    KPFlatChartDerivativeSmoothnessStatement (D := D) (hOpen := hOpen) (hπ := hπ)
      (hA := hA) (hσ := hσ) (ω₀ := ω₀) := by
  intro f hf s hs hs1 hsu lift hLift hLift1 hProj d C
  let := D.adelic_isTopologicalGroup hOpen
  obtain ⟨L, hL, hLevel⟩ :=
    exists_commonFiniteLevel_flatBorelRightTranslate hf.1.2.2.1 hProj hOpen hπ
  have hu : ContMDiffOn 𝓘(ℝ, M) 𝓘(ℝ, M) ∞ (unit : M → G∞) s :=
    (contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℝ, M)) Units.isOpenEmbedding_val).mono hsu
  exact contDiffOn_kpCompactEnvelopingCoordinate_of_chartModels D hOpen hπ
    (isOpen_univ.prod hs) hs hs1 hsu hLift hLift1 hProj
    (fun z : V × M => (translated hf lift z).1.2.1)
    (fun z : V × M => (translated hf lift z).1.2.2.1)
    hL (fun k hk hkinf z hz => hLevel k hk hkinf z.1 z.2 hz.2)
    (contDiffOn_flatBorelRightTranslate_comp_archimedeanLift_mul
      hf.1.2.1 hs hs hu hu hLift hLift hProj hProj) d C

end Langlands.KazhdanPatterson
