import Langlands.Stabilization.Geometric.LeviCorrespondence
import Langlands.Stabilization.Ordinary.Spectral.LeviIntegrals

/-! Transport of spectral integrals over corresponding Levi subgroups. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

open MeasureTheory Langlands.Global Langlands.Stabilization.Geometric
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral

universe u e v w r m s

/-- The rows of the spectral analogue of (10.9) at one Levi of the inner form. -/
structure SpectralRows where
  data : LeviRows.{w,r}
  [measurable : ∀ d, MeasurableSpace (data.Index d)]
  μ : ∀ d, Measure (data.Index d)

namespace SpectralRows

attribute [instance] measurable

variable (Y : SpectralRows.{w,r})

abbrev Values := ∀ d, Y.data.Index d → ℂ

def Absolute (V : Y.Values) : Prop :=
  ∀ d, Integrable (fun φ => Y.data.coeff d φ * V d φ) (Y.μ d)

def evaluate (V : Y.Values) : ℂ :=
  ∑ᶠ d, Y.data.weight d * ∫ φ, Y.data.coeff d φ * V d φ ∂Y.μ d

def integrated : LeviRows.{w,0} where
  Datum := Y.data.Datum
  finiteDatum := Y.data.finiteDatum
  weight := Y.data.weight
  Index _ := Unit
  coeff _ _ := 1
  value d _ := ∫ φ, Y.data.coeff d φ * Y.data.value d φ ∂Y.μ d

theorem supported : Y.integrated.Supported := by
  intro d
  change Set.Finite (α := Unit) _
  exact Set.toFinite _

theorem sum : Y.integrated.sum = Y.evaluate Y.data.value := by
  simp [LeviRows.sum, integrated, evaluate, finsum_unique]

end SpectralRows

namespace LeviIntegrals

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
  {E : Type e} (D : LeviIntegrals.{e,v,w,r} E) (C : LeviCorrespondence G D.data)

def integratedValues (V : D.Values) (R : D.integrated.Star) (d : D.integrated.Datum R)
    (_ : D.integrated.Index R d) : ℂ :=
  ∫ φ, D.data.coeff R d φ * V R d φ ∂D.μ R d

def correspondence : LeviCorrespondence G D.integrated where
  twist := C.twist
  obj := C.obj
  map := C.map
  levi := C.levi
  I := D.integratedValues C.I
  S := D.integratedValues C.S

theorem aggregate (V : D.Values) :
    (∑ᶠ R, D.integrated.ratio R * D.integrated.aggregate R (D.integratedValues V R)) =
      D.total V := by
  simp [LeviExtensionSum.aggregate, integratedValues, integrated, total, finsum_unique]

theorem vanishing (h : C.VanishingInput) : (D.correspondence C).VanishingInput := by
  intro R hm d k
  change (∫ φ, D.data.coeff R d φ * C.I R d φ ∂D.μ R d) = 0
  simp [h R hm d]

theorem absolute_stable (H : D.Absolute) (h : C.LocalFormula)
    (hi : D.IntegrableValues C.I) (hq : G.toMultipleGroup.IsQuasiSplit) :
    D.IntegrableValues C.S := by
  intro R d
  have he : (fun φ => D.data.coeff R d φ * C.S R d φ) =
      (fun φ => D.data.coeff R d φ * C.I R d φ) -
      (fun φ => D.data.coeff R d φ * D.data.B R d φ) := by
    funext φ
    simp [h R d φ, hq, mul_sub]
  rw [he]
  exact (hi R d).sub (H.integrable R d)

theorem formula (H : D.Absolute) (h : C.LocalFormula) (hi : D.IntegrableValues C.I) :
    (D.correspondence C).LocalFormula := by
  intro R d k
  have hb : D.integrated.B R d k = D.integrated.B R d () := by
    have hk : k = () := Subsingleton.elim (α := Unit) _ _
    rw [hk]
  rw [hb, ← H.integral_B R d]
  by_cases hq : G.toMultipleGroup.IsQuasiSplit
  · rw [ite_eq_left hq]
    change _ = (∫ φ, D.data.coeff R d φ * C.I R d φ ∂D.μ R d) -
      ∫ φ, D.data.coeff R d φ * C.S R d φ ∂D.μ R d
    rw [← integral_sub (hi R d) (D.absolute_stable C H h hi hq R d)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun φ => by
      simp only [h R d φ, ite_eq_left hq, mul_sub])
  · rw [ite_eq_right hq, sub_zero]
    change _ = ∫ φ, D.data.coeff R d φ * C.I R d φ ∂D.μ R d
    exact integral_congr_ae (Filter.Eventually.of_forall fun φ => by
      simp only [h R d φ, ite_eq_right hq, sub_zero])

/-- Transport the labels, coefficients and values of a row by a change of variables
that preserves its spectral measure. -/
structure Change (R : D.data.Star) (Y : SpectralRows.{w,r}) where
  labels : C.Transport R Y.data
  embedding : ∀ d, MeasurableEmbedding (labels.index d)
  measure : ∀ d, MeasurePreserving (labels.index d) (D.μ R d) (Y.μ (labels.datum d))

namespace Change

variable {D C} {R : D.data.Star} {Y : SpectralRows.{w,r}} (T : D.Change C R Y)

theorem integral (V : ∀ d, D.data.Index R d → ℂ) (W : Y.Values)
    (h : ∀ d φ, V d φ = W (T.labels.datum d) (T.labels.index d φ)) (d : D.data.Datum R) :
    (∫ φ, D.data.coeff R d φ * V d φ ∂D.μ R d) =
      ∫ ψ, Y.data.coeff (T.labels.datum d) ψ * W (T.labels.datum d) ψ ∂Y.μ (T.labels.datum d) := by
  refine Eq.trans ?_ ((T.measure d).integral_comp (T.embedding d)
    (fun ψ => Y.data.coeff (T.labels.datum d) ψ * W (T.labels.datum d) ψ))
  exact integral_congr_ae (Filter.Eventually.of_forall fun φ =>
    congrArg₂ (· * ·) (T.labels.coeff d φ) (h d φ))

def integrated : (D.correspondence C).Transport R Y.integrated where
  datum := T.labels.datum
  index _ := Equiv.refl Unit
  weight := T.labels.weight
  coeff _ _ := rfl
  value d _ := T.integral (C.I R) Y.data.value T.labels.value d

include T in
theorem integrable (h : Y.Absolute Y.data.value) (d : D.data.Datum R) :
    Integrable (fun φ => D.data.coeff R d φ * C.I R d φ) (D.μ R d) := by
  have he := (T.measure d).integrable_comp_of_integrable (h (T.labels.datum d))
  simpa only [Function.comp_def, ← T.labels.coeff, ← T.labels.value] using he

end Change

variable {M : Type m}

/-- The same orbit data as for ordinary Levi correspondence with
measure-preserving changes of the spectral variables. -/
structure Weyl (a : M → ℂ) (Y : M → SpectralRows.{w,r}) where
  P : Type s
  X : P → LeviWeylAction.{s}
  Z : P → LeviWeylAction.{s}
  star : ↥C.matching → P
  inner : M → P
  starLabels : OrbitLabels star (fun p => (X p).levis.Orbit)
  innerLabels : OrbitLabels inner (fun p => (Z p).levis.Orbit)
  relative : ∀ p, Nonempty ((X p).relative.group ≃* (Z p).relative.group)
  starRatio : ∀ R, D.data.ratio R.val = (X (star R)).ratio
  innerRatio : ∀ j, a j = (Z (inner j)).ratio
  change : ∀ R j, star R = inner j → D.Change C R.val (Y j)

namespace Weyl

variable {D C} {a : M → ℂ} {Y : M → SpectralRows.{w,r}} (T : D.Weyl.{u,e,v,w,r,m,s} C a Y)

def classes : (D.correspondence C).Classes.{u,e,v,w,0,m,s} a (fun j => (Y j).integrated) where
  P := T.P
  X := T.X
  Z := T.Z
  star := T.star
  inner := T.inner
  starLabels := T.starLabels
  innerLabels := T.innerLabels
  relative := T.relative
  starRatio := T.starRatio
  innerRatio := T.innerRatio
  transport R j h := ⟨(T.change R j h).integrated⟩

include T in
theorem integrable (h : C.VanishingInput) (hi : ∀ j, (Y j).Absolute (Y j).data.value) :
    D.IntegrableValues C.I := by
  intro R d
  by_cases hm : R ∈ C.matching
  · let p := T.star ⟨R, hm⟩
    let j := (T.innerLabels p).some.symm ⟨(T.Z p).levis.point, MulAction.mem_orbit_self _⟩
    exact (T.change ⟨R, hm⟩ j.val j.property.symm).integrable (hi j.val) d
  · simp [h R hm d]

include T in
theorem comparison (hC : LeviCorrespondenceStatement.{u,e,v,w,0,m,s})
    (H : D.Absolute) (hl : C.LocalFormula) (h : C.VanishingInput)
    (hi : ∀ j, (Y j).Absolute (Y j).data.value) :
    D.total D.data.B = (∑ᶠ j, a j * (Y j).evaluate (Y j).data.value) -
      if G.toMultipleGroup.IsQuasiSplit then D.total C.S else 0 := by
  have hat := T.integrable h hi
  have he := (hC (D.correspondence C) a (fun j => (Y j).integrated)
    (D.formula C H hl hat) (D.vanishing C h) ⟨T.classes⟩ (fun j => (Y j).supported)
    (fun _ _ => Set.toFinite (α := Unit) _)).2.2
  have hb : D.integrated.B = D.integratedValues D.data.B := by
    funext R d k
    have hk : k = () := Subsingleton.elim (α := Unit) _ _
    rw [hk]
    exact (H.integral_B R d).symm
  rw [hb, D.aggregate] at he
  simpa only [SpectralRows.sum, correspondence, aggregate] using he

end Weyl

/-- When the source is quasisplit, transport the stable correction along
the bijection of the two sets of Levis. -/
structure Alignment (a : M → ℂ) (Y : M → SpectralRows.{w,r})
    (V : ∀ j, (Y j).Values) where
  labels : M ≃ D.data.Star
  ratio : ∀ j, D.data.ratio (labels j) = a j
  rows : ∀ j, D.Change C (labels j) (Y j)
  stable : ∀ j d i, C.S (labels j) d i =
    V j ((rows j).labels.datum d) ((rows j).labels.index d i)

namespace Alignment

variable {D C} {a : M → ℂ} {Y : M → SpectralRows.{w,r}} {V : ∀ j, (Y j).Values}
    (T : D.Alignment C a Y V)

include T in
theorem total : D.total C.S = ∑ᶠ j, a j * (Y j).evaluate (V j) := by
  symm
  refine finsum_eq_of_bijective T.labels T.labels.bijective fun j => ?_
  rw [T.ratio]
  refine congrArg (a j * ·) (Eq.symm ?_)
  refine finsum_eq_of_bijective (T.rows j).labels.datum (T.rows j).labels.datum.bijective
    fun d => ?_
  rw [(T.rows j).labels.weight, (T.rows j).integral _ _ (T.stable j) d]

include T in
theorem integrable (h : D.IntegrableValues C.S) (j : M) : (Y j).Absolute (V j) := by
  intro d
  obtain ⟨d, rfl⟩ := (T.rows j).labels.datum.surjective d
  refine ((T.rows j).measure d).integrable_comp_emb ((T.rows j).embedding d) |>.mp ?_
  simpa only [Function.comp_def, ← (T.rows j).labels.coeff, ← T.stable] using h (T.labels j) d

end Alignment

end LeviIntegrals

end Langlands.Stabilization.Ordinary.Spectral
