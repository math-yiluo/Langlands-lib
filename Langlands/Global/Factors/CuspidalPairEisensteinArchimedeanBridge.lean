import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanNumeratorStatement
import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanSection
import Langlands.Global.GeneralLinearResidualBlockSwapSectionFiber
import Langlands.Representation.NormalizedIntertwining.Archimedean.TwoBlockSwapComparison

/-! # The single-place archimedean intertwining integral -/

noncomputable section

universe u

namespace Langlands.Global.CuspidalPairEisenstein.ArchimedeanBridge

open NumberField MeasureTheory
open Langlands.Automorphic Langlands.HarmonicAnalysis Langlands.RankinSelberg
open Langlands.GeneralLinear
open Langlands.NormalizedIntertwining (permutedShape permutedParameter)
open Langlands.NormalizedIntertwining.Archimedean
open ArchimedeanPlaceModel ArchimedeanSection Oneplace
open GeneralLinearResidual (blockSwapTwistedKernel)
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 600000

set_option allowUnsafeReducibility true in
attribute [local reducible] BlockShape.rankCast BlockShape.permute

variable {F : Type u} [Field F] [NumberField F] {𝕜 : Type} [RCLike 𝕜]
  {r t : ℕ} (P : ArchimedeanPlaceModel F 𝕜)

local notation "N" => (r + t + 2)
local notation "𝓑" => blockShape r t
local notation "σ" => LocalJacquet.swapBlocks
local notation "G" => Langlands.GeneralLinear N 𝕜
local notation "Gₐ" => AdelicGL F N
local notation "Rect" S => Matrix (Fin (t + 1)) (Fin (r + 1)) S

/-- Insert a rectangular matrix at one infinite place with zero entries elsewhere. -/
def placeMatrix (X : Rect 𝕜) : Rect (Adeles F) :=
  archimedeanMatrix F r t (fun i j => Pi.single P.place (P.ringEquiv.symm (X i j)))

private abbrev completionProjection (v : InfinitePlace F) : Adeles F →+* v.Completion :=
  (evaluate v).comp (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeles F))

private theorem component_eq_map (g : Gₐ) :
    P.component g = Matrix.GeneralLinearGroup.map
      (P.ringEquiv.toRingHom.comp (completionProjection P.place)) g := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rfl

private theorem completionComponent_eq_of_component_eq {g h : Gₐ} (he : P.component g = P.component h) :
    completionComponent P.place g = completionComponent P.place h := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  apply P.ringEquiv.injective
  exact congrArg (fun a : G => a i j) he

private theorem map_openCellUnipotent {S : Type*} [CommRing S] (f : Adeles F →+* S)
    (Y : Rect (Adeles F)) :
    Matrix.GeneralLinearGroup.map f (openCellUnipotent F r t Y) =
      Langlands.GeneralLinear.reindex (finCongr (by omega : r + 1 + (t + 1) = N))
        (Shahidi.intertwiningUnipotent (r + 1) (t + 1) S (Y.map f)) := by
  unfold openCellUnipotent
  rw [map_reindex (R := Adeles F) f, map_intertwiningUnipotent (R := Adeles F) f]

private theorem component_openCellWeyl :
    P.component (openCellWeyl F r t) = LocalJacquet.openCellWeyl 𝕜 r t := by
  let f := P.ringEquiv.toRingHom.comp (completionProjection P.place)
  rw [component_eq_map]
  change Matrix.GeneralLinearGroup.map f _ = _
  unfold openCellWeyl LocalJacquet.openCellWeyl
  rw [map_reindex (R := Adeles F) f, map_blockWeyl (R := Adeles F) f]

private theorem openCellUnipotent_placeMatrix (X : Rect 𝕜) :
    openCellUnipotent F r t (placeMatrix P X) = P.inclusion N (LocalJacquet.openCellUnipotent 𝕜 r t X) := by
  let u := LocalJacquet.openCellUnipotent 𝕜 r t X
  apply ext_components
  · rw [P.finite_inclusion]
    let f := RingHom.snd (InfiniteAdeleRing F) (FiniteAdeles F)
    change Matrix.GeneralLinearGroup.map f (openCellUnipotent F r t (placeMatrix P X)) = 1
    have hX : (placeMatrix P X).map f = 0 := rfl
    rw [map_openCellUnipotent (r := r) (t := t) f, hX, Shahidi.intertwiningUnipotent_zero, map_one]
  · intro v
    by_cases hv : v = P.place
    · subst v
      apply completionComponent_eq_of_component_eq P
      rw [P.component_inclusion, component_eq_map]
      let f := P.ringEquiv.toRingHom.comp (completionProjection P.place)
      change Matrix.GeneralLinearGroup.map f (openCellUnipotent F r t (placeMatrix P X)) = u
      have hX : (placeMatrix P X).map f = X := by
        apply Matrix.ext
        intro i j
        change P.ringEquiv (Pi.single P.place (P.ringEquiv.symm (X i j)) P.place) = X i j
        rw [Pi.single_eq_same, RingEquiv.apply_symm_apply]
      rw [map_openCellUnipotent (r := r) (t := t) f, hX]
      rfl
    · rw [P.completionComponent_inclusion_of_ne u hv]
      let f := completionProjection v
      change Matrix.GeneralLinearGroup.map f (openCellUnipotent F r t (placeMatrix P X)) = 1
      have hX : (placeMatrix P X).map f = 0 := by
        apply Matrix.ext
        intro i j
        change Pi.single P.place (P.ringEquiv.symm (X i j)) v = 0
        exact Pi.single_eq_of_ne (M := fun w : InfinitePlace F => w.Completion)
          hv (P.ringEquiv.symm (X i j))
      rw [map_openCellUnipotent (r := r) (t := t) f, hX, Shahidi.intertwiningUnipotent_zero, map_one]

set_option backward.isDefEq.respectTransparency false in
private theorem kernel_placeMatrix (φ : Gₐ → ℂ) (s : ℂ) (g : Gₐ) (Z : Rect (Adeles F)) (X : Rect 𝕜) :
    blockSwapTwistedKernel (r := r) (t := t) φ s g (placeMatrix P X + Z) =
      placeSection (r := r) (t := t) P φ s
        (P.offPlace (openCellWeyl F r t * (openCellUnipotent F r t Z * g)))
        (LocalJacquet.openCellWeyl 𝕜 r t * LocalJacquet.openCellUnipotent 𝕜 r t X *
          P.component (openCellUnipotent F r t Z * g)) := by
  let W := openCellWeyl F r t
  let u := LocalJacquet.openCellUnipotent 𝕜 r t X
  let g' := openCellUnipotent F r t Z * g
  let h := P.offPlace (W * g')
  have hW : P.component W = LocalJacquet.openCellWeyl 𝕜 r t := component_openCellWeyl P
  have hc : P.component h = 1 := P.component_offPlace _
  have hcell : W * openCellUnipotent F r t (placeMatrix P X + Z) * g =
      W * P.inclusion N u * g' := by
    rw [openCellUnipotent_add, openCellUnipotent_placeMatrix]
    change W * (P.inclusion N u * openCellUnipotent F r t Z) * g = _
    simp only [g', mul_assoc]
  have hdecomp : W * P.inclusion N u * g' =
      P.inclusion N (P.component W * u * P.component g') * h := by
    apply ext_components
    · simp only [h, offPlace, map_mul, map_inv, P.finite_inclusion, inv_one, mul_one, one_mul]
    · intro v
      by_cases hv : v = P.place
      · subst v
        apply completionComponent_eq_of_component_eq P
        simp only [map_mul, P.component_inclusion, hc, mul_one]
      · simp only [map_mul, P.completionComponent_inclusion_of_ne _ hv, mul_one, one_mul]
        simp only [h, offPlace, map_mul, map_inv, P.completionComponent_inclusion_of_ne _ hv,
          inv_one, one_mul]
  change twisted (r := r) (t := t) φ s (W * openCellUnipotent F r t (placeMatrix P X + Z) * g) =
    twisted (r := r) (t := t) φ s
      (P.inclusion N (LocalJacquet.openCellWeyl 𝕜 r t * u * P.component g') * h)
  rw [hcell, hdecomp, hW]

variable [CompactSpace (AdeleQuotient F)]
  {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}

set_option backward.isDefEq.respectTransparency false in
/-- The place section, translated on the left by the central Levi sign of the block swap. -/
def intertwiningSection (φ : Gₐ → ℂ)
    (hφ : CuspidalPairEisenstein.IsSection (F := F) (r := r) (t := t) T T' φ) (s : ℂ) (g' : Gₐ) :
    inducedKFinite (placeBlocks P T T') (placeParameter r t s) :=
  translateByBlockScalar (B := 𝓑) (LocalJacquet.swapSigns 𝕜 t)
    ⟨placeSection (r := r) (t := t) P φ s (P.offPlace (openCellWeyl F r t * g')),
      placeSection_mem_inducedKFinite P T T' φ hφ s _ (P.component_offPlace _)⟩

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

set_option backward.isDefEq.respectTransparency false in
/-- For the entrywise product of the same field Haar measure, the single-place block-swap
integral is the standard intertwining integral of the sign-translated place section. -/
def PlaceIntegralIsIntertwiningIntegral : Prop :=
  ∀ (T : CuspidalOperatorRealization F r) (T' : CuspidalOperatorRealization F t)
    (φ : Gₐ → ℂ) (hφ : CuspidalPairEisenstein.IsSection (F := F) (r := r) (t := t) T T' φ)
    (s : ℂ) (μ : AdditiveHaarMeasure 𝕜),
    let π := placeBlocks P T T'
    let s' := placeParameter r t s
    ∀ (A : InducedMap (B := 𝓑) (B' := permutedShape 𝓑 σ) π s'
        (permutedBlocks (B := 𝓑) σ π) (permutedParameter (B := 𝓑) σ s')),
      IsIntertwiningIntegral (F := 𝕜) (B := 𝓑) μ σ π s' A → ∀ (g : Gₐ) (Z : Rect (Adeles F)),
        let g' := openCellUnipotent F r t Z * g
        (∫ X, blockSwapTwistedKernel (r := r) (t := t) φ s g (placeMatrix P X + Z)
          ∂(rectangularMeasure μ (t + 1) (r + 1))) =
          (A.val (intertwiningSection P φ hφ s g') : G → ℂ) (P.component g')

theorem placeIntegral_eq_intertwiningIntegral :
    PlaceIntegralIsIntertwiningIntegral (r := r) (t := t) P := by
  intro T T' φ hφ s μ π s' A hA g Z g'
  let f : inducedKFinite π s' :=
    ⟨placeSection (r := r) (t := t) P φ s (P.offPlace (openCellWeyl F r t * g')),
      placeSection_mem_inducedKFinite P T T' φ hφ s _ (P.component_offPlace _)⟩
  let _ : SigmaFinite μ.measure := by
    cases P <;> infer_instance
  have he (X : Rect 𝕜) : blockSwapTwistedKernel (r := r) (t := t) φ s g (placeMatrix P X + Z) =
      (f : G → ℂ) (LocalJacquet.openCellWeyl 𝕜 r t * LocalJacquet.openCellUnipotent 𝕜 r t X *
        P.component g') := kernel_placeMatrix P φ s g Z X
  simp only [he]
  exact LocalJacquet.integral_openCell_eq_intertwiningIntegral 𝕜 r t μ hA f (P.component g')

end Langlands.Global.CuspidalPairEisenstein.ArchimedeanBridge
