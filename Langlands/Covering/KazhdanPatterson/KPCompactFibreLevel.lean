import Langlands.Analysis.CompactFibreAction
import Langlands.Analysis.FixedFibreProjection
import Langlands.Covering.KazhdanPatterson.KPInfiniteParabolicModulus

/-! # Normalized block induction with a commuting finite action -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open scoped Classical NNReal InnerProductSpace Matrix.Norms.Operator
open MeasureTheory MeasureTheory.Measure NumberField Topology

namespace Langlands.KazhdanPatterson
open Langlands.GeneralLinear Langlands.Global Langlands.Analysis
open Langlands.TraceFormula Langlands.TraceFormula.ArchimedeanUnitary
open Langlands.TraceFormula.RestrictedTensor

variable (K : Type*) [Field K] [NumberField K] {n : ℕ} (B : BlockShape n)

local notation "G" => InfiniteAdelicGL K n
local notation "Q" => B.parabolic (InfiniteAdeles K)
local notation "L" => standardInfiniteCompact K n
local notation "A" => Fin B.length → ℝ
local notation "Y" => MonoidHom.ker (kpInfiniteBlockHeight K B)

private local instance : SecondCountableTopology G := infiniteGL_secondCountableTopology K n
private local instance : CompactSpace L := isCompact_iff_compactSpace.mp (isCompact_standardInfiniteCompact K n)
private local instance : LocallyCompactSpace Q := (B.isClosed_parabolic _).locallyCompactSpace

variable [MeasurableSpace (InfiniteAdelicGL K n)] [BorelSpace (InfiniteAdelicGL K n)]
  {F D : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Group D]
  (ν : Measure (standardInfiniteCompact K n)) [ν.IsHaarMeasure]
  (ρ : B.parabolic (InfiniteAdeles K) →* F →L[ℂ] F)
  (σ : (Fin B.length → ℝ) → D →* F →L[ℂ] F)
  (hc : ∀ a p d, ρ p ∘L σ a d = σ a d ∘L ρ p)
  (hn : ∀ p w, ‖ρ p w‖ = ‖w‖) (ht : Continuous fun x : B.parabolic (InfiniteAdeles K) × F => ρ x.1 x.2)
  (hs : ∀ t, ρ (kpInfiniteBlockSection K B t) = 1)
  (hi : ∀ a d z, ‖σ a d z‖ = ‖z‖)

local notation "H" => kpCompactBlockSpace K B ν ρ

/-- The finite component of the action in the common compact realization. -/
def kpCompactFiniteAction (a : A) : D →* H →L[ℂ] H :=
  compactFibreAction ν (kpBlockCompactAction K B ρ) (σ a)
    (fun d k => (hc a (Subgroup.inclusion inf_le_left k) d).symm)

local notation "T" => kpCompactFiniteAction K B ν ρ σ hc

omit [CompleteSpace F] in
include hi in
theorem kpCompactFiniteAction_norm (a : A) (d : D) (w : H) : ‖T a d w‖ = ‖w‖ :=
  compactFibreAction_norm ν _ _ _ (hi a) d w

omit [CompleteSpace F] in
include hi in
theorem continuous_kpCompactFiniteAction [TopologicalSpace D]
    (h : Continuous fun x : (A × D) × F => σ x.1.1 x.1.2 x.2) :
    Continuous fun x : (A × D) × H => T x.1.1 x.1.2 x.2 :=
  continuous_compactFibreAction ν (kpBlockCompactAction K B ρ) (fun x : A × D => σ x.1)
    (fun x d k => (hc x.1 (Subgroup.inclusion inf_le_left k) d).symm) Prod.snd
    (fun x => hi x.1) h

variable (U : Subgroup D) (hu : ∀ a (u : U), σ a u = σ 0 u)
local notation "S" => MonoidHom.comp (σ 0) (Subgroup.subtype U)
local notation "W" => fixedSubspace (MonoidHom.comp (σ 0) (Subgroup.subtype U))
local notation "J" => fixedFibreProjection (MonoidHom.comp (σ 0) (Subgroup.subtype U)) ν (kpCompactBlockSpace K B ν ρ)

/-- Restrict the inducing representation at infinity to the fibre fixed at level `U`. -/
def kpLevelFibreAction : Q →* W →L[ℂ] W :=
  fixedFibreAction S ρ (fun p u => hc 0 p u)

local notation "R" => kpLevelFibreAction K B ρ σ hc U

omit [CompleteSpace F] in
include hu in
theorem kpCompactFiniteAction_level_ae (a : A) (u : U) (w : H) :
    (T a u w).val =ᵐ[ν] fun k => S u (w.val k) := by
  have h := compactFibreAction_ae ν (kpBlockCompactAction K B ρ) (σ a)
    (fun d k => (hc a (Subgroup.inclusion inf_le_left k) d).symm) u.val w
  exact h.trans (Filter.Eventually.of_forall fun k => DFunLike.congr_fun (hu a u) (w.val k))

include hn ht hs hi hu in
/-- Simultaneously realize all imaginary shifts and the commuting finite
family. The compact orbit formulas at level `U` use only the fixed fibre. -/
theorem exists_kpCompactFibreLevel :
    ∃ π : A → G →* H →L[ℂ] H, (∀ a, IsUnitaryRepresentation (π a)) ∧
      (∀ a g d, π a g ∘L T a d = T a d ∘L π a g) ∧
      HasKPNormalizedBlockOrbits K B ν R π T U J := by
  let κ := kpBlockCompactAction K B ρ
  have hm (a : A) (p : Q) (v : F) : ‖kpInfiniteInducingAction K B ρ a p v‖ ^ 2 =
      (modularCharacter p : ℝ) * ‖v‖ ^ 2 := by
    rw [kpInfiniteParabolic_modularCharacter K B]
    exact kpInfiniteInducingAction_norm_sq K B ρ hn a p v
  have h (a : A) := exists_compactInductionAction ν κ (kpInfiniteBlockFactorization K B).factor
    (B.isClosed_parabolic _) (kpInfiniteGL_modularCharacter K) (hm a)
    (kpBlockCompactAction_agrees K B ρ a) (continuous_kpInfiniteInducingAction K B ρ ht a)
  choose π hp using h
  have hcomm (a : A) (g : G) (d : D) : π a g ∘L T a d = T a d ∘L π a g := by
    refine compactFibreAction_commute ν κ (σ a)
      (fun d k => (hc a (Subgroup.inclusion inf_le_left k) d).symm)
      (kpInfiniteBlockFactorization K B).factor (kpInfiniteInducingAction K B ρ a).toMonoidHom
      ?_ (π a) (hp a).2.2 g d
    intro e p
    apply ContinuousLinearMap.ext
    intro w
    change σ a e (kpInfiniteInducingScalar K B a p • ρ p w) =
      kpInfiniteInducingScalar K B a p • ρ p (σ a e w)
    rw [map_smul, ← ContinuousLinearMap.comp_apply, ← hc]
    rfl
  refine ⟨π,fun a => ⟨(hp a).1,(hp a).2.1⟩,hcomm,?_,fun a => ?_⟩
  · intro t
    apply ContinuousLinearMap.ext
    intro w
    apply Subtype.ext
    change ρ (kpInfiniteBlockSection K B t) w.val = w.val
    rw [hs]
    rfl
  refine ⟨Set.range (compactSectionVector ν κ),
    (compactSectionVector_dense ν κ).mono Submodule.subset_span, ?_⟩
  rintro _ ⟨w,rfl⟩
  obtain ⟨f,hf,hg,he⟩ := (hp a).2.2 w
  let P := (W).orthogonalProjectionOnto
  refine ⟨⟨fun x => P (f x), P.continuous.comp f.continuous⟩, ?_, ?_, ?_⟩
  · filter_upwards [fixedFibreProjection_ae S ν H (compactSectionVector ν κ w),
      compactSectionVector_ae ν κ w] with k hk hkw
    rw [hk, hkw, ← hf]
    rfl
  · intro g
    let τ := (T a).comp U.subtype
    have hnπ (g : G) (v : H) : ‖π a g v‖ = ‖v‖ :=
      (LinearMap.norm_map_iff_inner_map_map (π a g)).mpr ((hp a).2.1 g) v
    have hP := comp_fixedProjection_of_commute (τ := τ) (π a g) (π a g⁻¹)
      (inner_act_left (τ := π a) hnπ g) (fun u => hcomm a g u) (fun u => hcomm a g⁻¹ u)
    have hJ := fixedFibreProjection_fixed S ν H τ
      (kpCompactFiniteAction_level_ae K B ν ρ σ hc U hu a) (fun u => hi 0 u)
      (fun u => kpCompactFiniteAction_norm K B ν ρ σ hc hi a u)
    rw [← ContinuousLinearMap.comp_apply (π a g) (fixedProjection τ), hP,
      ContinuousLinearMap.comp_apply, hJ]
    filter_upwards [fixedFibreProjection_ae S ν H (π a g (compactSectionVector ν κ w)), hg g]
      with k hk hkg
    rw [hk,hkg]
    rfl
  · intro p g
    change P (f (p.val * g)) = kpInfiniteInducingScalar K B a p • R p (P (f g))
    rw [he]
    change P (kpInfiniteInducingScalar K B a p • ρ p (f g)) = _
    rw [map_smul]
    exact congrArg (kpInfiniteInducingScalar K B a p • ·)
      (fixedFibreAction_intertwine S ρ (fun q u => hc 0 q u) hn p (f g))

variable [IsProbabilityMeasure ν] [TopologicalSpace D] [SecondCountableTopology D]

include hn ht hs hi hu in
/-- The fibre smoothing estimate is needed only on the fixed part of the
inducing space. In particular that part alone may be finite dimensional. -/
theorem exists_kpRapidFibreLevel (m : Measure G) [m.IsHaarMeasure]
    (hcU : ∀ z, Continuous fun u : U => σ 0 u z)
    (hf : FiniteDimensional ℂ W ∨ ∀ η : Measure Y, η.IsHaarMeasure →
      IsKPFibreSmoothing η (kpInductionFibreCoordinates (kpInfiniteBlockKernel K B)) (fun z => R z.val)) :
    ∃ (π : A → G →* H →L[ℂ] H) (hπ : ∀ a, IsUnitaryRepresentation (π a)),
      (∀ a g d, π a g ∘L T a d = T a d ∘L π a g) ∧
      HasKPNormalizedBlockOrbits K B ν R π T U J ∧ IsKPRapidAtLevel m π hπ T U := by
  obtain ⟨π,hπ,hcomm,ho⟩ := exists_kpCompactFibreLevel K B ν ρ σ hc hn ht hs hi U hu
  refine ⟨π,hπ,hcomm,ho,?_⟩
  refine IsKPRapidAtLevel.of_normalizedBlocks B ν R π hπ T U J (fixedFibreReturn S ν H)
    ?_ (fun a g u => hcomm a g u) (fun z w => hn z.val w.val) ?_ ho hf
  · intro a w hw
    let : SecondCountableTopology U := inferInstanceAs (SecondCountableTopology (U : Set D))
    exact fixedFibreReturn_projection S ν H ((T a).comp U.subtype)
      (kpCompactFiniteAction_level_ae K B ν ρ σ hc U hu a) hcU w hw
  · intro w
    exact (ht.comp (continuous_subtype_val.prodMk (continuous_const (y := w.val)))).subtype_mk _

end Langlands.KazhdanPatterson
