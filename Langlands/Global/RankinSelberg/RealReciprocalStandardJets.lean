import Langlands.Global.RankinSelberg.RealNormalizedAffineReversal
import Langlands.Global.RankinSelberg.RealStandardJetIntertwining
import Langlands.Representation.Archimedean.CoefficientJetClosedRange

/-! # Closed images of reciprocal smooth real standard jets -/

noncomputable section

open Filter Topology Langlands.Archimedean Langlands.LocalFactor.Archimedean
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach

open BanachJetActions DerivativeSmoothVectors RealExponentDeformation
open InductionStages RealAffineBlockCrossing RealAffineCharacterCrossing
open WeakTaylorAffineIntertwiner Langlands.Analysis.CoefficientJetMaps CoefficientJetClosedRange
open HigherJetClosedRange

private local instance (n : ℕ) (ds : List RealBlock) : NormedAddCommGroup (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedAddCommGroup

private local instance (n : ℕ) (ds : List RealBlock) : NormedSpace ℂ (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedSpace

variable {r m : ℕ} {bs cs : List (RealBlock × ℂ)}

local notation "N" => r + 1
local notation "I" => matrixModel ℝ N
local notation "G" => Langlands.GeneralLinear N ℝ
local notation:max "V" b:max => markedKF N b
local notation:max "E" b:max => Carrier N (List.map Prod.fst b)
local notation:max "R" b:max => RealStandardCompactBanach.representation (n := N) (List.map Prod.fst b)
local notation:max "D" b:max => DerivativeSmoothVectors I (R b)
local notation:max "S" π:max => DerivativeSmoothVectors I π
local notation:max "slope" b:max => (fun i : Fin N => positionSlope b i)

variable (r) in
/-- The coefficient actions on the fixed compact Banach carrier of a marked standard list. -/
structure MarkedExponentAction (bs : List (RealBlock × ℂ)) where
  coefficients : G → ℕ → E bs →L[ℂ] E bs
  laws : IsCoefficientAction coefficients
  exponent : IsExponentCoefficient coefficients (slope bs)
  continuous_coefficients : ∀ d, Continuous (fun p : G × E bs => coefficients p.1 d p.2)
  smooth_orbits : ∀ d v, Archimedean.IsSmoothVector I (R bs) v →
    ContMDiff I 𝓘(ℝ, E bs) ∞ (fun g => coefficients g d v)

namespace MarkedExponentAction

/-- The actual Banach representation on the length-`m` jets of a marked list. -/
abbrev representation (u : MarkedExponentAction r bs) (m : ℕ) :=
  jetRepresentation u.coefficients m u.laws

theorem isContinuous (u : MarkedExponentAction r bs) (m : ℕ) :
    IsContinuousRepresentation (u.representation m) :=
  isContinuousRepresentation_jet u.coefficients m u.laws u.continuous_coefficients

theorem exists_coordinates (u : MarkedExponentAction r bs) (m : ℕ) :
    ∃ e : S (u.representation m) ≃L[ℂ] (Fin m → D bs), HasJetCoordinates e :=
  exists_jetCoordinates u.exponent u.continuous_coefficients u.smooth_orbits

theorem nonempty_of_rank (h : realRank (bs.map Prod.fst) = N) : Nonempty (MarkedExponentAction r bs) := by
  obtain ⟨ρ, hρ, _, hf, hc, hs⟩ := realStandardExponentAction N (bs.map Prod.fst) (slope bs)
    (shiftedBlocks bs) (isExponentShift_shiftedBlocks bs h)
  exact ⟨⟨ρ, hρ, hf, hc, hs⟩⟩

end MarkedExponentAction

private theorem isClosed_range_smoothCoefficientJetMap
    {u : MarkedExponentAction r bs} {v : MarkedExponentAction r cs}
    (e : S (u.representation m) ≃L[ℂ] (Fin m → D bs))
    (e' : S (v.representation m) ≃L[ℂ] (Fin m → D cs))
    (C : ℕ → D bs →L[ℂ] D cs) (hC : IsClosed (Set.range (jetMap m C))) :
    IsClosed (Set.range (smoothCoefficientJetMap e e' C)) := by
  have he : Set.range (smoothCoefficientJetMap e e' C) = e'.symm '' Set.range (jetMap m C) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨e x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e.symm x, by simp only [smoothCoefficientJetMap, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]⟩
  rw [he]
  exact e'.symm.toHomeomorph.isClosedMap _ hC

private theorem affineJet_equivariant {u : MarkedExponentAction r bs} {v : MarkedExponentAction r cs}
    (hd : realRank (bs.map Prod.fst) = N) (he : realRank (cs.map Prod.fst) = N)
    (e : S (u.representation m) ≃L[ℂ] (Fin m → D bs)) (he₀ : HasJetCoordinates e)
    (e' : S (v.representation m) ≃L[ℂ] (Fin m → D cs)) (he₁ : HasJetCoordinates e')
    {T : ℂ → V bs →ₗ[ℂ] V cs} {B : ℕ → V bs →ₗ[ℂ] V cs} (C : ℕ → D bs →L[ℂ] D cs)
    (hC : ∀ d f, C d (ofCompactFinite (bs.map Prod.fst) f) = ofCompactFinite (cs.map Prod.fst) (B d f))
    (hT : ∀ f, RealBlockMultiplierAnalytic.IsWeaklyAnalyticAt (fun z => T z f) 0)
    (hB : HasWeakTaylorCoefficients T B)
    (hK : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k f, T z (kRep N (bs.map Prod.fst) k f) =
      kRep N (cs.map Prod.fst) k (T z f))
    (hL : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ X f, T z (markedLie hd z X f) = markedLie he z X (T z f)) :
    ∀ g x, smoothCoefficientJetMap e e' C (DerivativeSmoothVectors.representation I (u.representation m) g x) =
      DerivativeSmoothVectors.representation I (v.representation m) g (smoothCoefficientJetMap e e' C x) := by
  have h₁ := isExponentShift_shiftedBlocks bs hd 1
  have h₂ := isExponentShift_shiftedBlocks cs he 1
  apply map_smoothCoefficientJetMap h₁ h₂ u.exponent v.exponent (u.isContinuous m) (v.isContinuous m)
    e he₀ e' he₁ T B C hC hT hB (fun X f => hL.mono fun _ hz => hz X f)
  intro k f
  let k' : unitaryCompact ℝ N := ⟨Unitary.toUnits k, k.2⟩
  have hk : toUnitary N k' = k := by
    apply Subtype.ext
    rfl
  exact hK.mono fun _ hz => by simpa only [kRep, hk] using hz k' f

variable (r) in
/-- A normalized standard block crossing produces genuine smooth jet intertwiners
in both directions and a closed forward jet image at every sufficient length. -/
def RealReciprocalStandardJetsStatement : Prop :=
  ∀ {bs cs : List (RealBlock × ℂ)} (_w : BlockWord N bs cs),
    ∃ (u : MarkedExponentAction r bs) (v : MarkedExponentAction r cs) (k : ℕ)
      (A₀ : V bs →ₗ[ℂ] V cs) (C : ℕ → D bs →L[ℂ] D cs) (H : ℕ → D cs →L[ℂ] D bs),
      A₀ ≠ 0 ∧
      IsRealStandardIntertwiner N (realStandardRep N (cs.map Prod.fst))
        (realStandardLie N (cs.map Prod.fst)) (bs.map Prod.fst) A₀ ∧
      (∀ f, C 0 (ofCompactFinite (bs.map Prod.fst) f) = ofCompactFinite (cs.map Prod.fst) (A₀ f)) ∧
      ∀ m, ∃ (e : S (u.representation m) ≃L[ℂ] (Fin m → D bs))
        (e' : S (v.representation m) ≃L[ℂ] (Fin m → D cs)),
        HasJetCoordinates e ∧ HasJetCoordinates e' ∧
        (∀ g x, smoothCoefficientJetMap e e' C
          (DerivativeSmoothVectors.representation I (u.representation m) g x) =
          DerivativeSmoothVectors.representation I (v.representation m) g (smoothCoefficientJetMap e e' C x)) ∧
        (∀ g x, smoothCoefficientJetMap e' e H
          (DerivativeSmoothVectors.representation I (v.representation m) g x) =
          DerivativeSmoothVectors.representation I (u.representation m) g (smoothCoefficientJetMap e' e H x)) ∧
        (jetMap m H).comp (jetMap m C) = shift m k ∧
        (jetMap m C).comp (jetMap m H) = shift m k ∧
        (k ≤ m → IsClosed (Set.range (smoothCoefficientJetMap e e' C)))

private theorem jetMap_comp_of_scalarCauchy {u v : Type*} [AddCommGroup u] [Module ℂ u] [TopologicalSpace u]
    [ContinuousAdd u] [AddCommGroup v] [Module ℂ v] [TopologicalSpace v] [ContinuousAdd v]
    (C : ℕ → u →L[ℂ] v) (H : ℕ → v →L[ℂ] u) (k m : ℕ)
    (h : ∀ d (x : u), (∑ a ∈ Finset.range (d + 1), H (d - a) (C a x)) = if d = k then x else 0) :
    (jetMap m H).comp (jetMap m C) = shift m k := by
  let B : ℕ → u →L[ℂ] u := fun d => if d = k then ContinuousLinearMap.id ℂ u else 0
  have h₁ : (jetMap m H).comp (jetMap m C) = jetMap m B := by
    apply coefficientJetComposition
    intro d x
    rw [h]
    by_cases hd : d = k
    · simp only [B, hd, ↓reduceIte, ContinuousLinearMap.id_apply]
    · simp only [B, ite_eq_right hd, _root_.zero_apply]
  rw [h₁]
  ext x i
  rw [show B = (fun d => if d = k then ContinuousLinearMap.id ℂ u else 0) from rfl,
    jetMap_monomial_apply]
  by_cases hi : k ≤ i.val
  · rw [dite_eq_left hi, shift_apply_of_le x i hi, ContinuousLinearMap.id_apply]
  · rw [dite_eq_right hi, shift_apply_of_lt x i (Nat.lt_of_not_ge hi)]

set_option maxHeartbeats 850000 in
theorem realReciprocalStandardJets : RealReciprocalStandardJetsStatement r := by
  intro bs cs w
  obtain ⟨u⟩ := MarkedExponentAction.nonempty_of_rank w.source_rank
  obtain ⟨v⟩ := MarkedExponentAction.nonempty_of_rank w.target_rank
  obtain ⟨T, k, hT₀, hT₁, hS₁, hRec⟩ := realNormalizedAffineReversal (r := r) w
  obtain ⟨A, C, hT, hA, hC⟩ := hT₁
  obtain ⟨B, H, hS, hB, hE⟩ := hS₁
  have hA₀ : A 0 = T 0 := by
    ext f : 1
    apply Module.eval_apply_injective ℂ
    ext ℓ
    change ℓ (A 0 f) = ℓ (T 0 f)
    simpa only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one] using hA 0 f ℓ
  have hK := hRec.mono fun _ hz => hz.1
  have hK' := hRec.mono fun _ hz => hz.2.1
  have hST := smoothCauchy_of_scalar_composite hT hA hS hB hC hE hK (hRec.mono fun _ hz => hz.2.2.2.2.1)
  have hTS := smoothCauchy_of_scalar_composite hS hB hT hA hE hC hK' (hRec.mono fun _ hz => hz.2.2.2.2.2)
  have hI : IsRealStandardIntertwiner N (realStandardRep N (cs.map Prod.fst))
      (realStandardLie N (cs.map Prod.fst)) (bs.map Prod.fst) (A 0) := by
    rw [hA₀, isRealStandardIntertwiner_iff]
    have hz := hRec.self_of_nhds
    exact ⟨hz.1, fun X f => by
      simpa only [markedLie, affineLie, LinearMap.add_apply, LinearMap.smul_apply, zero_smul,
        add_zero, lie] using hz.2.2.1 X f⟩
  refine ⟨u, v, k, A 0, C, H, hA₀.symm ▸ hT₀, hI, hC 0, ?_⟩
  intro m
  obtain ⟨e, he⟩ := u.exists_coordinates m
  obtain ⟨e', he'⟩ := v.exists_coordinates m
  refine ⟨e, e', he, he', ?_, ?_, jetMap_comp_of_scalarCauchy C H k m hST,
    jetMap_comp_of_scalarCauchy H C k m hTS, ?_⟩
  · exact affineJet_equivariant w.source_rank w.target_rank e he e' he' C hC hT hA hK
      (hRec.mono fun _ hz => hz.2.2.1)
  · exact affineJet_equivariant w.target_rank w.source_rank e' he' e he H hE hS hB hK'
      (hRec.mono fun _ hz => hz.2.2.2.1)
  · intro hm
    exact isClosed_range_smoothCoefficientJetMap e e' C
      (coefficientJetClosedRange (D bs) (D cs) C H k hST hTS m hm)

end Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach
