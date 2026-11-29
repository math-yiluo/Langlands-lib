import Langlands.Global.RankinSelberg.RealStandardJetLie
import Langlands.Global.RankinSelberg.RealSmoothWhittakerEvaluation
import Langlands.Representation.Archimedean.BanachJetTopology
import Langlands.Representation.Archimedean.SmoothRealGroupIntertwining
import Langlands.Representation.Archimedean.WeakTaylorAffineIntertwiner

/-! # Intertwining the genuine smooth action on real standard jets -/

noncomputable section

open Filter Langlands.Archimedean Langlands.LocalFactor.Archimedean
open BanachJetActions DerivativeSmoothVectors RealExponentDeformation
open Langlands.Analysis.CoefficientJetMaps
open WeakTaylorAffineIntertwiner
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach

section AlgebraicJets

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

private def applyCoefficients {m : ℕ} (B : ℕ → V →ₗ[ℂ] W) (f : Fin m → V) (i : Fin m) : W :=
  ∑ j : Fin m, if j.val ≤ i.val then B (i.val - j.val) (f j) else 0

private def applyAffine {U : Type*} [AddCommGroup U] [Module ℂ U]
    {m : ℕ} (D N : U →ₗ[ℂ] U) (f : Fin m → U) (i : Fin m) : U :=
  D (f i) + ∑ j : Fin m, if j.val + 1 = i.val then N (f j) else 0

private def affineCoefficient {U : Type*} [AddCommGroup U] [Module ℂ U]
    (D N : U →ₗ[ℂ] U) (d : ℕ) : U →ₗ[ℂ] U :=
  if d = 0 then D else if d = 1 then N else 0

private theorem applyCoefficients_affine {m : ℕ} (D N : V →ₗ[ℂ] V) (f : Fin m → V) :
    applyCoefficients (affineCoefficient D N) f = applyAffine D N f := by
  funext i
  unfold applyAffine applyCoefficients
  rw [← Fintype.sum_ite_eq' i (fun j => D (f j)), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hji : j.val ≤ i.val
  · have hz : i.val - j.val = 0 ↔ j = i := ⟨fun h => Fin.ext (by omega), fun h => by simp [h]⟩
    have ho : i.val - j.val = 1 ↔ j.val + 1 = i.val := by omega
    simp only [hji, ↓reduceIte, affineCoefficient, hz, ho]
    by_cases hj : j = i
    · simp [hj]
    · by_cases hj' : j.val + 1 = i.val <;> simp [hj, hj']
  · have hne : j ≠ i := fun h => hji (by simp [h])
    have hne' : j.val + 1 ≠ i.val := by omega
    simp [hji, hne, hne']

private theorem coefficient_convolution_right
    (B : ℕ → V →ₗ[ℂ] W) (D N : V →ₗ[ℂ] V) (d : ℕ) (v : V) :
    (∑ a ∈ Finset.range (d + 1), B (d - a) (affineCoefficient D N a v)) =
      B d (D v) + (if d = 0 then 0 else B (d - 1) (N v)) := by
  calc
    _ = ∑ a ∈ Finset.range (d + 1),
          ((if a = 0 then B d (D v) else 0) + (if a = 1 then B (d - 1) (N v) else 0)) := by
      apply Finset.sum_congr rfl
      intro a _
      rcases a with _ | _ | a <;> simp [affineCoefficient]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      by_cases hd : d = 0 <;> simp [hd, Finset.sum_ite_eq']

private theorem coefficient_convolution_left
    (B : ℕ → V →ₗ[ℂ] W) (D N : W →ₗ[ℂ] W) (d : ℕ) (v : V) :
    (∑ a ∈ Finset.range (d + 1), affineCoefficient D N (d - a) (B a v)) =
      D (B d v) + (if d = 0 then 0 else N (B (d - 1) v)) := by
  cases d with
  | zero => simp [affineCoefficient]
  | succ d =>
    calc
      _ = ∑ a ∈ Finset.range (d + 1 + 1),
          ((if a = d + 1 then D (B (d + 1) v) else 0) + (if a = d then N (B d v) else 0)) := by
        apply Finset.sum_congr rfl
        intro a ha
        have h := Finset.mem_range.mp ha
        have hz : d + 1 - a = 0 ↔ a = d + 1 := by omega
        have ho : d + 1 - a = 1 ↔ a = d := by omega
        simp only [affineCoefficient, hz, ho]
        by_cases hac : a = d + 1
        · simp [hac]
        · by_cases hae : a = d <;> simp [hac, hae]
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_ite_eq']

private theorem applyCoefficients_commutes_affine {m : ℕ}
    (B : ℕ → V →ₗ[ℂ] W) (D N : V →ₗ[ℂ] V) (D' N' : W →ₗ[ℂ] W)
    (h : ∀ d v, B d (D v) + (if d = 0 then 0 else B (d - 1) (N v)) =
      D' (B d v) + (if d = 0 then 0 else N' (B (d - 1) v)))
    (f : Fin m → V) :
    applyCoefficients B (applyAffine D N f) = applyAffine D' N' (applyCoefficients B f) := by
  let : TopologicalSpace V := ⊥
  let : TopologicalSpace W := ⊥
  let : DiscreteTopology V := discreteTopology_bot V
  let : DiscreteTopology W := discreteTopology_bot W
  let Bc (d : ℕ) : V →L[ℂ] W := ⟨B d, continuous_of_discreteTopology⟩
  let Dc (d : ℕ) : V →L[ℂ] V := ⟨affineCoefficient D N d, continuous_of_discreteTopology⟩
  let Dc' (d : ℕ) : W →L[ℂ] W := ⟨affineCoefficient D' N' d, continuous_of_discreteTopology⟩
  let C (d : ℕ) : V →L[ℂ] W := ∑ a ∈ Finset.range (d + 1), (Bc (d - a)).comp (Dc a)
  have hC (d : ℕ) (v : V) : (∑ a ∈ Finset.range (d + 1), Dc' (d - a) (Bc a v)) = C d v := by
    simp only [C, sum_apply, ContinuousLinearMap.comp_apply]
    change (∑ a ∈ Finset.range (d + 1), affineCoefficient D' N' (d - a) (B a v)) =
      ∑ a ∈ Finset.range (d + 1), B (d - a) (affineCoefficient D N a v)
    rw [coefficient_convolution_right, coefficient_convolution_left, h d v]
  have hc₁ := coefficientJetComposition V V W Dc Bc C
    (fun _ _ => by simp [C]) m
  have hc₂ := coefficientJetComposition V W W Bc Dc' C hC m
  have ha (g : Fin m → V) : jetMap m Bc g = applyCoefficients B g := by
    funext i
    rw [jetMap_apply]
    rfl
  have hd : jetMap m Dc f = applyAffine D N f := by
    rw [← applyCoefficients_affine]
    funext i
    rw [jetMap_apply]
    rfl
  have hd' (g : Fin m → W) : jetMap m Dc' g = applyAffine D' N' g := by
    rw [← applyCoefficients_affine]
    funext i
    rw [jetMap_apply]
    rfl
  have he := DFunLike.congr_fun (hc₁.trans hc₂.symm) f
  simpa only [ContinuousLinearMap.comp_apply, hd, ha, hd'] using he

end AlgebraicJets

section StandardJets

variable {r m : ℕ}

local notation "rank" => (r + 1)
local notation "G" => Langlands.GeneralLinear rank ℝ
local notation "M" => Matrix (Fin rank) (Fin rank) ℝ
local notation "K" => Matrix.unitaryGroup (Fin rank) ℝ
local notation "I" => matrixModel ℝ rank
local notation:max "E" ds:max => Carrier rank ds
local notation:max "R" ds:max => RealStandardCompactBanach.representation (n := rank) ds
local notation:max "D" π:max => DerivativeSmoothVectors I π
local notation:max "V" ds:max => KF rank ds

private local instance (p : ℕ) (ds : List RealBlock) : NormedAddCommGroup (Carrier p ds) :=
  (closureSubmodule (n := p) ds).normedAddCommGroup

private local instance (p : ℕ) (ds : List RealBlock) : NormedSpace ℂ (Carrier p ds) :=
  (closureSubmodule (n := p) ds).normedSpace

private def algebraicVector {ds : List RealBlock} (v : V ds) : D (R ds) :=
  (compactFiniteEquiv ds v).val

private theorem value_algebraicVector {ds : List RealBlock} (v : V ds) :
    derivativeCLM I (R ds) [] (algebraicVector v) = compactFiniteValue ds v :=
  toSmooth_derivativeEquiv ds ⟨v.val, v.2.1⟩

variable {ds : List RealBlock} {a : Fin (r + 1) → ℂ}
variable {ρ : Langlands.GeneralLinear (r + 1) ℝ → ℕ → Carrier (r + 1) ds →L[ℂ] Carrier (r + 1) ds}
  {hρ : IsCoefficientAction ρ}

/-- Product coordinates on genuine smooth exponent jets have the same empty-word
values as the underlying Banach jet. -/
def HasJetCoordinates
    (e : D (jetRepresentation ρ m hρ) ≃L[ℂ] (Fin m → D (R ds))) : Prop :=
  ∀ (x : D (jetRepresentation ρ m hρ)) (i : Fin m), derivativeCLM I (R ds) [] (e x i) = derivativeCLM I (jetRepresentation ρ m hρ) [] x i

/-- The smooth topology of an exponent jet is the product of those of its
coefficients in the undeformed standard model. -/
theorem exists_jetCoordinates (hf : IsExponentCoefficient ρ a)
    (hc : ∀ d, Continuous (fun p : G × E ds => ρ p.1 d p.2))
    (hs : ∀ d v, Archimedean.IsSmoothVector I (R ds) v →
      ContMDiff I 𝓘(ℝ, E ds) ∞ (fun g => ρ g d v)) :
    ∃ e : D (jetRepresentation ρ m hρ) ≃L[ℂ] (Fin m → D (R ds)), HasJetCoordinates e := by
  have hb : constantRepresentation ρ hρ = R ds := by
    apply MonoidHom.ext
    intro g
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    ext k
    change (ρ g 0 v).val k = _
    rw [hf]
    simp
  have ht : BanachJetTopologyStatement ρ hρ := banachJetTopology ρ hρ
  unfold BanachJetTopologyStatement at ht
  rw [hb] at ht
  obtain ⟨e, he⟩ := ht hc hs m
  exact ⟨e, he⟩

private def algebraicJet (e : D (jetRepresentation ρ m hρ) ≃L[ℂ] (Fin m → D (R ds))) (f : Fin m → V ds) : D (jetRepresentation ρ m hρ) :=
  e.symm (fun i => algebraicVector (f i))

private theorem denseRange_algebraicJet (e : D (jetRepresentation ρ m hρ) ≃L[ℂ] (Fin m → D (R ds))) :
    DenseRange (algebraicJet e) :=
  e.symm.surjective.denseRange.comp
    (DenseRange.piMap (fun _ : Fin m => denseRange_compactFiniteEquiv (r := r) ds))
    e.symm.continuous

private theorem value_algebraicJet (e : D (jetRepresentation ρ m hρ) ≃L[ℂ] (Fin m → D (R ds)))
    (he : HasJetCoordinates e) (f : Fin m → V ds) (i : Fin m) :
    (toSmooth I (jetRepresentation ρ m hρ) (algebraicJet e f)).val i = compactFiniteValue ds (f i) := by
  have h := (he (algebraicJet e f) i).symm
  rw [algebraicJet, ContinuousLinearEquiv.apply_symm_apply, value_algebraicVector] at h
  exact h

private theorem jet_operator_algebraic {ds₁ : List RealBlock}
    (e : D (jetRepresentation ρ m hρ) ≃L[ℂ] (Fin m → D (R ds))) (he : HasJetCoordinates e)
    (h₁ : IsExponentShift rank ds ds₁ a 1) (hf : IsExponentCoefficient ρ a)
    (X : M) (f : Fin m → V ds) :
    operator I (jetRepresentation ρ m hρ) X (algebraicJet e f) =
      algebraicJet e (applyAffine (realStandardLie rank ds (1 ⊗ₜ X)) (lieIncrement h₁ X) f) := by
  apply (toSmooth I (jetRepresentation ρ m hρ)).injective
  apply Subtype.ext
  funext i
  rw [value_algebraicJet e he]
  change derivativeCLM I (jetRepresentation ρ m hρ) [X] (algebraicJet e f) i = _
  exact jetLie_apply_compactFinite ρ h₁ hf hρ f _ (value_algebraicJet e he f) X i

private theorem jet_compact_algebraic
    (e : D (jetRepresentation ρ m hρ) ≃L[ℂ] (Fin m → D (R ds))) (he : HasJetCoordinates e)
    (hf : IsExponentCoefficient ρ a) (k : K) (f : Fin m → V ds) :
    DerivativeSmoothVectors.representation I (jetRepresentation ρ m hρ) (Unitary.toUnits k) (algebraicJet e f) =
      algebraicJet e (fun i => realStandardRep rank ds k (f i)) := by
  apply (toSmooth I (jetRepresentation ρ m hρ)).injective
  apply Subtype.ext
  funext i
  rw [value_algebraicJet e he]
  change (jetRepresentation ρ m hρ) (Unitary.toUnits k) (toSmooth I (jetRepresentation ρ m hρ) (algebraicJet e f)).val i = _
  rw [jet_apply_unitary ρ hf hρ, value_algebraicJet e he, ← value_algebraicVector,
    ← value_algebraicVector]
  have h := (isSmoothGKIntertwiner_compactFiniteEquiv (n := rank) ds).1 k (f i)
  change algebraicVector (realStandardRep rank ds k (f i)) =
    DerivativeSmoothVectors.representation I (R ds) (Unitary.toUnits k) (algebraicVector (f i)) at h
  rw [h]
  rfl

variable {es : List RealBlock}
variable {σ : Langlands.GeneralLinear (r + 1) ℝ → ℕ → Carrier (r + 1) es →L[ℂ] Carrier (r + 1) es}
  {hσ : IsCoefficientAction σ}

/-- The continuous jet map given by coefficient convolution in the smooth
standard coordinates. -/
def smoothCoefficientJetMap (e : D (jetRepresentation ρ m hρ) ≃L[ℂ] (Fin m → D (R ds)))
    (e' : D (jetRepresentation σ m hσ) ≃L[ℂ] (Fin m → D (R es))) (C : ℕ → D (R ds) →L[ℂ] D (R es)) :
    D (jetRepresentation ρ m hρ) →L[ℂ] D (jetRepresentation σ m hσ) :=
  e'.symm.toContinuousLinearMap.comp ((jetMap m C).comp e.toContinuousLinearMap)

private theorem jet_map_algebraic
    (e : D (jetRepresentation ρ m hρ) ≃L[ℂ] (Fin m → D (R ds))) (e' : D (jetRepresentation σ m hσ) ≃L[ℂ] (Fin m → D (R es)))
    (B : ℕ → V ds →ₗ[ℂ] V es) (C : ℕ → D (R ds) →L[ℂ] D (R es))
    (hC : ∀ d v, C d (algebraicVector v) = algebraicVector (B d v)) (f : Fin m → V ds) :
    smoothCoefficientJetMap e e' C (algebraicJet e f) = algebraicJet e' (applyCoefficients B f) := by
  apply e'.injective
  funext i
  simp only [smoothCoefficientJetMap, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, algebraicJet, ContinuousLinearEquiv.apply_symm_apply,
    jetMap_apply, applyCoefficients]
  let L : V es →ₗ[ℂ] D (R es) := (smoothKFinite ℝ rank (R es)).subtype.comp
    (compactFiniteEquiv es).toLinearMap
  change _ = L _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hj
  · exact hC _ _
  · exact (map_zero L).symm

/-- Continuous extensions of the weak Taylor coefficients of an affine
standard intertwining family intertwine the genuine smooth jet actions. -/
def RealStandardJetIntertwiningStatement : Prop :=
  ∀ {ds₁ es₁ : List RealBlock} {b : Fin rank → ℂ}
    (h₁ : IsExponentShift rank ds ds₁ a 1) (h₂ : IsExponentShift rank es es₁ b 1)
    (_hf : IsExponentCoefficient ρ a) (_hf' : IsExponentCoefficient σ b)
    (_hc : IsContinuousRepresentation (jetRepresentation ρ m hρ))
    (_hc' : IsContinuousRepresentation (jetRepresentation σ m hσ))
    (e : D (jetRepresentation ρ m hρ) ≃L[ℂ] (Fin m → D (R ds))) (_he : HasJetCoordinates e)
    (e' : D (jetRepresentation σ m hσ) ≃L[ℂ] (Fin m → D (R es))) (_he' : HasJetCoordinates e')
    (T : ℂ → V ds →ₗ[ℂ] V es) (B : ℕ → V ds →ₗ[ℂ] V es)
    (C : ℕ → D (R ds) →L[ℂ] D (R es))
    (_hC : ∀ d v, C d (compactFiniteEquiv ds v).val = (compactFiniteEquiv es (B d v)).val)
    (_hT : ∀ v, RealBlockMultiplierAnalytic.IsWeaklyAnalyticAt (fun z => T z v) 0)
    (_hB : HasWeakTaylorCoefficients T B)
    (_hLie : ∀ (X : M) v, ∀ᶠ z in 𝓝 (0 : ℂ),
      T z (realStandardLie rank ds (1 ⊗ₜ X) v + z • lieIncrement h₁ X v) =
        realStandardLie rank es (1 ⊗ₜ X) (T z v) + z • lieIncrement h₂ X (T z v))
    (_hK : ∀ (k : K) v, ∀ᶠ z in 𝓝 (0 : ℂ),
      T z (realStandardRep rank ds k v) = realStandardRep rank es k (T z v))
    (g : G) (x : D (jetRepresentation ρ m hρ)),
    smoothCoefficientJetMap e e' C (DerivativeSmoothVectors.representation I (jetRepresentation ρ m hρ) g x) =
      DerivativeSmoothVectors.representation I (jetRepresentation σ m hσ) g (smoothCoefficientJetMap e e' C x)

theorem map_smoothCoefficientJetMap :
    RealStandardJetIntertwiningStatement (m := m) (a := a) (hρ := hρ) (hσ := hσ) := by
  intro ds₁ es₁ b h₁ h₂ hf hf' hc hc' e he e' he' T B C hC hT hB hLie hK g x
  let J := smoothCoefficientJetMap e e' C
  have hmap := jet_map_algebraic e e' B C hC
  have hd := denseRange_algebraicJet e
  apply map_representation_real_of_compact_and_lie (jetRepresentation ρ m hρ) (jetRepresentation σ m hσ) hc hc' J
  · intro X x
    have hEq := hd.equalizer
      (J.continuous.comp (continuous_operator I (jetRepresentation ρ m hρ) X))
      ((continuous_operator I (jetRepresentation σ m hσ) X).comp J.continuous)
    refine congrFun (hEq (funext fun f => ?_)) x
    change J (operator I (jetRepresentation ρ m hρ) X (algebraicJet e f)) = operator I (jetRepresentation σ m hσ) X (J (algebraicJet e f))
    rw [jet_operator_algebraic e he h₁ hf, show J = smoothCoefficientJetMap e e' C from rfl,
      hmap, hmap, jet_operator_algebraic e' he' h₂ hf']
    congr 1
    exact applyCoefficients_commutes_affine B _ _ _ _
      (weakTaylorAffineIntertwiner T B _ _ _ _ hT hB (hLie X)) f
  · intro k x
    let u := Unitary.toUnits k
    have hEq := hd.equalizer
      (J.continuous.comp (SmoothAction.derivativeAction I (jetRepresentation ρ m hρ) u).continuous)
      ((SmoothAction.derivativeAction I (jetRepresentation σ m hσ) u).continuous.comp J.continuous)
    refine congrFun (hEq (funext fun f => ?_)) x
    change J (DerivativeSmoothVectors.representation I (jetRepresentation ρ m hρ) u (algebraicJet e f)) =
      DerivativeSmoothVectors.representation I (jetRepresentation σ m hσ) u (J (algebraicJet e f))
    have hb (d : ℕ) (v : V ds) :
        B d (realStandardRep rank ds k v) = realStandardRep rank es k (B d v) := by
      have hw := weakTaylorAffineIntertwiner T B (realStandardRep rank ds k) 0
        (realStandardRep rank es k) 0 hT hB (fun v => by simpa using hK k v) d v
      simpa only [LinearMap.zero_apply, map_zero, ite_self, add_zero] using hw
    rw [show u = Unitary.toUnits k from rfl, jet_compact_algebraic e he hf,
      show J = smoothCoefficientJetMap e e' C from rfl, hmap, hmap, jet_compact_algebraic e' he' hf']
    congr 1
    funext i
    simp only [applyCoefficients, map_sum]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [hb]

end StandardJets

end Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach
