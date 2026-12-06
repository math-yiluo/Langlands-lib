import Langlands.Automorphic.GeneralLinearCuspidalCoefficientCompactTranslate

/-! # Compact averages of all archimedean translates of a cuspidal coefficient -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 4000000

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
  Langlands.Automorphic.GroupSchemeFunctions Langlands.CompactRepresentativeWeights
  Langlands.FiniteVectors GeneralLinearGroupPoints

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)
  (S : CuspidalOperatorRealization F r)

local notation "n" => r + 1
local notation "G" => groupScheme (Fin n) (CommRingCat.of F)
local notation "A" => AdelicGroupPoints F G
local notation "K∞" => standardInfiniteCompact F n
local notation "μK" => Langlands.Analysis.compactProbabilityHaar K∞
local notation "R" => S.realization
local notation "m" => adelicHomeomorph F n
local notation "value" =>
  (fun v : S.Space => ContinuousRationalFunctions.evaluate F n ((R).toContinuous v) ∘ m)

private local instance (s : ℕ) : AddCommGroup (ContinuousRationalFunctions F s) :=
  Submodule.addCommGroup _
private local instance (s : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F s) :=
  Submodule.addCommGroup _
private local instance (s : ℕ) : AddCommGroup (AutomorphicForms F s) := Submodule.addCommGroup _
private local instance (s : ℕ) : AddCommGroup (StableAutomorphicFunctions F s) :=
  Submodule.addCommGroup _
private local instance : AddCommGroup S.Space := Submodule.addCommGroup (R).toSubmodule
private local instance : MeasurableSpace K∞ := borel _
private local instance : BorelSpace K∞ := ⟨rfl⟩

/-- A realized vector is determined by its values on the scheme points. -/
theorem realizedValue_injective {v₁ v₂ : S.Space} (h : ∀ g : A, value v₁ g = value v₂ g) :
    v₁ = v₂ := by
  apply (R).toContinuous_injective
  apply ContinuousRationalFunctions.toContinuousMap_injective F n
  apply ContinuousMap.ext
  intro x
  have hx := h ((m).symm x)
  simp only [Function.comp_apply, ContinuousMulEquiv.apply_symm_apply] at hx
  exact hx

theorem realizedValue_add (v₁ v₂ : S.Space) (g : A) :
    value (v₁ + v₂) g = value v₁ g + value v₂ g := by
  change ContinuousRationalFunctions.evaluate F n ((R).toContinuous (v₁ + v₂)) (m g) = _
  rw [map_add]
  rfl

theorem realizedValue_smul (c : ℂ) (v : S.Space) (g : A) :
    value (c • v) g = c * value v g := by
  change ContinuousRationalFunctions.evaluate F n ((R).toContinuous (c • v)) (m g) = _
  rw [map_smul]
  rfl

theorem continuous_realizedValue (v : S.Space) : Continuous (value v) :=
  (ContinuousRationalFunctions.continuous_evaluate F n _).comp (m).continuous

theorem realizedValue_compactRepresentation (k : K∞) (v : S.Space) (g : A) :
    value ((R).compactRepresentation k v) g = value v (g * compactParameter F r k) := by
  change ContinuousRationalFunctions.evaluate F n ((R).toContinuous _) (m g) =
    ContinuousRationalFunctions.evaluate F n ((R).toContinuous v) (m (g * compactParameter F r k))
  rw [OperatorRealization.evaluate_compactRepresentation, map_mul]
  change _ = ContinuousRationalFunctions.evaluate F n ((R).toContinuous v)
    (m g * (m) ((m).symm (AdelicGL.ofInfinite F n k.val)))
  rw [ContinuousMulEquiv.apply_symm_apply]

theorem realizedValue_finiteRepresentation (l : FiniteAdelicGL F n) (v : S.Space) (g : A) :
    value ((R).finiteRepresentation l v) g =
      value v (g * (m).symm (AdelicGL.ofFinite F n l)) := by
  change ContinuousRationalFunctions.evaluate F n ((R).toContinuous _) (m g) =
    ContinuousRationalFunctions.evaluate F n ((R).toContinuous v)
      (m (g * (m).symm (AdelicGL.ofFinite F n l)))
  rw [OperatorRealization.evaluate_finiteRepresentation, map_mul,
    ContinuousMulEquiv.apply_symm_apply]

omit [CompactSpace (AdeleQuotient F)] in
/-- Finite adelic points commute with archimedean points of the scheme. -/
theorem finitePoint_mul_archimedeanAdelicHom (l : FiniteAdelicGL F n)
    (b : InfiniteAdelicGL F n) :
    (m).symm (AdelicGL.ofFinite F n l) * archimedeanAdelicHom F r b =
      archimedeanAdelicHom F r b * (m).symm (AdelicGL.ofFinite F n l) := by
  have hFinite : (m).symm (AdelicGL.ofFinite F n l) =
      AdelicGroupPoints.ofFinite F G ((finiteHomeomorph F n).symm l) := by
    apply (m).injective
    rw [adelicHomeomorph_ofFinite, (m).apply_symm_apply, (finiteHomeomorph F n).apply_symm_apply]
  rw [hFinite, archimedeanAdelicHom_apply]
  exact ofFinite_mul_archimedeanAdelicPoint F r _ b

/-- **Compact averages of archimedean translates.** For a realization trivial on the
positive split centre, a vector `v` and a weight `w` with finite-dimensional left
translation orbit, one finite-dimensional subspace contains, for every archimedean
point `a`, a vector whose values are the averages over the standard compact subgroup of
the right translates of `v` by `k a` against `w`. -/
def GeneralLinearCuspidalCoefficientTranslateSpanStatement : Prop :=
  CuspidalPairPoles.IsTrivialOnSplitCentre S →
    ∀ (v : S.Space) (w : C(K∞, ℂ)), w ∈ finiteWeights →
    ∃ E : Submodule ℂ S.Space, FiniteDimensional ℂ E ∧
      ∀ a : InfiniteAdelicGL F n, ∃ v' ∈ E, ∀ g : A,
        value v' g =
          ∫ k, w k * value v (g * (compactParameter F r k * archimedeanAdelicHom F r a)) ∂μK

theorem generalLinearCuspidalCoefficientTranslateSpan :
    GeneralLinearCuspidalCoefficientTranslateSpanStatement F r S := by
  classical
  intro hS v w hw
  have hT := generalLinearCuspidalCoefficientCompactTranslate F r S hS
  let W := orbitSubrepresentation (leftRegular (K := K∞)) w
  have hWfin : FiniteDimensional ℂ W.toSubmodule := hw
  have hWmem (u : C(K∞, ℂ)) (hu : u ∈ W.toSubmodule) :
      u ∈ (finiteWeights : StarSubalgebra ℂ C(K∞, ℂ)) :=
    isFiniteVector_of_mem leftRegular W hu
  let f (a : InfiniteAdelicGL F n) (g : A) (k : K∞) : ℂ :=
    value v (g * (compactParameter F r k * archimedeanAdelicHom F r a))
  have hfc (a : InfiniteAdelicGL F n) (g : A) : Continuous (f a g) :=
    (continuous_realizedValue F r S v).comp
      (continuous_const.mul ((compactParameter F r).continuous.mul continuous_const))
  have hint (a : InfiniteAdelicGL F n) (g : A) (u : C(K∞, ℂ)) :
      Integrable (fun k => u k * f a g k) μK :=
    (u.continuous.mul (hfc a g)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let X (a : InfiniteAdelicGL F n) (u : W.toSubmodule) : S.Space :=
    (hT v a u.val (hWmem u.val u.property)).choose
  have hX (a : InfiniteAdelicGL F n) (u : W.toSubmodule) (g : A) :
      value (X a u) g = ∫ k, u.val k * f a g k ∂μK :=
    (hT v a u.val (hWmem u.val u.property)).choose_spec g
  let Φ (a : InfiniteAdelicGL F n) : W.toSubmodule →ₗ[ℂ] S.Space :=
    { toFun := X a
      map_add' := fun u₁ u₂ => realizedValue_injective F r S fun g => by
        rw [realizedValue_add, hX, hX, hX, ← integral_add (hint a g _) (hint a g _)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        change ((u₁.val + u₂.val) k) * f a g k = _
        rw [ContinuousMap.add_apply, add_mul]
      map_smul' := fun c u => realizedValue_injective F r S fun g => by
        rw [RingHom.id_apply, realizedValue_smul, hX, hX, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        change ((c • u.val) k) * f a g k = _
        rw [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc] }
  have hΦ (a : InfiniteAdelicGL F n) (u : W.toSubmodule) : Φ a u = X a u := rfl
  obtain ⟨L, hL⟩ := (R).finiteRepresentation_isSmooth v
  have hLevel (a : InfiniteAdelicGL F n) (u : W.toSubmodule) (z : L) :
      (R).finiteRepresentation z.val (X a u) = X a u :=
    realizedValue_injective F r S fun g => by
      rw [realizedValue_finiteRepresentation, hX, hX]
      refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      change u.val k * value v (g * (m).symm (AdelicGL.ofFinite F n z.val) *
        (compactParameter F r k * archimedeanAdelicHom F r a)) = u.val k * f a g k
      have hk : compactParameter F r k * archimedeanAdelicHom F r a =
          archimedeanAdelicHom F r (k.val * a) := by
        rw [map_mul]
        rfl
      have hLz : (R).finiteRepresentation z.val v = v := hL z
      rw [hk, mul_assoc, finitePoint_mul_archimedeanAdelicHom, ← mul_assoc,
        ← realizedValue_finiteRepresentation, hLz]
      change _ = u.val k * value v (g * (compactParameter F r k * archimedeanAdelicHom F r a))
      rw [hk]
  have hCompact (a : InfiniteAdelicGL F n) (u : W.toSubmodule) (k₀ : K∞) :
      X a (W.toRepresentation k₀ u) = (R).compactRepresentation k₀ (X a u) :=
    realizedValue_injective F r S fun g => by
      rw [realizedValue_compactRepresentation, hX, hX]
      rw [← integral_mul_left_eq_self (fun k => (W.toRepresentation k₀ u).val k * f a g k) k₀]
      refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      change leftRegular k₀ u.val (k₀ * k) * f a g (k₀ * k) = _
      rw [leftRegular_apply, inv_mul_cancel_left]
      change u.val k * value v (g * (compactParameter F r (k₀ * k) * archimedeanAdelicHom F r a)) =
        u.val k * value v (g * compactParameter F r k₀ *
          (compactParameter F r k * archimedeanAdelicHom F r a))
      have hmul : compactParameter F r (k₀ * k) =
          compactParameter F r k₀ * compactParameter F r k :=
        archimedeanAdelicPoint_mul F r _ _
      rw [hmul, mul_assoc, mul_assoc]
  let b := Module.finBasis ℂ W.toSubmodule
  let e := b.equivFun
  let σ : Representation ℂ K∞ (Fin (Module.finrank ℂ W.toSubmodule) → ℂ) :=
    { toFun := fun k => e.toLinearMap ∘ₗ W.toRepresentation k ∘ₗ e.symm.toLinearMap
      map_one' := LinearMap.ext fun x => by simp
      map_mul' := fun k₁ k₂ => LinearMap.ext fun x => by simp [Module.End.mul_apply] }
  have hσ (k : K∞) (x : Fin (Module.finrank ℂ W.toSubmodule) → ℂ) :
      σ k x = e (W.toRepresentation k (e.symm x)) := rfl
  let J := jointMultiplicitySpace (R).finiteRepresentation (R).compactRepresentation
    L.toSubgroup σ
  have hJ : FiniteDimensional ℂ J := S.isJointlyAdmissible L _ σ
  have hΨ (a : InfiniteAdelicGL F n) : Φ a ∘ₗ e.symm.toLinearMap ∈ J := by
    refine (mem_jointMultiplicitySpace _ _ _ σ _).mpr ⟨fun x => ?_, fun k x => ?_⟩
    · intro z
      exact hLevel a (e.symm x) z
    · change X a (e.symm (σ k x)) = (R).compactRepresentation k (X a (e.symm x))
      rw [hσ, LinearEquiv.symm_apply_apply]
      exact hCompact a _ k
  have hw₀ : w ∈ W.toSubmodule := self_mem_orbitSpan leftRegular w
  let w₀ : W.toSubmodule := ⟨w, hw₀⟩
  let ev : J →ₗ[ℂ] S.Space := (LinearMap.applyₗ (e w₀)).comp J.subtype
  have hE : FiniteDimensional ℂ (LinearMap.range ev) := by
    have := hJ
    exact Module.Finite.range ev
  refine ⟨LinearMap.range ev, hE, fun a =>
    ⟨X a w₀, ?_, fun g => hX a w₀ g⟩⟩
  refine ⟨⟨_, hΨ a⟩, ?_⟩
  exact congrArg (X a) (e.symm_apply_apply w₀)

end Langlands.Automorphic.DiscreteHeckeIsolation
