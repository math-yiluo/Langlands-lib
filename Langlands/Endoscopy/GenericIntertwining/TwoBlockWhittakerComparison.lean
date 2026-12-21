import Langlands.Endoscopy.GenericIntertwining.BlockJacquet
import Langlands.Representation.NormalizedIntertwining.CocycleLeviContinuation

/-! # Multiplicity one for the two-block Jacquet functionals

The inverse of the transport `shahidiTargetSwap`, and the proportionality of a Whittaker
functional of a two-block induction to the transported Shahidi Jacquet functional. -/

noncomputable section

namespace Langlands.PadicField.TopologicalData

open Langlands.Shahidi GeneralLinear

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
variable {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (s : ℂ)
variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
variable (π₁ : Representation ℂ (GeneralLinear m F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear n F.Carrier) V₂)

/-- The inducing representation of Shahidi's target induction, as a scalar times the block
tensor action. -/
theorem shahidiTargetInducing_apply (g : (swappedTwoBlocks m n hm hn).parabolic F.Carrier)
    (v : PiTensorProduct ℂ (pairCarrier V₂ V₁)) :
    twist (T.parabolicHalfModulus (swappedTwoBlocks m n hm hn))
        (((swappedTwoBlocks m n hm hn).blockTensor (T.shahidiTwistedPair (-s) π₂ π₁)).comp
          ((swappedTwoBlocks m n hm hn).leviProjection F.Carrier)) g v =
      ((((T.normalizedAbs
              (Matrix.det ((swappedTwoBlocks m n hm hn).leviProjection F.Carrier g 0).val) :
              ℝ) : ℂ) ^ ((m - s) / 2)) *
          (((T.normalizedAbs
              (Matrix.det ((swappedTwoBlocks m n hm hn).leviProjection F.Carrier g 1).val) :
              ℝ) : ℂ) ^ ((s - n) / 2))) •
        (swappedTwoBlocks m n hm hn).blockTensor (pairFamily π₂ π₁)
          ((swappedTwoBlocks m n hm hn).leviProjection F.Carrier g) v := by
  change ((NNReal.sqrt (T.leviModulus (swappedTwoBlocks m n hm hn)
      ((swappedTwoBlocks m n hm hn).leviProjection F.Carrier g) : NNReal) : ℝ) : ℂ) •
    (twoBlocks n m hn hm).blockTensor
      (pairFamily (twist (T.determinantComplexPower n (-s / 2)) π₂)
        (twist (T.determinantComplexPower m (-(-s / 2))) π₁)) _ v = _
  rw [blockTensor_pairFamily_twist, LinearMap.smul_apply, smul_smul]
  congr 1
  rw [T.leviModulus_swappedTwoBlocks]
  erw [T.determinantComplexPower_apply, T.determinantComplexPower_apply]
  refine (sqrt_mul_cpow_mul_cpow
    (T.determinantNorm n ((swappedTwoBlocks m n hm hn).leviProjection F.Carrier g 0))
    (T.determinantNorm m ((swappedTwoBlocks m n hm hn).leviProjection F.Carrier g 1)) n m
    (-s / 2) (-(-s / 2))).trans ?_
  rw [show -s / 2 + (m : ℂ) / 2 = (m - s) / 2 by ring,
    show -(-s / 2) - (n : ℂ) / 2 = (s - n) / 2 by ring]
  rfl

/-- The function `y ↦ X(swapRank y)` on `GL_(m+n)(F)` attached to a vector `X` of the source
induction `I(-s, π₂ ⊗ π₁)` of the exchanged pair on `GL_(n+m)(F)`. -/
def shahidiUnswapFunction (X : T.ShahidiSourceSpace hn hm (-s) π₂ π₁)
    (y : GeneralLinear (m + n) F.Carrier) : PiTensorProduct ℂ (pairCarrier V₂ V₁) :=
  T.shahidiSourceEval hn hm (-s) π₂ π₁ X (swapRank n m F.Carrier y)

/-- The transported function is covariant for Shahidi's target induction. -/
theorem shahidiUnswapFunction_covariant (X : T.ShahidiSourceSpace hn hm (-s) π₂ π₁)
    (g : (swappedTwoBlocks m n hm hn).parabolic F.Carrier) (y : GeneralLinear (m + n) F.Carrier) :
    T.shahidiUnswapFunction hm hn s π₁ π₂ X ((g : GeneralLinear (m + n) F.Carrier) * y) =
      twist (T.parabolicHalfModulus (swappedTwoBlocks m n hm hn))
        (((swappedTwoBlocks m n hm hn).blockTensor (T.shahidiTwistedPair (-s) π₂ π₁)).comp
          ((swappedTwoBlocks m n hm hn).leviProjection F.Carrier)) g
        (T.shahidiUnswapFunction hm hn s π₁ π₂ X y) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup (n + m)
  obtain ⟨q, rfl⟩ := (swappedParabolicEquiv hm hn F.Carrier).surjective g
  rw [T.shahidiTargetInducing_apply, leviProjection_swappedParabolicEquiv]
  unfold shahidiUnswapFunction
  rw [map_mul, swappedParabolicEquiv_coe, swapRank_swapRank]
  have h := Induction.eval_covariant _ _ X q (swapRank n m F.Carrier y)
  rw [T.shahidiSwapInducing_apply] at h
  exact h

/-- The transported function has an open right stabilizer. -/
theorem shahidiUnswapFunction_stabilizer (X : T.ShahidiSourceSpace hn hm (-s) π₂ π₁) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup (m + n)
    ∃ K : OpenSubgroup (GeneralLinear (m + n) F.Carrier),
      ∀ (k : K) (y : GeneralLinear (m + n) F.Carrier),
        T.shahidiUnswapFunction hm hn s π₁ π₂ X (y * (k : GeneralLinear (m + n) F.Carrier)) =
          T.shahidiUnswapFunction hm hn s π₁ π₂ X y := by
  let := T.topology
  let := T.generalLinearTopologicalGroup (n + m)
  let := T.generalLinearTopologicalGroup (m + n)
  obtain ⟨K, hK⟩ := X.property
  refine ⟨K.comap (swapRank n m F.Carrier).toMonoidHom
    (reindexContinuous (R := F.Carrier) (finCongr (Nat.add_comm m n))).continuous, ?_⟩
  intro k y
  have h := congrArg (fun φ => φ.1 (swapRank n m F.Carrier y))
    (hK ⟨swapRank n m F.Carrier k, k.2⟩)
  unfold shahidiUnswapFunction
  rw [map_mul]
  exact h

/-- The inverse of `shahidiTargetSwap`: precomposition with `swapRank n m`. -/
def shahidiTargetUnswap :
    T.ShahidiSourceSpace hn hm (-s) π₂ π₁ →ₗ[ℂ] T.ShahidiTargetSpace hm hn s π₁ π₂ where
  toFun X :=
    letI := T.topology
    letI := T.generalLinearTopologicalGroup (m + n)
    Induction.smoothFunctionOf _ _ (T.shahidiUnswapFunction hm hn s π₁ π₂ X)
      (T.shahidiUnswapFunction_covariant hm hn s π₁ π₂ X)
      (T.shahidiUnswapFunction_stabilizer hm hn s π₁ π₂ X).choose
      (T.shahidiUnswapFunction_stabilizer hm hn s π₁ π₂ X).choose_spec
  map_add' X Y := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    rfl
  map_smul' c X := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    rfl

/-- Evaluation of the inverse transport. -/
theorem shahidiTargetUnswap_eval (X : T.ShahidiSourceSpace hn hm (-s) π₂ π₁)
    (y : GeneralLinear (m + n) F.Carrier) :
    T.shahidiTargetEval hm hn s π₁ π₂ (T.shahidiTargetUnswap hm hn s π₁ π₂ X) y =
      T.shahidiSourceEval hn hm (-s) π₂ π₁ X (swapRank n m F.Carrier y) :=
  rfl

/-- `shahidiTargetSwap` as a linear equivalence. -/
def shahidiTargetSwapEquiv :
    T.ShahidiTargetSpace hm hn s π₁ π₂ ≃ₗ[ℂ] T.ShahidiSourceSpace hn hm (-s) π₂ π₁ where
  __ := T.shahidiTargetSwap hm hn s π₁ π₂
  invFun := T.shahidiTargetUnswap hm hn s π₁ π₂
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext y
    change T.shahidiTargetEval hm hn s π₁ π₂ f (swapRank m n F.Carrier (swapRank n m F.Carrier y)) =
      T.shahidiTargetEval hm hn s π₁ π₂ f y
    rw [swapRank_swapRank]
  right_inv X := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change T.shahidiSourceEval hn hm (-s) π₂ π₁ X
        (swapRank n m F.Carrier (swapRank m n F.Carrier x)) =
      T.shahidiSourceEval hn hm (-s) π₂ π₁ X x
    rw [swapRank_swapRank]

@[simp] theorem shahidiTargetSwapEquiv_apply (f : T.ShahidiTargetSpace hm hn s π₁ π₂) :
    T.shahidiTargetSwapEquiv hm hn s π₁ π₂ f = T.shahidiTargetSwap hm hn s π₁ π₂ f := rfl

end Langlands.PadicField.TopologicalData

namespace Langlands.Endoscopy.GenericIntertwining

open GeneralLinear NormalizedIntertwining Whittaker HarmonicAnalysis BlockModels

universe u w

section General

variable {K : Type*} [Field K] [TopologicalSpace K]

/-- In a representation of Whittaker type, a functional `ℓ` on another space which a linear
equivalence `Ψ` carries to a Whittaker functional is a multiple of `J ∘ Ψ`, for any nonzero
Whittaker functional `J`. -/
theorem exists_eq_mul_of_isOfWhittakerType {k : ℕ} {θ : upperUnipotent (k + 1) K →* ℂˣ}
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GeneralLinear (k + 1) K) W}
    (hW : RankinSelberg.IsOfWhittakerType k θ ρ)
    (J : functionals (upperUnipotent (k + 1) K) θ ρ) (hJ : J.val ≠ 0)
    (Ψ : V ≃ₗ[ℂ] W) (σ : upperUnipotent (k + 1) K → V → V)
    (hΨ : ∀ u v, Ψ (σ u v) = ρ (u : GeneralLinear (k + 1) K) (Ψ v)) (ℓ : V →ₗ[ℂ] ℂ)
    (hℓ : ∀ u v, ℓ (σ u v) = (θ u : ℂ) * ℓ v) :
    ∃ κ : ℂ, ∀ v, ℓ v = κ * J.val (Ψ v) := by
  obtain ⟨e⟩ := hW.2.2
  let ℓ' : functionals (upperUnipotent (k + 1) K) θ ρ :=
    ⟨ℓ ∘ₗ Ψ.symm.toLinearMap, fun u X => by
      have h : Ψ.symm (ρ (u : GeneralLinear (k + 1) K) X) = σ u (Ψ.symm X) := by
        apply Ψ.injective
        rw [hΨ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
      rw [h, hℓ]⟩
  have hJe : e J ≠ 0 := by
    intro h0
    apply hJ
    have : J = 0 := e.injective (by rw [h0, map_zero])
    rw [this]
    rfl
  refine ⟨e ℓ' / e J, fun v => ?_⟩
  have hℓ' : ℓ' = (e ℓ' / e J) • J := by
    apply e.injective
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hJe]
  have := congrArg (fun φ : functionals (upperUnipotent (k + 1) K) θ ρ => φ.val (Ψ v)) hℓ'
  simpa [ℓ'] using this

end General

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}

local notation "T₀" => F.canonicalTopologicalData

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

local instance : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier

/-- The flat transport between parameters differing by a common shift commutes with the
upper unipotent elements, on which the twisting character `|det|^c` is trivial. -/
theorem extendParameterEquiv_upperUnipotent {N : ℕ} {B : BlockShape N}
    (π : Blocks.{u, w} T₀ B) (s s' : Fin B.length → ℂ) (c : ℂ) (hs : ∀ i, s' i = s i + c)
    (g : GeneralLinear N F.Carrier) (hg : g ∈ upperUnipotent N F.Carrier)
    (f : induced T₀ B π s) :
    extendParameterEquiv π s s' ((induced T₀ B π s).representation g f) =
      (induced T₀ B π s').representation g (extendParameterEquiv π s s' f) := by
  obtain rfl : s' = fun i => s i + c := funext hs
  have h := LinearMap.congr_fun
    ((inducedCenterShiftEquiv (π := π) s c).toIntertwiningMap.isIntertwining' g) f
  have h1 := RankinSelberg.determinantComplexPower_upperUnipotent F N c ⟨g, hg⟩
  rw [show (twist (F.canonicalTopologicalData.determinantComplexPower N c) (induced T₀ B π s).representation) g =
    ((F.canonicalTopologicalData.determinantComplexPower N c g : ℂˣ) : ℂ) • (induced T₀ B π s).representation g
    from rfl, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h
  rw [show F.canonicalTopologicalData.determinantComplexPower N c g = 1 from h1, Units.val_one, one_smul] at h
  exact h

variable {m n : ℕ} (π₀ : SmoothRep.{0, u, w} ℂ (GeneralLinear (m + 1) F.Carrier))
    (π₁ : SmoothRep.{0, u, w} ℂ (GeneralLinear (n + 1) F.Carrier))

local notation "B₀" => Shahidi.twoBlocks (m + 1) (n + 1) (Nat.succ_pos m) (Nat.succ_pos n)
local notation "π" => Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
local notation "τ" => Equiv.swap (0 : Fin 2) 1

/-- The flat transport to the balanced parameter of `s 0 - s 1`, read in Shahidi's source
induction. -/
def balancedSourceChart (s : Fin 2 → ℂ) :
    induced T₀ B₀ π s ≃ₗ[ℂ] F.canonicalTopologicalData.ShahidiSourceSpace (Nat.succ_pos m) (Nat.succ_pos n) (s 0 - s 1)
      π₀.representation π₁.representation :=
  (extendParameterEquiv π s (balancedTwoBlockParameter (s 0 - s 1))).trans
    (balancedShahidiSourceEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
      (s 0 - s 1)).toLinearEquiv

theorem leviSourceFunctional_eq_chart (ψ : UnitaryAdditiveCharacter F.Carrier)
    (J : ∀ z : ℂ, glFunctionals ψ (m + 1 + n)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos m) (Nat.succ_pos n) z π₀.representation π₁.representation))
    (s : Fin 2 → ℂ) (f : induced T₀ B₀ π s) :
    leviSourceFunctional π₀ π₁ ψ J s f = (J (s 0 - s 1)).val (balancedSourceChart π₀ π₁ s f) :=
  rfl

set_option maxHeartbeats 2000000 in
theorem balancedSourceChart_upperUnipotent (s : Fin 2 → ℂ)
    (g : GeneralLinear (m + 1 + (n + 1)) F.Carrier)
    (hg : g ∈ upperUnipotent (m + 1 + (n + 1)) F.Carrier) (f : induced T₀ B₀ π s) :
    balancedSourceChart π₀ π₁ s ((induced T₀ B₀ π s).representation g f) =
      F.canonicalTopologicalData.shahidiSource (Nat.succ_pos m) (Nat.succ_pos n) (s 0 - s 1) π₀.representation
        π₁.representation g (balancedSourceChart π₀ π₁ s f) := by
  have h1 := extendParameterEquiv_upperUnipotent π s _ _ (balancedTwoBlockParameter_shift s) g hg f
  have h2 := LinearMap.congr_fun ((balancedShahidiSourceEquiv T₀ (Nat.succ_pos m)
    (Nat.succ_pos n) π₀ π₁ (s 0 - s 1)).toIntertwiningMap.isIntertwining' g)
      (extendParameterEquiv π s (balancedTwoBlockParameter (s 0 - s 1)) f)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h2
  change (balancedShahidiSourceEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
    (s 0 - s 1)).toIntertwiningMap
      (extendParameterEquiv π s (balancedTwoBlockParameter (s 0 - s 1))
        ((induced T₀ B₀ π s).representation g f)) = _
  rw [h1]
  exact h2

set_option maxHeartbeats 2000000 in
/-- Multiplicity one on the source side: a Whittaker functional of the BlockModels source
induction is a multiple of the transported Shahidi Jacquet functional. -/
theorem source_eq_mul_leviSourceFunctional (ψ : UnitaryAdditiveCharacter F.Carrier)
    (J : ∀ z : ℂ, glFunctionals ψ (m + 1 + n)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos m) (Nat.succ_pos n) z π₀.representation π₁.representation))
    (s : Fin 2 → ℂ)
    (hW : RankinSelberg.IsOfWhittakerType (m + 1 + n) (standardCharacter ψ (m + 1 + n))
      (twoBlockInduced F m n
        (F.canonicalTopologicalData.shahidiTwistedPair (s 0 - s 1) π₀.representation π₁.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair (s 0 - s 1) π₀.representation π₁.representation 1)))
    (hJ : (J (s 0 - s 1)).val ≠ 0)
    (Ω : functionals (upperUnipotent (m + 1 + (n + 1)) F.Carrier)
      (entrywiseCharacter ψ.complex (m + 1 + (n + 1)))
      ((standard F B₀).ind (leviAction F B₀ π s))) :
    ∃ κ : ℂ, ∀ f : induced T₀ B₀ π s,
      Ω.val (source F B₀ π s f) = κ * leviSourceFunctional π₀ π₁ ψ J s f := by
  let σ : upperUnipotent (m + 1 + n + 1) F.Carrier → induced T₀ B₀ π s → induced T₀ B₀ π s :=
    fun u v => (induced T₀ B₀ π s).representation (u : GeneralLinear _ F.Carrier) v
  have hΨ : ∀ u v, balancedSourceChart π₀ π₁ s (σ u v) =
      F.canonicalTopologicalData.shahidiSource (Nat.succ_pos m) (Nat.succ_pos n) (s 0 - s 1)
        π₀.representation π₁.representation (u : GeneralLinear _ F.Carrier)
        (balancedSourceChart π₀ π₁ s v) :=
    fun u v => balancedSourceChart_upperUnipotent π₀ π₁ s u u.property v
  let ℓ : induced T₀ B₀ π s →ₗ[ℂ] ℂ := Ω.val ∘ₗ (source F B₀ π s).toLinearMap
  have hℓ : ∀ u v, ℓ (σ u v) = (standardCharacter ψ (m + 1 + n) u : ℂ) * ℓ v := by
    intro u v
    have h1 := LinearMap.congr_fun
      ((source F B₀ π s).toIntertwiningMap.isIntertwining' (u : GeneralLinear _ F.Carrier)) v
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
    have h2 := Ω.property u ((source F B₀ π s).toIntertwiningMap v)
    exact (congrArg Ω.val h1).trans h2
  have hW' : RankinSelberg.IsOfWhittakerType (m + 1 + n) (standardCharacter ψ (m + 1 + n))
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos m) (Nat.succ_pos n) (s 0 - s 1)
        π₀.representation π₁.representation) := hW
  obtain ⟨κ, hκ⟩ := exists_eq_mul_of_isOfWhittakerType hW' (J (s 0 - s 1)) hJ
    (balancedSourceChart π₀ π₁ s) σ hΨ ℓ hℓ
  exact ⟨κ, fun f => hκ f⟩

/-- The entrywise character of the rank swap of an upper unipotent element is the standard
character of the element. -/
theorem entrywiseCharacter_swapRank (ψ : UnitaryAdditiveCharacter F.Carrier) {a b : ℕ}
    (g : upperUnipotent (b + 1 + (a + 1)) F.Carrier)
    (h : Shahidi.swapRank (a + 1) (b + 1) F.Carrier g.val ∈
      upperUnipotent (a + 1 + (b + 1)) F.Carrier) :
    (entrywiseCharacter ψ.complex (a + 1 + (b + 1)) ⟨_, h⟩ : ℂ) =
      (standardCharacter ψ (b + 1 + a) g : ℂ) := by
  change ψ.complex (∑ i : Fin (a + 1 + b),
      (Shahidi.swapRank (a + 1) (b + 1) F.Carrier g.val) i.castSucc i.succ) =
    ψ.complex (∑ j : Fin (b + 1 + a), g.val j.castSucc j.succ)
  congr 1
  refine Fintype.sum_equiv (finCongr (by omega : a + 1 + b = b + 1 + a)) _ _ (fun i => ?_)
  change g.val (Fin.cast (Nat.add_comm (a + 1) (b + 1)) i.castSucc)
    (Fin.cast (Nat.add_comm (a + 1) (b + 1)) i.succ) = _
  congr 1

/-- The flat transport to the permuted balanced parameter of `s 0 - s 1`, read in Shahidi's
target induction and moved to the source induction of the exchanged pair. -/
def balancedTargetChart (s : Fin 2 → ℂ) :
    induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
        (permutedParameter (B := B₀) τ s) ≃ₗ[ℂ]
      F.canonicalTopologicalData.ShahidiSourceSpace (Nat.succ_pos n) (Nat.succ_pos m)
        (-(s 0 - s 1)) π₁.representation π₀.representation :=
  ((extendParameterEquiv (permutedBlocks (T := T₀) (B := B₀) τ π)
      (permutedParameter (B := B₀) τ s)
      (permutedParameter (B := B₀) τ (balancedTwoBlockParameter (s 0 - s 1)))).trans
    (balancedShahidiTargetEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
      (s 0 - s 1)).toLinearEquiv).trans
    (F.canonicalTopologicalData.shahidiTargetSwapEquiv (Nat.succ_pos m) (Nat.succ_pos n)
      (s 0 - s 1) π₀.representation π₁.representation)

theorem leviTargetFunctional_eq_chart (ψ : UnitaryAdditiveCharacter F.Carrier)
    (J' : ∀ z : ℂ, glFunctionals ψ (n + 1 + m)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos n) (Nat.succ_pos m) z
        π₁.representation π₀.representation))
    (s : Fin 2 → ℂ)
    (f : induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
      (permutedParameter (B := B₀) τ s)) :
    leviTargetFunctional π₀ π₁ ψ J' s f =
      (J' (-(s 0 - s 1))).val (balancedTargetChart π₀ π₁ s f) :=
  rfl

set_option maxHeartbeats 2000000 in
theorem balancedTargetChart_upperUnipotent (s : Fin 2 → ℂ)
    (g : GeneralLinear (n + 1 + (m + 1)) F.Carrier)
    (hg : g ∈ upperUnipotent (n + 1 + (m + 1)) F.Carrier)
    (f : induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
      (permutedParameter (B := B₀) τ s)) :
    balancedTargetChart π₀ π₁ s ((induced T₀ (permutedShape B₀ τ)
        (permutedBlocks (T := T₀) (B := B₀) τ π) (permutedParameter (B := B₀) τ s)).representation
          (Shahidi.swapRank (m + 1) (n + 1) F.Carrier g) f) =
      F.canonicalTopologicalData.shahidiSource (Nat.succ_pos n) (Nat.succ_pos m) (-(s 0 - s 1))
        π₁.representation π₀.representation g (balancedTargetChart π₀ π₁ s f) := by
  have h1 := extendParameterEquiv_upperUnipotent (permutedBlocks (T := T₀) (B := B₀) τ π)
    (permutedParameter (B := B₀) τ s)
    (permutedParameter (B := B₀) τ (balancedTwoBlockParameter (s 0 - s 1)))
    (-((s 0 + s 1) / 2)) (fun i => balancedTwoBlockParameter_shift s _)
    (Shahidi.swapRank (m + 1) (n + 1) F.Carrier g)
    (Shahidi.swapRank_mem_upperUnipotent (m + 1) (n + 1) F.Carrier hg) f
  have h2 := LinearMap.congr_fun ((balancedShahidiTargetEquiv T₀ (Nat.succ_pos m)
    (Nat.succ_pos n) π₀ π₁ (s 0 - s 1)).toIntertwiningMap.isIntertwining'
      (Shahidi.swapRank (m + 1) (n + 1) F.Carrier g))
      (extendParameterEquiv (permutedBlocks (T := T₀) (B := B₀) τ π)
        (permutedParameter (B := B₀) τ s)
        (permutedParameter (B := B₀) τ (balancedTwoBlockParameter (s 0 - s 1))) f)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h2
  have h3 := F.canonicalTopologicalData.shahidiTargetSwap_equivariant (Nat.succ_pos m)
    (Nat.succ_pos n) (s 0 - s 1) π₀.representation π₁.representation g
    ((balancedShahidiTargetEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
      (s 0 - s 1)).toIntertwiningMap.toLinearMap
      (extendParameterEquiv (permutedBlocks (T := T₀) (B := B₀) τ π)
        (permutedParameter (B := B₀) τ s)
        (permutedParameter (B := B₀) τ (balancedTwoBlockParameter (s 0 - s 1))) f))
  exact (congrArg (fun x => F.canonicalTopologicalData.shahidiTargetSwap (Nat.succ_pos m)
    (Nat.succ_pos n) (s 0 - s 1) π₀.representation π₁.representation
      ((balancedShahidiTargetEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
        (s 0 - s 1)).toIntertwiningMap.toLinearMap x)) h1).trans
    ((congrArg (F.canonicalTopologicalData.shahidiTargetSwap (Nat.succ_pos m)
      (Nat.succ_pos n) (s 0 - s 1) π₀.representation π₁.representation) h2).trans h3)

end Padic

end Langlands.Endoscopy.GenericIntertwining
