import Langlands.Shimura.PEL.HarrisTaylorCMBettiLatticeScalarExtension
import Langlands.Shimura.PEL.HarrisTaylorCMBettiLatticeDescent
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Evaluation of rational Betti sections on a connected open -/

noncomputable section

open CategoryTheory TopologicalSpace Topology
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.Global AdelicFunctoriality Langlands.Shimura.Coefficients

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Langlands.Global.FinitePlace ℚ) (U : SmallCMLevel D)

local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "Points" => (C.Domain × Gf)
local notation "Sh" => cmHarrisComplexPoints D C U
local notation "q" => cmHarrisComplexProjection D C U
local notation "B" => K ⊗[ℚ] FiniteCompletion ℚ p
local notation "R" => HarrisCoefficientIntegers K p
local notation "V" => B ⊗[K] W
local notation "ℓ" => harrisCoefficientPrime p
local notation "Kf" => CompactOpenLevel.inverseOpposite U.obj
local notation "diag" => D.rationalInvolution.finiteAdelicDiagonal
local notation "ract" => cmHarrisRationalAction D ρ
local notation "act" => ρ.harrisAdelic p

local notation "Up(" O ")" => q ⁻¹' ((O : Opens Sh) : Set Sh)
local notation "IL(" O ")" => cmHarrisIntegralBettiLocalSections D C ρ p U ((O : Opens Sh) : Set Sh)
local notation "AS(" O ")" => cmHarrisAdicBettiLocalSections D C ρ p U ((O : Opens Sh) : Set Sh)
local notation "BS(" O ")" => cmHarrisLocalSections D C ρ U ((O : Opens Sh) : Set Sh)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- A locally constant predicate on the adelic preimage which is invariant under the
quotient relation is constant on the preimage of a preconnected open. -/
theorem cmHarrisComplexPreimage_predicate_eq (O : Opens (cmHarrisComplexPoints D C U))
    [PreconnectedSpace O] (P : Up(O) → Prop) (hP : IsLocallyConstant P)
    (hInv : ∀ (x y : Up(O)) (γ : D.rationalInvolution.similitudes) (k : Gf),
      k ∈ (Kf).subgroup → (y : Points).1 = γ • (x : Points).1 →
        (y : Points).2 = diag γ * (x : Points).2 * k → (P x ↔ P y))
    (x y : Up(O)) : P x = P y := by
  let qO : Up(O) → O := (O : Set Sh).restrictPreimage q
  have hqO : IsQuotientMap qO :=
    (isQuotientMap_cmHarrisComplexProjection D C U).restrictPreimage_isOpen O.isOpen
  have hfac : Function.FactorsThrough (⟨P, hP⟩ : LocallyConstant (Up(O)) Prop) qO := by
    intro x' y' hxy
    obtain ⟨γ, k, hk, h₁, h₂⟩ :=
      (LevelSpace.mk_eq_mk (ι := diag) (Kf).subgroup x'.val y'.val).mp (congrArg Subtype.val hxy)
    exact propext (hInv x' y' γ k hk h₁ h₂)
  let P' := LocallyConstantQuotient.descend qO hqO ⟨P, hP⟩ hfac
  have h := P'.isLocallyConstant.apply_eq_of_preconnectedSpace (qO x) (qO y)
  calc
    P x = P' (qO x) := (LocallyConstantQuotient.descend_apply qO hqO _ hfac x).symm
    _ = P' (qO y) := h
    _ = P y := LocallyConstantQuotient.descend_apply qO hqO _ hfac y

/-- Evaluation of rational sections in the original Betti frame. -/
def cmHarrisRationalBettiEvaluation (O : Opens (cmHarrisComplexPoints D C U)) (x : Up(O)) :
    BS(O) →ₗ[K] W where
  toFun s := s.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
@[simp] theorem cmHarrisRationalBettiEvaluation_apply (O : Opens (cmHarrisComplexPoints D C U))
    (x : Up(O)) (s : BS(O)) : cmHarrisRationalBettiEvaluation D C ρ U O x s = s.val x := rfl

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
/-- A rational section is determined by one value over a preconnected open. -/
theorem cmHarrisRationalBettiEvaluation_injective (O : Opens (cmHarrisComplexPoints D C U))
    [PreconnectedSpace O] (x : Up(O)) :
    Function.Injective (cmHarrisRationalBettiEvaluation D C ρ U O x) := by
  apply (injective_iff_map_eq_zero _).2
  intro s hx
  have hx' : s.val x = 0 := hx
  have he (y : Up(O)) : (s.val x = 0) = (s.val y = 0) :=
    cmHarrisComplexPreimage_predicate_eq D C U O (fun z => s.val z = 0)
      (s.property.1.comp (· = 0))
      (fun x' y' γ k hk h₁ h₂ => by
        show s.val x' = 0 ↔ s.val y' = 0
        rw [s.property.2 x' y' γ k hk h₁ h₂]
        exact ⟨fun h => by rw [h, map_zero], fun h => (cmHarrisRationalAction D ρ γ).injective
          (h.trans (map_zero _).symm)⟩) x y
  apply Subtype.ext
  funext y
  exact Eq.mp (he y) hx'

/-- The rational coefficient module embeds into the tensor coefficient module in the same frame. -/
def cmHarrisRationalBettiInclusion : W →ₗ[K] V :=
  TensorProduct.mk K B W 1

omit [Module.Finite K W] in
private theorem cmHarrisRationalBettiInclusion_injective :
    Function.Injective (cmHarrisRationalBettiInclusion (K := K) (W := W) p) := by
  apply (injective_iff_map_eq_zero _).2
  intro w h
  let l := placeAbove K p
  have hl := congrArg (fun v : V => harrisCoefficientEquiv K p W v l) h
  change harrisCoefficientEquiv K p W ((1 : B) ⊗ₜ[K] w) l = _ at hl
  simpa only [harrisCoefficientEquiv_tmul, map_one, map_zero, Pi.zero_apply,
    Module.FaithfullyFlat.one_tmul_eq_zero_iff] using hl

local notation "ιW" => cmHarrisRationalBettiInclusion (K := K) (W := W) p

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
@[simp] theorem cmHarrisRationalBettiInclusion_equivariant
    (γ : D.rationalInvolution.similitudes) (w : W) :
    act (diag γ) (ιW w) = ιW (ract γ w) :=
  cmHarrisBettiLattice_diagonal_tmul D ρ p γ 1 w

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
private theorem cmHarrisAdicBettiSection_rational_of_value
    (O : Opens (cmHarrisComplexPoints D C U)) [PreconnectedSpace O]
    (s : AS(O)) (x : Up(O)) (hx : s.val x ∈ Set.range ιW) (y : Up(O)) :
    s.val y ∈ Set.range ιW := by
  have he := cmHarrisComplexPreimage_predicate_eq D C U O
    (fun z => s.val z ∈ Set.range ιW) (s.property.1.comp (· ∈ Set.range ιW)) (by
      intro x' y' γ k hk h₁ h₂
      rw [s.property.2 x' y' γ k hk h₁ h₂]
      constructor
      · rintro ⟨w, hw⟩
        exact ⟨ract γ w, by rw [← cmHarrisRationalBettiInclusion_equivariant D ρ p, hw]⟩
      · rintro ⟨w, hw⟩
        refine ⟨(ract γ).symm w, (act (diag γ)).injective ?_⟩
        rwa [cmHarrisRationalBettiInclusion_equivariant D ρ p, LinearEquiv.apply_symm_apply]) x y
  exact Eq.mp he hx

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
private theorem cmHarrisAdicBettiSection_rational_lift (O : Opens (cmHarrisComplexPoints D C U))
    (s : AS(O)) (hs : ∀ y, s.val y ∈ Set.range ιW) : ∃ t : BS(O), ∀ y, ιW (t.val y) = s.val y := by
  let f : Up(O) → W := fun y => Classical.choose (hs y)
  have hf (y : Up(O)) : ιW (f y) = s.val y := Classical.choose_spec (hs y)
  have hfun : (ιW : W → V) ∘ f = s.val := funext hf
  refine ⟨⟨f, IsLocallyConstant.desc f ιW ?_ (cmHarrisRationalBettiInclusion_injective p), ?_⟩, hf⟩
  · rw [hfun]
    exact s.property.1
  · intro x y γ k hk h₁ h₂
    apply cmHarrisRationalBettiInclusion_injective (K := K) (W := W) p
    calc
      ιW (f y) = s.val y := hf y
      _ = act (diag γ) (s.val x) := s.property.2 x y γ k hk h₁ h₂
      _ = act (diag γ) (ιW (f x)) := congrArg (act (diag γ)) (hf x).symm
      _ = ιW (ract γ (f x)) := cmHarrisRationalBettiInclusion_equivariant D ρ p γ (f x)

/-- Integral evaluation onto the transported lattice implies that rational Betti evaluation
is a linear equivalence. A single power of `ℓ` puts the prescribed rational value in the
lattice. The integral section with that value is rational over the whole connected open. -/
def cmHarrisRationalBettiEvaluationEquiv (O : Opens (cmHarrisComplexPoints D C U))
    [PreconnectedSpace O] (x : Up(O))
    (hI : Function.Surjective fun s : IL(O) => cmHarrisIntegralBettiLocalValue D C ρ p U O s x) :
    BS(O) ≃ₗ[K] W := by
  apply LinearEquiv.ofBijective (cmHarrisRationalBettiEvaluation D C ρ U O x)
  refine ⟨cmHarrisRationalBettiEvaluation_injective D C ρ U O x, ?_⟩
  intro w
  obtain ⟨j, hj⟩ := cmHarrisBettiLattice_exists_prime_pow_smul D ρ p U (x : Points).2 (ιW w)
  have hsc : (ℓ : R) ^ j • ιW w = ιW ((ℓ : K) ^ j • w) := by
    calc
      (ℓ : R) ^ j • ιW w = algebraMap R B ((ℓ : R) ^ j) • ιW w :=
        (IsScalarTower.algebraMap_smul B ((ℓ : R) ^ j) (ιW w)).symm
      _ = ((ℓ ^ j : ℕ) : B) • ιW w := by rw [map_pow, map_natCast, Nat.cast_pow]
      _ = (ℓ ^ j) • ιW w := Nat.cast_smul_eq_nsmul B (ℓ ^ j) (ιW w)
      _ = ιW ((ℓ ^ j) • w) := (map_nsmul ιW (ℓ ^ j) w).symm
      _ = ιW ((ℓ : K) ^ j • w) := by rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  obtain ⟨s, hs⟩ := hI ⟨(ℓ : R) ^ j • ιW w, hj⟩
  let s' : AS(O) := ⟨s.val, s.property.1⟩
  have hv : s'.val x = ιW ((ℓ : K) ^ j • w) := (congrArg Subtype.val hs).trans hsc
  obtain ⟨t, ht⟩ := cmHarrisAdicBettiSection_rational_lift D C ρ p U O s'
    (cmHarrisAdicBettiSection_rational_of_value D C ρ p U O s' x ⟨_, hv.symm⟩)
  have he : t.val x = (ℓ : K) ^ j • w :=
    cmHarrisRationalBettiInclusion_injective p ((ht x).trans hv)
  refine ⟨((ℓ : K) ^ j)⁻¹ • t, ?_⟩
  change ((ℓ : K) ^ j)⁻¹ • t.val x = w
  rw [he, ← mul_smul, inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2
    (harrisCoefficientPrime_ne_zero p))), one_smul]

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
@[simp] theorem cmHarrisRationalBettiEvaluationEquiv_apply
    (O : Opens (cmHarrisComplexPoints D C U)) [PreconnectedSpace O] (x : Up(O))
    (hI : Function.Surjective fun s : IL(O) => cmHarrisIntegralBettiLocalValue D C ρ p U O s x)
    (s : BS(O)) :
    cmHarrisRationalBettiEvaluationEquiv D C ρ p U O x hI s = s.val x := rfl

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
