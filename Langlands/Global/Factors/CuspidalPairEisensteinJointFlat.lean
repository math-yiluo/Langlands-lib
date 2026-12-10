import Langlands.Global.Factors.CuspidalPairEisensteinJointFactorization
import Langlands.Representation.NormalizedIntertwining.CocycleShahidiSource
import Langlands.Representation.NormalizedIntertwining.ShahidiBalancedJacquetStatement
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompositionHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactPictureIndependence

/-! # Flat sections in the factorization of the archimedean block-swap integral

The module `CuspidalPairEisensteinJointFactorization` factors the archimedean block-swap integral
`blockSwapArchimedeanIntegral r t S φ s g`, for `Re s` large, into Shahidi's operators at the
places of a finite set `S` of finite places and the archimedean intertwining integrals at all
infinite places, through local data chosen for each `s`. This module chooses the local data once,
at the base parameter `0`, and moves them to every `s`:

* at a finite place `v`, by the flat shift `padicFlatShift D Dd v 0 s` of Shahidi sections, which
  keeps the values on the maximal compact subgroup (`shahidiFlatShift` for a general `p`-adic
  field);
* at an infinite place, by the flat transport `flatTransport` of `K`-finite induced vectors,
  which keeps the compact picture.

The section near the base point `h = blockSwapFiniteBase r t S g` is then expanded, for every `s`,
through these moved data, with the scalar `heightPower F r t s h` in front of the sum
(`jointFlatSections`), and the factorization holds in this form with one bound `a` for all `g`
(`JointBlockSwapFlatFactorizationStatement`, proved by `jointBlockSwapFlatFactorization`).

The statement is derived. It combines the realization of global induction by functions on the
maximal compact subgroup in C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*,
Ann. Sci. ÉNS (4) 22 (1989), §II.1, pp. 643–644, with the factorization into local operators used
at the opening of §III.1, pp. 649–650. -/

noncomputable section

universe u w

open scoped TensorProduct Classical NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining

section GenericFlat

variable {p : ℕ} [Fact p.Prime] {K : PadicField.{u} p} {m n : ℕ}

local notation "T₀" => K.canonicalTopologicalData

private local instance : TopologicalSpace K.Carrier := (T₀).topology

variable {V₀ V₁ : Type w} [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  {ρ₀ : Representation ℂ (GeneralLinear (m + 1) K.Carrier) V₀}
  {ρ₁ : Representation ℂ (GeneralLinear (n + 1) K.Carrier) V₁}
  (h₀ : IsSmooth ρ₀) (h₁ : IsSmooth ρ₁)

local notation "a₀" => Nat.succ_pos m
local notation "a₁" => Nat.succ_pos n
local notation "B₀" => Shahidi.twoBlocks (m + 1) (n + 1) (Nat.succ_pos m) (Nat.succ_pos n)
local notation "π₀" => SmoothRep.of ρ₀ h₀
local notation "π₁" => SmoothRep.of ρ₁ h₁

/-- **The flat shift of Shahidi sections.** For smooth representations `ρ₀`, `ρ₁`, the linear
map from Shahidi's source space at `z₀` to the one at `z` that keeps the restriction to the
maximal compact subgroup. -/
def shahidiFlatShift (z₀ z : ℂ) :
    (T₀).ShahidiSourceSpace a₀ a₁ z₀ ρ₀ ρ₁ →ₗ[ℂ] (T₀).ShahidiSourceSpace a₀ a₁ z ρ₀ ρ₁ :=
  (balancedShahidiSourceEquiv T₀ a₀ a₁ π₀ π₁ z).toLinearEquiv.toLinearMap ∘ₗ
    (extendParameterEquiv (Classification.twoBlockFactors a₀ a₁ π₀ π₁)
      (balancedTwoBlockParameter z₀) (balancedTwoBlockParameter z)).toLinearMap ∘ₗ
    (balancedShahidiSourceEquiv T₀ a₀ a₁ π₀ π₁ z₀).toLinearEquiv.symm.toLinearMap

/-- The values of the flat shift: the value at `g` is multiplied by the Iwasawa twist of
`g` by the difference of the balanced parameters. -/
theorem shahidiSourceEval_shahidiFlatShift (z₀ z : ℂ)
    (f : (T₀).ShahidiSourceSpace a₀ a₁ z₀ ρ₀ ρ₁) (g : GeneralLinear (m + 1 + (n + 1)) K.Carrier) :
    (T₀).shahidiSourceEval a₀ a₁ z ρ₀ ρ₁ (shahidiFlatShift h₀ h₁ z₀ z f) g =
      (iwasawaTwist T₀ B₀ (fun i => balancedTwoBlockParameter z i -
          balancedTwoBlockParameter z₀ i) g : ℂ) •
        (T₀).shahidiSourceEval a₀ a₁ z₀ ρ₀ ρ₁ f g := by
  have he : balancedShahidiSourceEquiv T₀ a₀ a₁ π₀ π₁ z₀
      ((balancedShahidiSourceEquiv T₀ a₀ a₁ π₀ π₁ z₀).symm f) = f :=
    Representation.Equiv.apply_symm_apply _ f
  exact (balancedShahidiSourceEval_flat T₀ a₀ a₁ π₀ π₁ z z₀
    ((balancedShahidiSourceEquiv T₀ a₀ a₁ π₀ π₁ z₀).symm f) g).trans
      (congrArg (fun x => (iwasawaTwist T₀ B₀ (fun i => balancedTwoBlockParameter z i -
          balancedTwoBlockParameter z₀ i) g : ℂ) • (T₀).shahidiSourceEval a₀ a₁ z₀ ρ₀ ρ₁ x g) he)

/-- The flat shift keeps the values on the maximal compact subgroup. -/
theorem shahidiSourceEval_shahidiFlatShift_of_mem (z₀ z : ℂ)
    (f : (T₀).ShahidiSourceSpace a₀ a₁ z₀ ρ₀ ρ₁)
    {k : GeneralLinear (m + 1 + (n + 1)) K.Carrier} (hk : k ∈ maximalCompact T₀ (m + 1 + (n + 1))) :
    (T₀).shahidiSourceEval a₀ a₁ z ρ₀ ρ₁ (shahidiFlatShift h₀ h₁ z₀ z f) k =
      (T₀).shahidiSourceEval a₀ a₁ z₀ ρ₀ ρ₁ f k := by
  rw [shahidiSourceEval_shahidiFlatShift, iwasawaTwist_of_mem _ hk, Units.val_one, one_smul]

/-- The flat shifts of a section at `0` form a flat family of Shahidi sections. -/
theorem isFlatShahidiSourceFamily_shahidiFlatShift (f : (T₀).ShahidiSourceSpace a₀ a₁ 0 ρ₀ ρ₁) :
    IsFlatShahidiSourceFamily m n ρ₀ ρ₁ (fun z => shahidiFlatShift h₀ h₁ 0 z f) := by
  intro z k
  rw [shahidiSourceEval_shahidiFlatShift_of_mem h₀ h₁ 0 z f k.2,
    shahidiSourceEval_shahidiFlatShift_of_mem h₀ h₁ 0 0 f k.2]

end GenericFlat

end Langlands.NormalizedIntertwining

namespace Langlands.NormalizedIntertwining.Archimedean

section ArchimedeanFlat

open Langlands.Archimedean Langlands.GeneralLinear Stages FlatSection

open private tensorCoordinates from
  Langlands.Representation.NormalizedIntertwining.Archimedean.LeviRealization

/-- The block flat weight at `p k` is the power `leviPower B t` of the Levi part of `p`. -/
theorem blockFlatWeight_parabolic_mul {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {B : BlockShape n}
    (t : Fin B.length → ℂ) (p : B.parabolic 𝕜) (k : unitaryCompact 𝕜 n) :
    (blockFlatWeight 𝕜 B).toFun t ((p : Langlands.GeneralLinear n 𝕜) * k.val) =
      leviPower B t (B.leviProjection 𝕜 p) := by
  obtain ⟨u, hu, hp⟩ := LeviTensor.eq_unipotent_mul_leviEmbedding p
  rw [hp]
  exact (blockFlatWeight 𝕜 B).toFun_iwasawa t ⟨u, hu⟩ (B.leviProjection 𝕜 p) k

/-- The flat transport keeps the Levi tensor slices at every point of the maximal compact
subgroup. -/
theorem leviTensorSlice_flatTransport {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {B : BlockShape n}
    (π : Blocks 𝕜 B) (s t : Fin B.length → ℂ) (k : unitaryCompact 𝕜 n) (f : inducedKFinite π s) :
    leviTensorSlice t k (flatTransport (compactPictureParameterIndependenceFor 𝕜) π s t f) =
      leviTensorSlice s k f := by
  have h := congrFun (compactRestriction_flatTransport (compactPictureParameterIndependenceFor 𝕜)
    π s t f) k
  exact congrArg (tensorCoordinates π) h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : ι → Type} [∀ i, RCLike (𝕜 i)]
  {n : ℕ} {B : BlockShape n} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {π : ∀ i, Blocks (𝕜 i) B}

omit [DecidableEq ι] in
/-- **The joint transport of flat transports.** Replacing the sections at every place by their
flat transports from the parameters `s i` to `t i` multiplies the joint transport at `g` by the
product of the block flat weights of exponents `t i - s i` at the components `g i`. -/
theorem jointTransport_flatTransport (s t : ι → Fin B.length → ℂ)
    (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)) (c : W)
    (f : ∀ i, inducedKFinite (π i) (s i)) (g : ∀ i, Langlands.GeneralLinear n (𝕜 i)) :
    jointTransport t Θ (c ⊗ₜ PiTensorProduct.tprod ℂ fun i =>
        flatTransport (compactPictureParameterIndependenceFor (𝕜 i)) (π i) (s i) (t i) (f i)) g =
      (∏ i, (blockFlatWeight (𝕜 i) B).toFun (t i - s i) (g i)) *
        jointTransport s Θ (c ⊗ₜ PiTensorProduct.tprod ℂ f) g := by
  let P := fun i => iwasawaParabolic B (g i)
  let K := fun i => iwasawaCompact B (g i)
  change jointValue t Θ P K _ = _ * jointValue s Θ P K _
  rw [jointValue_tmul_tprod, jointValue_tmul_tprod]
  simp only [leviTensorSlice_flatTransport]
  have hw : ∀ i, (blockFlatWeight (𝕜 i) B).toFun (t i - s i) (g i) =
      leviPower B (t i - s i) (B.leviProjection (𝕜 i) (P i)) := fun i => by
    conv_lhs => rw [iwasawa_eq B (g i)]
    exact blockFlatWeight_parabolic_mul _ _ _
  have hχ : ∀ i, inducingCharacter B (t i) (B.leviProjection (𝕜 i) (P i)) =
      leviPower B (t i - s i) (B.leviProjection (𝕜 i) (P i)) *
        inducingCharacter B (s i) (B.leviProjection (𝕜 i) (P i)) := fun i => by
    rw [← inducingCharacter_add, add_sub_cancel]
  simp only [hw, hχ, Finset.prod_mul_distrib, mul_assoc]


omit [DecidableEq ι] in
/-- A scalar on the first tensor factor comes out of the joint transport of flat transports as a
factor in front of the block flat weights. -/
theorem jointTransport_smul_tmul_flatTransport (s t : ι → Fin B.length → ℂ)
    (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)) (a : ℂ) (c : W)
    (f : ∀ i, inducedKFinite (π i) (s i)) (g : ∀ i, Langlands.GeneralLinear n (𝕜 i)) :
    jointTransport t Θ ((a • c) ⊗ₜ PiTensorProduct.tprod ℂ fun i =>
        flatTransport (compactPictureParameterIndependenceFor (𝕜 i)) (π i) (s i) (t i) (f i)) g =
      a * ((∏ i, (blockFlatWeight (𝕜 i) B).toFun (t i - s i) (g i)) *
        jointTransport s Θ (c ⊗ₜ PiTensorProduct.tprod ℂ f) g) := by
  rw [← TensorProduct.smul_tmul', map_smul, Pi.smul_apply, smul_eq_mul,
    jointTransport_flatTransport]
end ArchimedeanFlat

end Langlands.NormalizedIntertwining.Archimedean

namespace Langlands.Global.CuspidalPairEisenstein

open MeasureTheory NumberField Langlands.Automorphic InfinitePlaceFamily Langlands.Archimedean
open Langlands.NormalizedIntertwining.Archimedean GeneralLinearResidual Shahidi Semilocal Oneplace
open ArchimedeanPlaceModel ArchimedeanBridge ArchimedeanSection FiniteAdelicGL HarmonicAnalysis

open private padicSmooth modulusScaling
  from Langlands.Global.Factors.CuspidalPairEisensteinPadicSemilocalIntertwining

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "N" => (r + t + 2)
local notation "Nv" => (r + 1 + (t + 1))
local notation "hm" => Nat.succ_pos r
local notation "hn" => Nat.succ_pos t
set_option quotPrecheck false in
local notation "padicData" v:max => (CompletionPadic.padicField v).canonicalTopologicalData
local notation "B₀" => Shahidi.twoBlocks (r + 1) (t + 1) (Nat.succ_pos r) (Nat.succ_pos t)
local notation "Rect" v:max => Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)
local notation "MatInf" => Matrix (Fin (t + 1)) (Fin (r + 1)) (InfiniteAdeles F)

private local instance : MeasurableSpace MatInf := borel _
private local instance : BorelSpace MatInf := ⟨rfl⟩
private local instance : SecondCountableTopology (InfiniteAdeles F) :=
  infiniteAdeles_secondCountableTopology F
private local instance : SecondCountableTopology MatInf :=
  inferInstanceAs (SecondCountableTopology (Fin (t + 1) → Fin (r + 1) → InfiniteAdeles F))
private local instance : LocallyCompactSpace MatInf :=
  inferInstanceAs (LocallyCompactSpace (Fin (t + 1) → Fin (r + 1) → InfiniteAdeles F))
private local instance : (archimedeanOpenCellHaar F r t).IsAddHaarMeasure := by
  unfold archimedeanOpenCellHaar
  infer_instance
private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _
private local instance (v : FinitePlace F) : BorelSpace (FiniteCompletion F v) := ⟨rfl⟩
private local instance (v : FinitePlace F) : SecondCountableTopology (FiniteCompletion F v) :=
  finiteCompletion_secondCountableTopology F v
private local instance (v : FinitePlace F) : LocallyCompactSpace (FiniteCompletion F v) :=
  (isCompact_adicCompletionIntegers F v).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((Valued.isOpen_valuationSubring _).mem_nhds (v.adicCompletionIntegers F).zero_mem)
private local instance (v : FinitePlace F) : SigmaFinite (localBlockSwapMeasure r t v) := by
  unfold localBlockSwapMeasure
  infer_instance

/-! ### The height at the places of `S` and at the infinite places -/

section Heights

open AdelicBlockDeterminantCharacter

open private heightPower_parabolic_mul heightPower_place
  from Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanSection
open private blockAt_mem_standardCompact blockAt_parabolic
  from Langlands.Global.Factors.CuspidalPairEisensteinPadicLocalSlice
open private levFactor_eq_determinantTwist_mul
  from Langlands.Global.Factors.CuspidalPairEisensteinPadicSection

/-- `H^0 = 1`. -/
theorem heightPower_zero (g : AdelicGL F N) : heightPower F r t 0 g = 1 := by
  simp [heightPower]

/-- The twisted section at `s = 0` is the section itself. -/
theorem twisted_zero (φ : AdelicGL F N → ℂ) (g : AdelicGL F N) :
    twisted (r := r) (t := t) φ 0 g = φ g := by
  rw [twisted, heightPower_zero, mul_one]

/-- The determinant character at `s = 0` is trivial. -/
theorem determinantTwist_zero (v : FinitePlace F) (y : FiniteLocalGL F Nv v) :
    (determinantTwist (r := r) (t := t) v 0 y : ℂ) = 1 := by
  rw [determinantTwist_apply, determinantExponent, zero_mul, zero_div, Complex.cpow_zero]

/-- The two archimedean parameters vanish at `s = 0`. -/
theorem placeParameter_zero : placeParameter r t 0 = 0 := by
  funext i
  fin_cases i <;> simp [placeParameter]

private theorem determinantComplexPower_zero (v : FinitePlace F) (n : ℕ)
    (g : Langlands.GeneralLinear n (CompletionPadic.padicField v).Carrier) :
    ((padicData v).determinantComplexPower n 0 g : ℂ) = 1 := by
  rw [(padicData v).determinantComplexPower_apply, Complex.cpow_zero]

/-- At a parabolic matrix at a finite place, the power of the Levi character in the height is
the determinant character times the Iwasawa twist by the balanced parameter. -/
theorem exp_log_leviCharacter_localLevi (v : FinitePlace F) (s : ℂ)
    (p : (B₀).parabolic (FiniteCompletion F v)) :
    Complex.exp (s / ((N : ℕ) : ℂ) * (Real.log ((leviCharacter F (blockShape r t)
        (localLevi F r t v ((B₀).leviProjection (FiniteCompletion F v) p 0)
          ((B₀).leviProjection (FiniteCompletion F v) p 1)) : NNReal) : ℝ) : ℂ)) =
      (determinantTwist (r := r) (t := t) v s p.val : ℂ) *
        (Langlands.NormalizedIntertwining.parabolicTwist (padicData v) B₀
          (fun i => Langlands.NormalizedIntertwining.balancedTwoBlockParameter s i -
            Langlands.NormalizedIntertwining.balancedTwoBlockParameter 0 i) p : ℂ) := by
  have h1 := levFactor_eq_determinantTwist_mul (r := r) (t := t) v s p
  have h0 := levFactor_eq_determinantTwist_mul (r := r) (t := t) v 0 p
  simp only [levFactor, sourceCovarianceScalar] at h1 h0
  rw [zero_div, zero_mul, Complex.exp_zero, mul_one, determinantTwist_zero, one_mul,
    zero_div, neg_zero, determinantComplexPower_zero, determinantComplexPower_zero, mul_one,
    mul_one] at h0
  rw [h0] at h1
  have key : ∀ {a b c d : ℂ}, a ≠ 0 → a * b = c * (a * d) → b = c * d := fun ha h =>
    mul_left_cancel₀ ha (h.trans (mul_left_comm _ _ _))
  refine (key (Units.ne_zero _) h1).trans ?_
  congr 1
  show _ = ((∏ i : Fin 2, (padicData v).determinantComplexPower ((B₀).size i)
      (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s i -
        Langlands.NormalizedIntertwining.balancedTwoBlockParameter 0 i)
      ((B₀).leviProjection (CompletionPadic.padicField v).Carrier p i) : ℂˣ) : ℂ)
  rw [Fin.prod_univ_two, Units.val_mul]
  simp only [Langlands.NormalizedIntertwining.balancedTwoBlockParameter, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_div, neg_zero, sub_zero]

/-- **The height at a finite place.** If `z` is trivial at the finite place `v`, then
`H^s(y_v z) = |det y|_v^{s(n-m)/(2N)} · ι(y) · H^s(z)`, where `ι` is the Iwasawa twist by the
balanced parameter `(s/2, -s/2)` of Shahidi's induction. -/
theorem heightPower_blockAt_mul (v : FinitePlace F) (s : ℂ) (y : FiniteLocalGL F Nv v)
    {z : AdelicGL F N} (hz : comp F N v z = 1) :
    heightPower F r t s (blockAt F r t v y * z) =
      ((determinantTwist (r := r) (t := t) v s y : ℂ) *
        (Langlands.NormalizedIntertwining.iwasawaTwist (padicData v) B₀
          (fun i => Langlands.NormalizedIntertwining.balancedTwoBlockParameter s i -
            Langlands.NormalizedIntertwining.balancedTwoBlockParameter 0 i) y : ℂ)) *
        heightPower F r t s z := by
  obtain ⟨q, hq, k, hk, rfl⟩ :=
    Langlands.NormalizedIntertwining.exists_parabolic_mul_maximalCompact (padicData v) B₀ y
  have hkI : k ∈ FiniteAdelicGL.localIntegral F Nv v := by
    obtain ⟨h1, h2⟩ := (GeneralLinearGroup.mem_integralSubgroup _ _ k).mp hk
    exact (FiniteAdelicGL.mem_localIntegral F Nv v k).mpr
      ⟨fun i j => (FiniteAdelicGL.mem_localIntegers_iff_canonical F v _).mpr (h1 i j),
        fun i j => (FiniteAdelicGL.mem_localIntegers_iff_canonical F v _).mpr (h2 i j)⟩
  obtain ⟨u, hu, hp⟩ := blockAt_parabolic (r := r) (t := t) v ⟨q, hq⟩
  rw [Langlands.NormalizedIntertwining.iwasawaTwist_mul _ ⟨q, hq⟩ hk, map_mul,
    determinantTwist_eq_one_of_integral v s hkI, Units.val_mul, Units.val_one, mul_one,
    ← exp_log_leviCharacter_localLevi v s ⟨q, hq⟩, blockAt_mul,
    mul_assoc (blockAt F r t v q), show blockAt F r t v k * z = z * blockAt F r t v k from
      ((commute_adelicAt v hz _).eq).symm]
  change heightPower F r t s (blockAt F r t v (⟨q, hq⟩ : (B₀).parabolic _).val * _) = _
  rw [hp, mul_assoc u, heightPower_unipotent_mul s hu]
  have hpm := heightPower_parabolic_mul s ((blockShape r t).leviInParabolic (Adeles F)
    (localLevi F r t v ((B₀).leviProjection (FiniteCompletion F v) ⟨q, hq⟩ 0)
      ((B₀).leviProjection (FiniteCompletion F v) ⟨q, hq⟩ 1))) (z * blockAt F r t v k)
  rw [parabolicCharacter_section] at hpm
  exact hpm.trans (congrArg (_ * ·)
    (heightPower_mul_compact s z _ (blockAt_mem_standardCompact v hkI)))

/-- **The height at the places of `S`.** If `z` is trivial at the places of `S`, then
`H^s(ι_S(y) z)` is the product over `S` of the local factors of `heightPower_blockAt_mul`
times `H^s(z)`. -/
theorem heightPower_blockSemilocal_mul (S : Finset (FinitePlace F)) (s : ℂ)
    (y : ∀ v : S, FiniteLocalGL F Nv v.1) {z : AdelicGL F N}
    (hz : ∀ v ∈ S, comp F N v z = 1) :
    heightPower F r t s (blockSemilocal r t S y * z) =
      (∏ v : S, (determinantTwist (r := r) (t := t) v.1 s (y v) : ℂ) *
        (Langlands.NormalizedIntertwining.iwasawaTwist (padicData v.1) B₀
          (fun i => Langlands.NormalizedIntertwining.balancedTwoBlockParameter s i -
            Langlands.NormalizedIntertwining.balancedTwoBlockParameter 0 i) (y v) : ℂ)) *
        heightPower F r t s z := by
  classical
  suffices H : ∀ A : Finset S,
      heightPower F r t s (blockSemilocal r t S (fun w => if w ∈ A then y w else 1) * z) =
        (∏ v ∈ A, (determinantTwist (r := r) (t := t) v.1 s (y v) : ℂ) *
          (Langlands.NormalizedIntertwining.iwasawaTwist (padicData v.1) B₀
            (fun i => Langlands.NormalizedIntertwining.balancedTwoBlockParameter s i -
              Langlands.NormalizedIntertwining.balancedTwoBlockParameter 0 i) (y v) : ℂ)) *
          heightPower F r t s z by
    simpa using H Finset.univ
  intro A
  induction A using Finset.induction_on with
  | empty =>
    have h1 : blockSemilocal r t S (fun w => if w ∈ (∅ : Finset S) then y w else 1) = 1 := by
      simp only [Finset.notMem_empty, ↓reduceIte, blockSemilocal, map_one]
      exact semilocalAt_one N S
    rw [h1, one_mul, Finset.prod_empty, one_mul]
  | insert v A hv ih =>
    have hy : (fun w => if w ∈ insert v A then y w else 1) =
        Function.update (fun w => if w ∈ A then y w else 1) v
          (y v * (fun w => if w ∈ A then y w else 1) v) := by
      funext w
      by_cases hw : w = v
      · subst hw
        simp [hv]
      · simp [hw]
    have hc : comp F N v.1 (blockSemilocal r t S (fun w => if w ∈ A then y w else 1) * z) = 1 := by
      rw [map_mul, comp_blockSemilocal]
      simp only [hv, ↓reduceIte, map_one, one_mul]
      exact hz v.1 v.2
    rw [hy, blockSemilocal_update_mul_left, mul_assoc, heightPower_blockAt_mul v.1 s (y v) hc, ih,
      Finset.prod_insert hv]
    ring

/-- **The height at the infinite places.** If `h` is trivial at the infinite places, then
`H^s(ι_∞(g) h)` is the product of the block flat weights of exponent `placeParameter r t s` at
the components `g_i` times `H^s(h)`. -/
theorem heightPower_jointInclusion_mul (s : ℂ)
    (g : ∀ i : Index F, Langlands.GeneralLinear N (placeField i)) {h : AdelicGL F N}
    (hh : AdelicGL.infinite F N h = 1) :
    heightPower F r t s (jointInclusion N g * h) =
      (∏ i, (blockFlatWeight (placeField i) (blockShape r t)).toFun (placeParameter r t s) (g i)) *
        heightPower F r t s h := by
  classical
  have hc : ∀ i, (placeModel i).component h = 1 := fun i => by
    change (Matrix.GeneralLinearGroup.map _) ((Matrix.GeneralLinearGroup.map _)
      (AdelicGL.infinite F N h)) = 1
    rw [hh, map_one, map_one]
  suffices H : ∀ A : Finset (Index F),
      heightPower F r t s (jointInclusion N (fun i => if i ∈ A then g i else 1) * h) =
        (∏ i ∈ A, (blockFlatWeight (placeField i) (blockShape r t)).toFun
          (placeParameter r t s) (g i)) * heightPower F r t s h by
    simpa using H Finset.univ
  intro A
  induction A using Finset.induction_on with
  | empty =>
    have h1 : jointInclusion N (fun i => if i ∈ (∅ : Finset (Index F)) then g i else 1) = 1 := by
      simp only [Finset.notMem_empty, ↓reduceIte]
      exact map_one _
    rw [h1, one_mul, Finset.prod_empty, one_mul]
  | insert i A hi ih =>
    have hx : (fun j => if j ∈ insert i A then g j else 1) =
        Function.update (fun j => if j ∈ insert i A then g j else 1) i (g i) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Function.update_of_ne hj]
    have hx1 : Function.update (fun j => if j ∈ insert i A then g j else 1) i 1 =
        fun j => if j ∈ A then g j else 1 := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp [hi]
      · simp [hj]
    have hc' : (placeModel i).component (jointInclusion N (fun j => if j ∈ A then g j else 1) * h) =
        1 := by
      rw [map_mul, component_jointInclusion]
      simp only [hi, ↓reduceIte, one_mul, hc i]
    rw [hx, jointInclusion_update, hx1, mul_assoc, heightPower_place (placeModel i) s hc' (g i), ih,
      Finset.prod_insert hi]
    ring

end Heights

/-! ### Flat shifts at the finite places -/

variable [CompactSpace (AdeleQuotient F)]
  {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  {π : ∀ i : Index F, Blocks (placeField i) (blockShape r t)}
  (e₀ : ∀ i, (π i (0 : Fin 2)).KFinite ≃ₗ[ℂ] T.placeDensityModels.subspace i)
  (e₁ : ∀ i, (π i (1 : Fin 2)).KFinite ≃ₗ[ℂ] (dualRealization T').placeDensityModels.subspace i)
  (D : CuspidalSpectralPresentation.{u, w} T)
  (Dd : CuspidalSpectralPresentation.{u, w} (dualRealization T'))

local notation "π₁" v:max => SmoothRep.representation (D.localFactor v)
local notation "π₂" v:max => SmoothRep.representation (Dd.localFactor v)

/-- **The flat shift at a finite place.** The linear map from Shahidi's source space at `s₀`
to the one at `s` that keeps the restriction to the maximal compact subgroup. -/
def padicFlatShift (v : FinitePlace F) (s₀ s : ℂ) :
    (padicData v).ShahidiSourceSpace hm hn s₀ (π₁ v) (π₂ v) →ₗ[ℂ]
      (padicData v).ShahidiSourceSpace hm hn s (π₁ v) (π₂ v) :=
  Langlands.NormalizedIntertwining.shahidiFlatShift (padicSmooth v (D.localFactor v))
    (padicSmooth v (Dd.localFactor v)) s₀ s

/-- The values of the flat shift at a finite place: the value at `y` is multiplied by the
Iwasawa twist of `y` by the difference of the balanced parameters. -/
theorem shahidiSourceEval_padicFlatShift (v : FinitePlace F) (s₀ s : ℂ)
    (f : (padicData v).ShahidiSourceSpace hm hn s₀ (π₁ v) (π₂ v)) (y : FiniteLocalGL F Nv v) :
    (padicData v).shahidiSourceEval hm hn s (π₁ v) (π₂ v) (padicFlatShift D Dd v s₀ s f) y =
      (Langlands.NormalizedIntertwining.iwasawaTwist (padicData v) B₀
          (fun i => Langlands.NormalizedIntertwining.balancedTwoBlockParameter s i -
            Langlands.NormalizedIntertwining.balancedTwoBlockParameter s₀ i) y : ℂ) •
        (padicData v).shahidiSourceEval hm hn s₀ (π₁ v) (π₂ v) f y :=
  Langlands.NormalizedIntertwining.shahidiSourceEval_shahidiFlatShift _ _ s₀ s f y

/-- The flat shift at a finite place keeps the values on the maximal compact subgroup. -/
theorem shahidiSourceEval_padicFlatShift_of_mem (v : FinitePlace F) (s₀ s : ℂ)
    (f : (padicData v).ShahidiSourceSpace hm hn s₀ (π₁ v) (π₂ v)) {k : FiniteLocalGL F Nv v}
    (hk : k ∈ Langlands.NormalizedIntertwining.maximalCompact (padicData v) Nv) :
    (padicData v).shahidiSourceEval hm hn s (π₁ v) (π₂ v) (padicFlatShift D Dd v s₀ s f) k =
      (padicData v).shahidiSourceEval hm hn s₀ (π₁ v) (π₂ v) f k :=
  Langlands.NormalizedIntertwining.shahidiSourceEval_shahidiFlatShift_of_mem _ _ s₀ s f hk

/-- The flat shifts at a finite place of a section at `0` form a flat family of Shahidi
sections. -/
theorem isFlatShahidiSourceFamily_padicFlatShift (v : FinitePlace F)
    (f : (padicData v).ShahidiSourceSpace hm hn 0 (π₁ v) (π₂ v)) :
    Langlands.NormalizedIntertwining.IsFlatShahidiSourceFamily
      (F := CompletionPadic.padicField v) r t (π₁ v) (π₂ v)
      (fun z => padicFlatShift D Dd v 0 z f) := by
  intro z k
  exact (shahidiSourceEval_padicFlatShift_of_mem D Dd v 0 z f k.2).trans
    (shahidiSourceEval_padicFlatShift_of_mem D Dd v 0 0 f k.2).symm

omit [CompactSpace (AdeleQuotient F)] in
/-- A linear map out of a tensor product takes a pure tensor of scalar multiples to the product
of the scalars times its value on the pure tensor. -/
theorem linearMap_tprod_eq_prod_smul {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module ℂ (M i)] {P : Type*} [AddCommMonoid P] [Module ℂ P]
    (Λ : (⨂[ℂ] i, M i) →ₗ[ℂ] P) (c : ι → ℂ) (x y : ∀ i, M i) (h : ∀ i, y i = c i • x i) :
    Λ (PiTensorProduct.tprod ℂ y) = (∏ i, c i) • Λ (PiTensorProduct.tprod ℂ x) := by
  rw [show y = fun i => c i • x i from funext h, MultilinearMap.map_smul_univ, map_smul]


/-- A linear map out of the tensor product over the places of `S` takes the pure tensor of the
values of flat shifts to the product of the Iwasawa twists times its value on the pure tensor of
the values at `0`. -/
theorem linearMap_tprod_shahidiSourceEval_padicFlatShift {P : Type*} [AddCommGroup P]
    [Module ℂ P] (S : Finset (FinitePlace F)) (s : ℂ)
    (Λ : (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] P)
    (f : ∀ v : S, (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
    (y : ∀ v : S, FiniteLocalGL F Nv v.1) :
    Λ (PiTensorProduct.tprod ℂ fun v : S =>
        (padicData v.1).shahidiSourceEval hm hn s (π₁ v.1) (π₂ v.1)
          (padicFlatShift D Dd v.1 0 s (f v)) (y v)) =
      (∏ v : S, (Langlands.NormalizedIntertwining.iwasawaTwist (padicData v.1) B₀
          (fun i => Langlands.NormalizedIntertwining.balancedTwoBlockParameter s i -
            Langlands.NormalizedIntertwining.balancedTwoBlockParameter 0 i) (y v) : ℂ)) •
        Λ (PiTensorProduct.tprod ℂ fun v : S =>
          (padicData v.1).shahidiSourceEval hm hn 0 (π₁ v.1) (π₂ v.1) (f v) (y v)) :=
  linearMap_tprod_eq_prod_smul Λ _ _ _ fun v =>
    shahidiSourceEval_padicFlatShift D Dd v.1 0 s (f v) (y v)

/-! ### Flat joint local sections -/

open private Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicForms
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicFormsSpace
  from Langlands.Global.Factors.CuspidalPairEisensteinPadicLocalSlice

attribute [local instance] Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicForms
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicFormsSpace

attribute [local instance] leviCoefficientsAddCommGroup jointFiniteGroup

set_option synthInstance.maxHeartbeats 100000

omit [CompactSpace (AdeleQuotient F)] in
/-- A scalar multiple of the linear maps `Λ_j` comes out of a sum of values of a linear map on
pure tensors. -/
theorem sum_apply_smul_tmul {ι W X Y Z : Type*} [Fintype ι] [AddCommMonoid W] [Module ℂ W]
    [AddCommMonoid X] [Module ℂ X] [AddCommMonoid Z] [Module ℂ Z]
    (L : W ⊗[ℂ] Z →ₗ[ℂ] (Y → ℂ)) (c : ℂ) (Λ : ι → X →ₗ[ℂ] W) (x : ι → X) (z : ι → Z)
    (g : Y) :
    ∑ j, L ((c • Λ j) (x j) ⊗ₜ z j) g = c * ∑ j, L (Λ j (x j) ⊗ₜ z j) g := by
  simp only [LinearMap.smul_apply, ← TensorProduct.smul_tmul', map_smul, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]

/-- An identity of complex numbers used to collect the scalars of the flat joint expansion: if
`a j = (∏ w) · (W · b j)` for every `j`, then `(∑ b) · ((∏ d w) · (W · H)) = (∏ d) · (H · ∑ a)`. -/
theorem sum_mul_prod_mul_eq_prod_mul_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a b : κ → ℂ) (d w : ι → ℂ) (W₁ W₂ H : ℂ) (ha : ∀ j, a j = (∏ v, w v) * (W₁ * b j))
    (hW : W₁ = W₂) :
    (∑ j, b j) * ((∏ v, d v * w v) * (W₂ * H)) = (∏ v, d v) * (H * ∑ j, a j) := by
  subst hW
  simp only [ha, Finset.prod_mul_distrib, ← Finset.mul_sum]
  ring

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1000000 in
/-- **Flat joint local sections.** For every `g` there are `d`, Shahidi source sections
`f_fin j v` at the places `v ∈ S` at the base parameter `0`, linear maps `Λ_j` into the finite
parts of the two cusp forms and `K`-finite induced vectors `f_inf j i` at the base parameter
`placeParameter r t 0`, all independent of `s`, such that for every `s` the section near the base
point `h = blockSwapFiniteBase r t S g` is expanded through the flat shifts of the `f_fin j v` and
the flat transports of the `f_inf j i` to `s`, with the scalar `H^s(h)` in front of the sum. -/
theorem jointFlatSections (S : Finset (FinitePlace F)) {φ : AdelicGL F N → ℂ}
    (hφ : IsSection T T' φ)
    (hspan : HasFiniteSliceSpan D.finiteSlice.subspace Dd.finiteSlice.subspace φ)
    (he₀ : ∀ i, IsBlockModel T.placeDensityModels i (π i (0 : Fin 2)) (e₀ i))
    (he₁ : ∀ i, IsBlockModel (dualRealization T').placeDensityModels i (π i (1 : Fin 2)) (e₁ i))
    (g : AdelicGL F N) :
    ∃ (d : ℕ) (f_fin : Fin d → ∀ v : S,
        (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
      (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
      (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t 0)),
      ∀ (s : ℂ) (y : ∀ v : S, FiniteLocalGL F Nv v.1)
        (g' : ∀ i : Index F, Langlands.GeneralLinear N (placeField i)),
        twisted (r := r) (t := t) φ s
            (blockSemilocal r t S y * jointInclusion N g' * blockSwapFiniteBase r t S g) =
          (∏ v : S, (determinantTwist (r := r) (t := t) v.1 s (y v) : ℂ)) *
            (heightPower F r t s (blockSwapFiniteBase r t S g) *
              ∑ j, jointTransport (fun _ => placeParameter r t s) (cuspidalJointRealization e₀ e₁)
                (Λ j (PiTensorProduct.tprod ℂ fun v =>
                  (padicData v.1).shahidiSourceEval hm hn s (π₁ v.1) (π₂ v.1)
                    (padicFlatShift D Dd v.1 0 s (f_fin j v)) (y v)) ⊗ₜ
                  PiTensorProduct.tprod ℂ fun i =>
                    flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i)
                      (placeParameter r t 0) (placeParameter r t s) (f_inf j i)) g') := by
  have hS₀ : ∀ v ∈ S, comp F N v (blockSwapFiniteBase r t S g) = 1 :=
    fun v hv => comp_blockSwapFiniteBase g hv
  have hJ : JointLocalSectionsStatement e₀ e₁ D Dd S φ 0 (blockSwapFiniteBase r t S g) :=
    jointLocalSections e₀ e₁ D Dd S hφ hspan he₀ he₁ 0 hS₀ (infinite_blockSwapFiniteBase S g)
  obtain ⟨d, f, Λ, f_inf, hloc⟩ := hJ
  refine ⟨d, f, Λ, f_inf, fun s y g' => ?_⟩
  have hS : ∀ v ∈ S, comp F N v (jointInclusion N g' * blockSwapFiniteBase r t S g) = 1 := by
    intro v hv
    rw [map_mul, comp_blockSwapFiniteBase g hv, mul_one]
    change FiniteAdelicGL.localProjection F N v (AdelicGL.finite F N (jointInclusion N g')) = 1
    rw [finite_jointInclusion, map_one]
  have hH := heightPower_blockSemilocal_mul S s y hS
  rw [heightPower_jointInclusion_mul s g' (infinite_blockSwapFiniteBase S g)] at hH
  have hH' := (congrArg (heightPower F r t s) (mul_assoc (blockSemilocal r t S y)
    (jointInclusion N g') (blockSwapFiniteBase r t S g))).trans hH
  have h0 := hloc y g'
  have e1 : ∏ v : S, (determinantTwist (r := r) (t := t) v.1 0 (y v) : ℂ) = 1 :=
    Finset.prod_eq_one fun v _ => determinantTwist_zero v.1 (y v)
  have hφ := (twisted_zero (r := r) (t := t) φ _).symm.trans
    (h0.trans ((congrArg (fun c : ℂ => c * _) e1).trans (one_mul _)))
  have hΛ := fun j => linearMap_tprod_shahidiSourceEval_padicFlatShift D Dd S s (Λ j) (f j) y
  have hj : ∀ j, jointTransport (fun _ => placeParameter r t s) (cuspidalJointRealization e₀ e₁)
      (Λ j (PiTensorProduct.tprod ℂ fun v =>
        (padicData v.1).shahidiSourceEval hm hn s (π₁ v.1) (π₂ v.1)
          (padicFlatShift D Dd v.1 0 s (f j v)) (y v)) ⊗ₜ
        PiTensorProduct.tprod ℂ fun i =>
          flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i)
            (placeParameter r t 0) (placeParameter r t s) (f_inf j i)) g' =
      (∏ v : S, (Langlands.NormalizedIntertwining.iwasawaTwist (padicData v.1) B₀
          (fun i => Langlands.NormalizedIntertwining.balancedTwoBlockParameter s i -
            Langlands.NormalizedIntertwining.balancedTwoBlockParameter 0 i) (y v) : ℂ)) *
        ((∏ i, (blockFlatWeight (placeField i) (blockShape r t)).toFun
            (placeParameter r t s - placeParameter r t 0) (g' i)) *
          jointTransport (fun _ => placeParameter r t 0) (cuspidalJointRealization e₀ e₁)
            (Λ j (PiTensorProduct.tprod ℂ fun v =>
              (padicData v.1).shahidiSourceEval hm hn 0 (π₁ v.1) (π₂ v.1) (f j v) (y v)) ⊗ₜ
              PiTensorProduct.tprod ℂ (f_inf j)) g') :=
    fun j => (congrArg (fun z => jointTransport (fun _ => placeParameter r t s)
        (cuspidalJointRealization e₀ e₁) (z ⊗ₜ PiTensorProduct.tprod ℂ fun i =>
          flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i)
            (placeParameter r t 0) (placeParameter r t s) (f_inf j i)) g') (hΛ j)).trans
      (jointTransport_smul_tmul_flatTransport (fun _ => placeParameter r t 0)
        (fun _ => placeParameter r t s) _ _ _ (f_inf j) g')
  have hW : (∏ i, (blockFlatWeight (placeField i) (blockShape r t)).toFun
        (placeParameter r t s - placeParameter r t 0) (g' i)) =
      ∏ i, (blockFlatWeight (placeField i) (blockShape r t)).toFun (placeParameter r t s) (g' i) := by
    rw [placeParameter_zero, sub_zero]
  exact (congrArg₂ HMul.hMul hφ hH').trans (sum_mul_prod_mul_eq_prod_mul_sum _ _ _ _ _ _ _ hj hW)

variable (r t) in
/-- **Factorization of the archimedean block-swap integral, uniform in `s` (statement).** There
is `a` such that for every `g` there are `d`, Shahidi source sections `f_fin j v` at the places
`v ∈ S` at the base parameter `0`, linear maps `Λ_j` into the finite parts of the two cusp forms
and `K`-finite induced vectors `f_inf j i` at the base parameter `placeParameter r t 0`, all
independent of `s`, such that for every `s`:
(i) the section near the base point `h = blockSwapFiniteBase r t S g` is expanded through the
flat shifts `padicFlatShift D Dd v 0 s (f_fin j v)` and the flat transports of the `f_inf j i`
to `s`, with the scalar `heightPower F r t s h` in front of the sum; and
(ii) if `a < Re s`, the flat shifts lie in the domain of Shahidi's integral and, whenever the joint
block-swap kernel is integrable, for all intertwining maps `A_i` given by intertwining integrals
for `μ_i`, `blockSwapArchimedeanIntegral r t S φ s g` is `jointCellFactor r t μ` times the product
over `S` of the determinant characters and measure ratios at `padicBlockSwapPoint v 0 g`, times
`heightPower F r t s h`, times the sum over `j` of the joint transports, for the permuted joint
realization, of the tensors built from the values of Shahidi's operators applied to the flat
shifts and from the open-cell forms of the `A_i` applied to the flat transports. -/
def JointBlockSwapFlatFactorizationStatement (S : Finset (FinitePlace F))
    (φ : AdelicGL F N → ℂ) (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure]
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i)) : Prop :=
  ∃ a : ℝ, ∀ g : AdelicGL F N,
    ∃ (d : ℕ) (f_fin : Fin d → ∀ v : S,
        (padicData v.1).ShahidiSourceSpace hm hn 0 (π₁ v.1) (π₂ v.1))
      (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
      (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t 0)),
      ∀ s : ℂ,
        (∀ (y : ∀ v : S, FiniteLocalGL F Nv v.1)
          (g' : ∀ i : Index F, Langlands.GeneralLinear N (placeField i)),
          twisted (r := r) (t := t) φ s
              (blockSemilocal r t S y * jointInclusion N g' * blockSwapFiniteBase r t S g) =
            (∏ v : S, (determinantTwist (r := r) (t := t) v.1 s (y v) : ℂ)) *
              (heightPower F r t s (blockSwapFiniteBase r t S g) *
                ∑ j, jointTransport (fun _ => placeParameter r t s) (cuspidalJointRealization e₀ e₁)
                  (Λ j (PiTensorProduct.tprod ℂ fun v =>
                    (padicData v.1).shahidiSourceEval hm hn s (π₁ v.1) (π₂ v.1)
                      (padicFlatShift D Dd v.1 0 s (f_fin j v)) (y v)) ⊗ₜ
                    PiTensorProduct.tprod ℂ fun i =>
                      flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i)
                        (placeParameter r t 0) (placeParameter r t s) (f_inf j i)) g')) ∧
        (a < s.re →
          ∃ hmem : ∀ j v, padicFlatShift D Dd v.1 0 s (f_fin j v) ∈
              (padicData v.1).shahidiSourceDomain hm hn s (π₁ v.1) (π₂ v.1) (μS v),
            Integrable (fun p : MatInf × (∀ v : S, Rect v.1) =>
                blockSwapTwistedKernel φ s g
                  (archimedeanMatrix F r t p.1 + localMatricesHom r t S p.2))
              ((archimedeanOpenCellHaar F r t).prod
                (Measure.pi fun v : S => localBlockSwapMeasure r t v.1)) →
            ∀ A : ∀ i, InducedMap (B := blockShape r t)
                (B' := NormalizedIntertwining.permutedShape (blockShape r t)
                  LocalJacquet.swapBlocks) (π i)
                (placeParameter r t s)
                (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i))
                (NormalizedIntertwining.permutedParameter (B := blockShape r t)
                  LocalJacquet.swapBlocks (placeParameter r t s)),
              (∀ i, IsIntertwiningIntegral (F := placeField i) (B := blockShape r t) (μ i)
                LocalJacquet.swapBlocks (π i) (placeParameter r t s) (A i)) →
              blockSwapArchimedeanIntegral r t S φ s g =
                ((jointCellFactor r t μ : ℝ) : ℂ) *
                  ((∏ v : S, (determinantTwist (r := r) (t := t) v.1 s
                        (padicBlockSwapPoint v.1 0 g) : ℂ) *
                      ((padicBlockSwapMeasureRatio v.1 (μS v) : ℝ) : ℂ)) *
                    (heightPower F r t s (blockSwapFiniteBase r t S g) *
                      ∑ j, jointTransport (B := NormalizedIntertwining.permutedShape
                          (blockShape r t) LocalJacquet.swapBlocks)
                        (fun _ => NormalizedIntertwining.permutedParameter (B := blockShape r t)
                          LocalJacquet.swapBlocks (placeParameter r t s))
                        (jointPermuted (B := blockShape r t) LocalJacquet.swapBlocks
                          (cuspidalJointRealization e₀ e₁))
                        (Λ j (PiTensorProduct.tprod ℂ fun v => pairFlip.symm
                            ((padicData v.1).shahidiTargetEval hm hn s (π₁ v.1) (π₂ v.1)
                              ((padicData v.1).shahidiIntertwining hm hn s (π₁ v.1) (π₂ v.1)
                                (modulusScaling v.1 (μS v)) (padicSmooth v.1 (D.localFactor v.1))
                                (padicSmooth v.1 (Dd.localFactor v.1))
                                ⟨padicFlatShift D Dd v.1 0 s (f_fin j v), hmem j v⟩)
                              (padicBlockSwapPoint v.1 0 g))) ⊗ₜ
                          PiTensorProduct.tprod ℂ fun i => openCellIntertwining (A i)
                            (flatTransport (compactPictureParameterIndependenceFor (placeField i))
                              (π i) (placeParameter r t 0) (placeParameter r t s) (f_inf j i)))
                        (fun i => (placeModel i).component g))))

set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- **Factorization of the archimedean block-swap integral, uniform in `s`.** Under the
block-model and irreducible-admissibility hypotheses at the infinite places, `HasFiniteSliceSpan`,
and admissibility and simplicity of the local factors at the places of `S`,
`JointBlockSwapFlatFactorizationStatement` holds for all Haar measures `μS` and `μ`. -/
theorem jointBlockSwapFlatFactorization (S : Finset (FinitePlace F)) {φ : AdelicGL F N → ℂ}
    (hφ : IsSection T T' φ)
    (hspan : HasFiniteSliceSpan D.finiteSlice.subspace Dd.finiteSlice.subspace φ)
    (he₀ : ∀ i, IsBlockModel T.placeDensityModels i (π i (0 : Fin 2)) (e₀ i))
    (he₁ : ∀ i, IsBlockModel (dualRealization T').placeDensityModels i (π i (1 : Fin 2)) (e₁ i))
    (hirr : ∀ i k, (π i k).IsIrreducibleAdmissible)
    (hπ₁ : ∀ v ∈ S, (D.localFactor v).IsAdmissible)
    (hπ₁simple : ∀ v ∈ S,
      IsSimpleModule (MonoidAlgebra ℂ (FiniteLocalGL F (r + 1) v)) (π₁ v).asModule)
    (hπ₂ : ∀ v ∈ S, (Dd.localFactor v).IsAdmissible)
    (hπ₂simple : ∀ v ∈ S,
      IsSimpleModule (MonoidAlgebra ℂ (FiniteLocalGL F (t + 1) v)) (π₂ v).asModule)
    (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure]
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i)) :
    JointBlockSwapFlatFactorizationStatement r t e₀ e₁ D Dd S φ μS μ := by
  choose a ha using exists_shahidiSourceDomain_eq_top D Dd S hπ₁ hπ₁simple hπ₂ hπ₂simple μS
  refine (isSlotIntegrable_cuspidalJoint e₀ e₁ he₀ he₁ μ).elim fun c hc => ?_
  refine ⟨∑ v, |a v| + |c|, fun g => ?_⟩
  refine (jointFlatSections e₀ e₁ D Dd S hφ hspan he₀ he₁ g).elim fun d hd => ?_
  refine hd.elim fun f hf => ?_
  refine hf.elim fun Λ hΛ => ?_
  refine hΛ.elim fun f_inf hflat => ?_
  refine ⟨d, f, Λ, f_inf, fun s => ⟨hflat s, fun hs => ?_⟩⟩
  have hsum : 0 ≤ ∑ v, |a v| := Finset.sum_nonneg fun v _ => abs_nonneg (a v)
  have hsv (v : S) : a v < s.re :=
    lt_of_le_of_lt ((le_abs_self (a v)).trans
      (Finset.single_le_sum (fun w _ => abs_nonneg (a w)) (Finset.mem_univ v)))
      (lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg c)) hs)
  have hcs : c < s.re :=
    lt_of_le_of_lt ((le_abs_self c).trans (le_add_of_nonneg_left hsum)) hs
  have hmem : ∀ j v, padicFlatShift D Dd v.1 0 s (f j v) ∈
      (padicData v.1).shahidiSourceDomain hm hn s (π₁ v.1) (π₂ v.1) (μS v) :=
    fun j v => Submodule.eq_top_iff'.mp (ha v s (hsv v)) _
  refine ⟨hmem, fun hInt A hA => ?_⟩
  have hloc : ∀ (y : ∀ v : S, FiniteLocalGL F Nv v.1)
      (g' : ∀ i : Index F, Langlands.GeneralLinear N (placeField i)),
      twisted (r := r) (t := t) φ s
          (blockSemilocal r t S y * jointInclusion N g' * blockSwapFiniteBase r t S g) =
        (∏ v : S, (determinantTwist (r := r) (t := t) v.1 s (y v) : ℂ)) *
          ∑ j, jointTransport (fun _ => placeParameter r t s) (cuspidalJointRealization e₀ e₁)
            ((heightPower F r t s (blockSwapFiniteBase r t S g) • Λ j)
              (PiTensorProduct.tprod ℂ fun v =>
                (padicData v.1).shahidiSourceEval hm hn s (π₁ v.1) (π₂ v.1)
                  (padicFlatShift D Dd v.1 0 s (f j v)) (y v)) ⊗ₜ
              PiTensorProduct.tprod ℂ fun i =>
                flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i)
                  (placeParameter r t 0) (placeParameter r t s) (f_inf j i)) g' :=
    fun y g' => (hflat s y g').trans (congrArg (fun w => _ * w)
      (sum_apply_smul_tmul _ _ _ _ _ g').symm)
  have hsum' := blockSwapArchimedeanIntegral_eq_sum (r := r) (t := t) (φ := φ) e₀ e₁ D Dd S
    he₀ he₁ hirr s g μS μ (fun j v => ⟨padicFlatShift D Dd v.1 0 s (f j v), hmem j v⟩)
    (fun j => heightPower F r t s (blockSwapFiniteBase r t S g) • Λ j)
    (fun j i => flatTransport (compactPictureParameterIndependenceFor (placeField i)) (π i)
      (placeParameter r t 0) (placeParameter r t s) (f_inf j i)) hloc hInt (hc s hcs) A hA
  exact hsum'.trans (congrArg (fun w => _ * (_ * w)) (sum_apply_smul_tmul _ _ _ _ _ _))

end Langlands.Global.CuspidalPairEisenstein
