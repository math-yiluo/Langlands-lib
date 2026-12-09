import Langlands.Representation.NormalizedIntertwining.Archimedean.JointRealizationTransport
import Langlands.Representation.NormalizedIntertwining.Archimedean.TwoBlockSwapComparison

/-!
# Joint transports on the two-block open cell

The rectangular open cell `w u(X)` of the two-block interchange differs from the integration
points `w_σ⁻¹ n_σ(x)` of the intertwining integral by the sign block scalar `swapSigns`
(`LocalJacquet.openCellWeyl_eq_signed`). For joint transports, left translation of the points by
unitary block scalars is the same as left translation of the sections
(`jointTransport_translateByBlockScalar`). The open-cell form `openCellIntertwining A` of an
intertwining map `A` is `A` after left translation by `swapSigns`; at one place it is the
intertwining integral over the open cell (`integral_openCell_eq_openCellIntertwining`). So the
integral over the open cells at all places of a sum of joint transports is the sum of the joint
transports of the permuted joint realization at the images of the sections under the open-cell
forms (`integral_sum_jointTransport_openCell`).
-/

noncomputable section

open scoped TensorProduct
open MeasureTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.HarmonicAnalysis Stages

section Sign

variable {K : Type} [RCLike K] {N : ℕ} {B : BlockShape N}

/-- Block scalars with entries of absolute value one are unitary. -/
theorem blockScalar_mem_unitaryCompact (a : Fin B.length → Kˣ) (ha : ∀ b, ‖(a b : K)‖ = 1) :
    B.blockScalar K a ∈ unitaryCompact K N := by
  change ((B.blockScalar K a : Langlands.GeneralLinear N K) : Matrix (Fin N) (Fin N) K) ∈
    Matrix.unitaryGroup (Fin N) K
  rw [BlockShape.coe_blockScalar, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  simp [RCLike.conj_mul, ha]

/-- The slice of a left translate by a block scalar is the slice at the translated point. -/
theorem slice_mul_left_blockScalar (s : Fin B.length → ℂ) (a : Fin B.length → Kˣ)
    (f : Langlands.GeneralLinear N K → ℂ) (y : Langlands.GeneralLinear N K) :
    slice B s (fun z => f (B.blockScalar K a * z)) y = slice B s f (B.blockScalar K a * y) := by
  funext m
  have hcomm : B.blockScalar K a * B.leviEmbedding K m =
      B.leviEmbedding K m * B.blockScalar K a := by
    change B.leviEmbedding K (B.blockScalarLevi K a) * B.leviEmbedding K m =
      B.leviEmbedding K m * B.leviEmbedding K (B.blockScalarLevi K a)
    simpa only [map_mul] using congrArg (B.leviEmbedding K) (B.blockScalarLevi_commute K a m)
  simp only [slice, ← mul_assoc, hcomm]

/-- The Levi tensor of the slice at `k` of the translate of `f` by a unitary block scalar `d` is
the Levi tensor of the slice of `f` at `d k`. -/
theorem leviTensorSlice_translateByBlockScalar {π : Blocks K B} {s : Fin B.length → ℂ}
    (a : Fin B.length → Kˣ) (ha : ∀ b, ‖(a b : K)‖ = 1) (k : unitaryCompact K N)
    (f : inducedKFinite π s) :
    leviTensorSlice s k (translateByBlockScalar a f) =
      leviTensorSlice s ⟨B.blockScalar K a * (k : Langlands.GeneralLinear N K),
        mul_mem (blockScalar_mem_unitaryCompact a ha) k.2⟩ f := by
  apply leviTensorMap_injective π
  rw [leviTensorMap_leviTensorSlice, leviTensorMap_leviTensorSlice]
  exact slice_mul_left_blockScalar s a (f : Langlands.GeneralLinear N K → ℂ) k

end Sign

section Joint

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : ι → Type} [∀ i, RCLike (𝕜 i)]
  {N : ℕ} {B : BlockShape N} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {π : ∀ i, Blocks (𝕜 i) B} {s : ι → Fin B.length → ℂ}

/-- Conjugation of a parabolic element by a block scalar does not change its Levi projection. -/
theorem leviProjection_blockScalar_conj {K : Type} [RCLike K] (a : Fin B.length → Kˣ)
    (p : B.parabolic K) :
    B.leviProjection K (B.leviInParabolic K (B.blockScalarLevi K a) * p *
      (B.leviInParabolic K (B.blockScalarLevi K a))⁻¹) = B.leviProjection K p := by
  rw [map_mul, map_mul, map_inv, BlockShape.leviProjection_section,
    B.blockScalarLevi_commute K a, mul_inv_cancel_right]

/-- **Translation by unitary block scalars.** For a joint realization, translating the sections
on the left by block scalars with entries of absolute value one is the same as translating the
points of the joint transport. -/
theorem jointTransport_translateByBlockScalar
    {Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)} (hΘ : IsJointRealization Θ)
    (a : ∀ i, Fin B.length → (𝕜 i)ˣ) (ha : ∀ i b, ‖(a i b : 𝕜 i)‖ = 1) (c : W)
    (f : ∀ i, inducedKFinite (π i) (s i)) (g : ∀ i, Langlands.GeneralLinear N (𝕜 i)) :
    jointTransport s Θ (c ⊗ₜ PiTensorProduct.tprod ℂ fun i => translateByBlockScalar (a i) (f i))
        g =
      jointTransport s Θ (c ⊗ₜ PiTensorProduct.tprod ℂ f)
        fun i => B.blockScalar (𝕜 i) (a i) * g i := by
  obtain ⟨p, k, rfl⟩ : ∃ (p : ∀ i, B.parabolic (𝕜 i)) (k : ∀ i, unitaryCompact (𝕜 i) N),
      g = fun i => (p i : Langlands.GeneralLinear N (𝕜 i)) * k i :=
    ⟨fun i => iwasawaParabolic B (g i), fun i => iwasawaCompact B (g i),
      funext fun i => iwasawa_eq B (g i)⟩
  let z : ∀ i, B.parabolic (𝕜 i) := fun i => B.leviInParabolic (𝕜 i) (B.blockScalarLevi (𝕜 i) (a i))
  let p' : ∀ i, B.parabolic (𝕜 i) := fun i => z i * p i * (z i)⁻¹
  let k' : ∀ i, unitaryCompact (𝕜 i) N := fun i =>
    ⟨B.blockScalar (𝕜 i) (a i) * (k i : Langlands.GeneralLinear N (𝕜 i)), mul_mem (blockScalar_mem_unitaryCompact (a i) (ha i)) (k i).2⟩
  have hpts : (fun i => B.blockScalar (𝕜 i) (a i) *
      ((p i : Langlands.GeneralLinear N (𝕜 i)) * k i)) =
      fun i => (p' i : Langlands.GeneralLinear N (𝕜 i)) * k' i := by
    funext i
    change _ = (z i : Langlands.GeneralLinear N (𝕜 i)) * p i * (z i : Langlands.GeneralLinear N (𝕜 i))⁻¹ *
      (B.blockScalar (𝕜 i) (a i) * k i)
    change _ = B.blockScalar (𝕜 i) (a i) * p i * (B.blockScalar (𝕜 i) (a i))⁻¹ *
      (B.blockScalar (𝕜 i) (a i) * k i)
    group
  have hm : ∀ i, B.leviProjection (𝕜 i) (p' i) = B.leviProjection (𝕜 i) (p i) := fun i =>
    leviProjection_blockScalar_conj (a i) (p i)
  have hsl : (fun i => leviTensorSlice (s i) (k i) (translateByBlockScalar (a i) (f i))) =
      fun i => leviTensorSlice (s i) (k' i) (f i) :=
    funext fun i => leviTensorSlice_translateByBlockScalar (a i) (ha i) (k i) (f i)
  rw [hpts, jointTransport_tmul_tprod_parabolic hΘ, jointTransport_tmul_tprod_parabolic hΘ, hsl]
  simp only [hm]

end Joint

section OpenCell

open Langlands.Global.CuspidalPairEisenstein Langlands.Global.CuspidalPairEisenstein.LocalJacquet
open Langlands.RankinSelberg (rectangularMeasure)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : ι → Type} [∀ i, RCLike (𝕜 i)]
  [∀ i, MeasurableSpace (𝕜 i)] [∀ i, BorelSpace (𝕜 i)]
  {r t : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {π : ∀ i, Blocks (𝕜 i) (blockShape r t)} {s : ι → Fin (blockShape r t).length → ℂ}

/-- The signs of the two-block interchange have absolute value one. -/
theorem norm_swapSigns (K : Type) [RCLike K] (b : Fin 2) : ‖(swapSigns K t b : K)‖ = 1 := by
  simp only [swapSigns]
  split_ifs <;> simp

/-- Left translation by a block scalar, as a linear map on the induced `K`-finite vectors. -/
def blockScalarTranslation {K : Type} [RCLike K] {N : ℕ} {B : BlockShape N} {π : Blocks K B}
    {s : Fin B.length → ℂ} (a : Fin B.length → Kˣ) : inducedKFinite π s →ₗ[ℂ] inducedKFinite π s where
  toFun := translateByBlockScalar a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem blockScalarTranslation_apply {K : Type} [RCLike K] {N : ℕ} {B : BlockShape N}
    {π : Blocks K B} {s : Fin B.length → ℂ} (a : Fin B.length → Kˣ) (f : inducedKFinite π s) :
    blockScalarTranslation a f = translateByBlockScalar a f :=
  rfl

set_option backward.isDefEq.respectTransparency true in
/-- The **open-cell form** of an intertwining map `A` for the interchange `swapBlocks` of the two
blocks of `blockShape r t`: `A` composed with left translation by the sign block scalar
`swapSigns`. When `A` is given by the intertwining integral, its value at `g` is the integral over
the rectangular open cell `w u(X)` (`integral_openCell_eq_openCellIntertwining`). -/
def openCellIntertwining {K : Type} [RCLike K] {π : Blocks K (blockShape r t)}
    {s : Fin (blockShape r t).length → ℂ}
    (A : InducedMap (B := blockShape r t) (B' := permutedShape (blockShape r t) swapBlocks)
      π s (permutedBlocks (B := blockShape r t) swapBlocks π)
      (permutedParameter (B := blockShape r t) swapBlocks s)) :
    inducedKFinite π s →ₗ[ℂ] inducedKFinite (permutedBlocks (B := blockShape r t) swapBlocks π)
      (permutedParameter (B := blockShape r t) swapBlocks s) :=
  A.val ∘ₗ blockScalarTranslation (swapSigns K t)

set_option backward.isDefEq.respectTransparency true in
theorem openCellIntertwining_apply {K : Type} [RCLike K] {π : Blocks K (blockShape r t)}
    {s : Fin (blockShape r t).length → ℂ}
    (A : InducedMap (B := blockShape r t) (B' := permutedShape (blockShape r t) swapBlocks)
      π s (permutedBlocks (B := blockShape r t) swapBlocks π)
      (permutedParameter (B := blockShape r t) swapBlocks s)) (f : inducedKFinite π s) :
    openCellIntertwining A f = A.val (translateByBlockScalar (swapSigns K t) f) :=
  rfl

set_option backward.isDefEq.respectTransparency true in
/-- At one place, the intertwining integral over the rectangular open cell is the open-cell form
of the intertwining map (`integral_openCell_eq_intertwiningIntegral`). -/
theorem integral_openCell_eq_openCellIntertwining {K : Type} [RCLike K] [MeasurableSpace K]
    [BorelSpace K] (μ : AdditiveHaarMeasure K) [SigmaFinite μ.measure]
    {π : Blocks K (blockShape r t)} {s : Fin (blockShape r t).length → ℂ}
    {A : InducedMap (B := blockShape r t) (B' := permutedShape (blockShape r t) swapBlocks)
      π s (permutedBlocks (B := blockShape r t) swapBlocks π)
      (permutedParameter (B := blockShape r t) swapBlocks s)}
    (hA : IsIntertwiningIntegral (F := K) (B := blockShape r t) μ swapBlocks π s A)
    (f : inducedKFinite π s) (g : Langlands.GeneralLinear (r + t + 2) K) :
    ∫ X, (f : Langlands.GeneralLinear (r + t + 2) K → ℂ)
        (openCellWeyl K r t * openCellUnipotent K r t X * g) ∂(rectangularMeasure μ (t + 1) (r + 1)) =
      (openCellIntertwining A f : Langlands.GeneralLinear (r + t + 2) K → ℂ) g :=
  integral_openCell_eq_intertwiningIntegral K r t μ hA f g

set_option backward.isDefEq.respectTransparency true in
/-- **Intertwining integrals of joint transports over the open cells.** If the summed integrand
over the rectangular open cells `w u(X_i)` at all places is integrable, its integral is the sum of
the joint transports of the permuted joint realization at the images under the intertwining maps
of the sections translated by the sign block scalar `swapSigns`. -/
theorem integral_sum_jointTransport_openCell (hT : RealizationTransportStatement)
    {Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 (blockShape r t) → ℂ)}
    (hΘ : IsJointRealization Θ) (hadm : ∀ i k, IsAdmissibleGKModule (π i k).gkRep)
    (μ : ∀ i, AdditiveHaarMeasure (𝕜 i)) [∀ i, SigmaFinite (μ i).measure]
    {A : ∀ i, InducedMap (B := blockShape r t) (B' := permutedShape (blockShape r t) swapBlocks)
      (π i) (s i) (permutedBlocks (B := blockShape r t) swapBlocks (π i))
      (permutedParameter (B := blockShape r t) swapBlocks (s i))}
    (hA : ∀ i, IsIntertwiningIntegral (F := 𝕜 i) (B := blockShape r t) (μ i) swapBlocks (π i) (s i)
      (A i))
    (hslot : IsSlotIntegrable μ swapBlocks s Θ) {d : ℕ} (c : Fin d → W)
    (f : Fin d → ∀ i, inducedKFinite (π i) (s i))
    (g : ∀ i, Langlands.GeneralLinear (r + t + 2) (𝕜 i))
    (hint : Integrable (fun X : ∀ i, Matrix (Fin (t + 1)) (Fin (r + 1)) (𝕜 i) =>
        ∑ j, jointTransport s Θ (c j ⊗ₜ PiTensorProduct.tprod ℂ (f j))
          fun i => openCellWeyl (𝕜 i) r t * openCellUnipotent (𝕜 i) r t (X i) * g i)
      (Measure.pi fun i => rectangularMeasure (μ i) (t + 1) (r + 1))) :
    ∫ X, ∑ j, jointTransport s Θ (c j ⊗ₜ PiTensorProduct.tprod ℂ (f j))
        (fun i => openCellWeyl (𝕜 i) r t * openCellUnipotent (𝕜 i) r t (X i) * g i)
        ∂(Measure.pi fun i => rectangularMeasure (μ i) (t + 1) (r + 1)) =
      ∑ j, jointTransport (B := permutedShape (blockShape r t) swapBlocks)
        (fun i => permutedParameter (B := blockShape r t) swapBlocks (s i))
        (jointPermuted (B := blockShape r t) swapBlocks Θ)
        (c j ⊗ₜ PiTensorProduct.tprod ℂ fun i =>
          openCellIntertwining (A i) (f j i)) g := by
  let e : (∀ i, InversionCoordinates (blockShape r t) swapBlocks → 𝕜 i) ≃ᵐ
      (∀ i, Matrix (Fin (t + 1)) (Fin (r + 1)) (𝕜 i)) :=
    MeasurableEquiv.piCongrRight fun i => inversionRectangle (𝕜 i) r t
  have he : MeasurePreserving e (Measure.pi fun i => Measure.pi fun _ => (μ i).measure)
      (Measure.pi fun i => rectangularMeasure (μ i) (t + 1) (r + 1)) :=
    measurePreserving_pi _ _ fun i => measurePreserving_inversionRectangle (𝕜 i) r t (μ i)
  let G : (∀ i, Matrix (Fin (t + 1)) (Fin (r + 1)) (𝕜 i)) → ℂ := fun X =>
    ∑ j, jointTransport s Θ (c j ⊗ₜ PiTensorProduct.tprod ℂ (f j))
      fun i => openCellWeyl (𝕜 i) r t * openCellUnipotent (𝕜 i) r t (X i) * g i
  have hG : ∀ x, G (e x) = ∑ j, jointTransport s Θ
      (c j ⊗ₜ PiTensorProduct.tprod ℂ fun i => translateByBlockScalar (swapSigns (𝕜 i) t) (f j i))
      fun i => (weylRepresentative (𝕜 i) (blockShape r t) swapBlocks)⁻¹ *
        inversionRadical (𝕜 i) (blockShape r t) swapBlocks (x i) * g i := by
    intro x
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [jointTransport_translateByBlockScalar hΘ _ (fun i => norm_swapSigns (𝕜 i))]
    refine congrArg _ (funext fun i => ?_)
    change openCellWeyl (𝕜 i) r t * openCellUnipotent (𝕜 i) r t
        (inversionRectangle (𝕜 i) r t (x i)) * g i = _
    rw [openCellWeyl_eq_signed, openCellUnipotent_eq_inversionRadical,
      MeasurableEquiv.symm_apply_apply]
    simp only [mul_assoc]
  have hint' := (he.integrable_comp_emb e.measurableEmbedding).mpr hint
  have hcomp : G ∘ e = fun x => ∑ j, jointTransport s Θ
      (c j ⊗ₜ PiTensorProduct.tprod ℂ fun i => translateByBlockScalar (swapSigns (𝕜 i) t) (f j i))
      fun i => (weylRepresentative (𝕜 i) (blockShape r t) swapBlocks)⁻¹ *
        inversionRadical (𝕜 i) (blockShape r t) swapBlocks (x i) * g i := funext hG
  rw [hcomp] at hint'
  change ∫ X, G X ∂_ = _
  rw [← he.integral_comp' G]
  simp only [hG]
  exact integral_sum_jointTransport hT hΘ hadm hA hslot c
    (fun j i => translateByBlockScalar (swapSigns (𝕜 i) t) (f j i)) g hint'

end OpenCell

end Langlands.NormalizedIntertwining.Archimedean
