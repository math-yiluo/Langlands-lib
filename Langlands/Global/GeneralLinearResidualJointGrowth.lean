import Langlands.Global.GeneralLinearResidualPadicGrowth
import Langlands.Representation.NormalizedIntertwining.Archimedean.JointTransportEntireCoefficients

/-! # Quotient estimates for joint transport -/

noncomputable section
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.ComplexAnalysis

variable {f g : ℂ → ℂ}

theorem HasRightQuotientGrowth.fun_mul (hf : HasRightQuotientGrowth f)
    (hg : HasRightQuotientGrowth g) : HasRightQuotientGrowth (fun t => f t * g t) := hf.mul hg

namespace IsQuotientCombination

variable {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']

theorem map {x : ℂ → M} (hx : IsQuotientCombination x) (A : M →ₗ[ℂ] M') :
    IsQuotientCombination fun z => A (x z) := by
  obtain ⟨d, h, w, hh, hxz⟩ := hx
  refine ⟨d, h, fun k => A (w k), hh, fun z => ?_⟩
  show A (x z) = ∑ k, h k z • A (w k)
  rw [hxz z, map_sum]
  simp only [map_smul]

theorem tprod {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] {x : ∀ i, ℂ → M i}
    (hx : ∀ i, IsQuotientCombination (x i)) :
    IsQuotientCombination fun z => PiTensorProduct.tprod ℂ fun i => x i z := by
  choose d h w hh hxz using hx
  let e := Fintype.equivFin (∀ i, Fin (d i))
  refine ⟨Fintype.card (∀ i, Fin (d i)), fun k z => ∏ i, h i (e.symm k i) z,
    fun k => PiTensorProduct.tprod ℂ fun i => w i (e.symm k i),
    fun k => HasRightQuotientGrowth.prod _ fun i _ => hh i _, fun z => ?_⟩
  have hexp : (fun i => x i z) = fun i => ∑ k, h i k z • w i k := funext fun i => hxz i z
  show PiTensorProduct.tprod ℂ (fun i => x i z) =
    ∑ k, (∏ i, h i (e.symm k i) z) • PiTensorProduct.tprod ℂ (fun i => w i (e.symm k i))
  rw [hexp, MultilinearMap.map_sum]
  simp only [MultilinearMap.map_smul_univ]
  exact (Fintype.sum_equiv e _ _ fun a => by simp only [Equiv.symm_apply_apply])

end IsQuotientCombination

end Langlands.ComplexAnalysis

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.ComplexAnalysis
open Langlands.LocalFactor.Archimedean (HasStripExponentialGrowth)
open Langlands.Archimedean Langlands.GeneralLinear Stages
open Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet (exists_dual_eq_sum_eval)

theorem quotient_dual_of_eval {M X : Type*} [AddCommGroup M] [Module ℂ M]
    (V : Submodule ℂ M) [FiniteDimensional ℂ V] (E : M →ₗ[ℂ] (X → ℂ))
    (hE : ∀ v ∈ V, E v = 0 → v = 0) (x : ℂ → V)
    (hx : ∀ p, HasRightQuotientGrowth fun t => E (x t).val p) (φ : Module.Dual ℂ V) :
    HasRightQuotientGrowth fun t => φ (x t) := by
  obtain ⟨S, γ, hφ⟩ := exists_dual_eq_sum_eval V E hE φ
  simp only [hφ]
  exact HasRightQuotientGrowth.sum _ fun p _ =>
    (HasRightQuotientGrowth.const (γ p)).fun_mul (hx p)

theorem quotient_multilinearMap_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    (Φ : MultilinearMap ℂ M ℂ) (x : ∀ i, ℂ → M i) (V : ∀ i, Submodule ℂ (M i))
    [∀ i, FiniteDimensional ℂ (V i)] (hx : ∀ t i, x i t ∈ V i)
    (hcoord : ∀ i (φ : Module.Dual ℂ (V i)), HasRightQuotientGrowth fun t => φ ⟨x i t, hx t i⟩) :
    HasRightQuotientGrowth fun t => Φ fun i => x i t := by
  let b : ∀ i, Module.Basis (Fin (Module.finrank ℂ (V i))) ℂ (V i) := fun i =>
    Module.finBasis ℂ (V i)
  have hexp : ∀ t, (fun i => x i t) = fun i =>
      ∑ e, (b i).coord e ⟨x i t, hx t i⟩ • ((b i e : V i) : M i) := by
    intro t
    funext i
    have h := congrArg Subtype.val ((b i).sum_repr ⟨x i t, hx t i⟩)
    rw [Submodule.coe_sum] at h
    simpa only [Module.Basis.coord_apply, Submodule.coe_smul] using h.symm
  have hΦ : ∀ t, Φ (fun i => x i t) = ∑ e : (∀ i, Fin (Module.finrank ℂ (V i))),
      (∏ i, (b i).coord (e i) ⟨x i t, hx t i⟩) * Φ (fun i => ((b i (e i) : V i) : M i)) := by
    intro t
    rw [hexp t, MultilinearMap.map_sum]
    simp only [MultilinearMap.map_smul_univ, smul_eq_mul]
  simp only [hΦ]
  exact HasRightQuotientGrowth.sum _ fun e _ =>
    (HasRightQuotientGrowth.prod _ fun i _ => hcoord i _).fun_mul (HasRightQuotientGrowth.const _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : ι → Type} [∀ i, RCLike (𝕜 i)]
  {N : ℕ} {B : BlockShape N} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {π : ∀ i, Blocks (𝕜 i) B}

attribute [local instance] leviCoefficientsAddCommGroup

private theorem growth_cpow_add (x c a : ℂ) (hx : x ≠ 0) :
    HasRightQuotientGrowth (fun t => x ^ (t * c + a)) := by
  simp_rw [Complex.cpow_add _ _ hx]
  exact (HasRightQuotientGrowth.of_strip (HasStripExponentialGrowth.cpow_linear x c hx)).fun_mul
    (HasRightQuotientGrowth.const _)

theorem quotient_inducingCharacter {F : Type} [RCLike F] (s : ℂ → Fin B.length → ℂ)
    (hs : ∀ j t, s t j = t * s 1 j) (m : B.Levi F) :
    HasRightQuotientGrowth (fun t => inducingCharacter B (s t) m) := by
  unfold inducingCharacter
  refine HasRightQuotientGrowth.prod _ fun j _ => ?_
  conv => arg 1; ext z; rw [hs j z]
  exact growth_cpow_add _ _ _ (Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (Units.ne_zero _)))

/-- The compact restrictions lie in fixed finite-dimensional spaces and their
point evaluations have right quotient growth. -/
def HasQuotientCompactPictures (s : ℂ → ι → Fin B.length → ℂ)
    (Z : ∀ t i, inducedKFinite (π i) (s t i)) : Prop :=
  ∃ L : ∀ i, Submodule ℂ (CompactChart (𝕜 i) B), (∀ i, FiniteDimensional ℂ (L i)) ∧
    (∀ t i, compactRestriction (Z t i) ∈ L i) ∧
    ∀ i k m, HasRightQuotientGrowth fun t => compactRestriction (Z t i) k m

omit [Fintype ι] [DecidableEq ι] in
theorem HasHolomorphicCompactPictures.smul_quotient {s : ℂ → ι → Fin B.length → ℂ}
    {Z : ∀ t i, inducedKFinite (π i) (s t i)} (hZ : HasHolomorphicCompactPictures s Z)
    (a : ι → ℂ → ℂ) (h : ∀ i k m, HasRightQuotientGrowth
      (fun t => a i t * compactRestriction (Z t i) k m)) :
    HasQuotientCompactPictures s (fun t i => a i t • Z t i) := by
  obtain ⟨L, hL, hm, -⟩ := hZ
  refine ⟨L, hL, fun t i => ?_, fun i k m => ?_⟩
  · rw [map_smul]
    exact (L i).smul_mem _ (hm t i)
  · simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    exact h i k m

theorem quotient_jointTransport_tmul_tprod
    (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)) (s : ℂ → ι → Fin B.length → ℂ)
    (hs : ∀ i j t, s t i j = t * s 1 i j)
    (Z : ∀ t i, inducedKFinite (π i) (s t i)) (hZ : HasQuotientCompactPictures s Z)
    (c : W) (g : ∀ i, Langlands.GeneralLinear N (𝕜 i)) :
    HasRightQuotientGrowth fun t => jointTransport (s t) Θ (c ⊗ₜ PiTensorProduct.tprod ℂ (Z t)) g := by
  obtain ⟨L, hLfd, hL, hZ⟩ := hZ
  let p : ∀ i, B.parabolic (𝕜 i) := fun i => iwasawaParabolic B (g i)
  let k : ∀ i, unitaryCompact (𝕜 i) N := fun i => iwasawaCompact B (g i)
  let m : JointLevi 𝕜 B := fun i => B.leviProjection (𝕜 i) (p i)
  have hval : ∀ t, jointTransport (s t) Θ (c ⊗ₜ PiTensorProduct.tprod ℂ (Z t)) g =
      (∏ i, inducingCharacter B (s t i) (m i)) *
        Θ (c ⊗ₜ PiTensorProduct.tprod ℂ fun i => leviTensorSlice (s t i) (k i) (Z t i)) m :=
    fun t => by
      change jointValue (s t) Θ p k _ = _
      exact jointValue_tmul_tprod Θ p k c (Z t)
  simp only [hval]
  refine HasRightQuotientGrowth.fun_mul (HasRightQuotientGrowth.prod _ fun i _ =>
    quotient_inducingCharacter (fun t => s t i) (hs i) (m i)) ?_
  let V : ∀ i, Submodule ℂ (LeviCoefficients (π i)) := fun i =>
    ((L i).map (LinearMap.proj (R := ℂ) (φ := fun _ : unitaryCompact (𝕜 i) N =>
      B.Levi (𝕜 i) → ℂ) (k i))).comap (leviTensorMap (π i))
  have hV : ∀ i, FiniteDimensional ℂ (V i) := fun i =>
    Module.Finite.of_injective (LinearMap.restrict (leviTensorMap (π i)) (p := V i)
      (q := (L i).map (LinearMap.proj (R := ℂ) (φ := fun _ : unitaryCompact (𝕜 i) N =>
        B.Levi (𝕜 i) → ℂ) (k i))) (fun _ hx => hx))
      fun a b hab => Subtype.ext (leviTensorMap_injective (π i) (congrArg Subtype.val hab))
  have hmem : ∀ t i, leviTensorSlice (s t i) (k i) (Z t i) ∈ V i := fun t i => by
    refine Submodule.mem_comap.mpr ?_
    rw [leviTensorMap_leviTensorSlice]
    exact Submodule.mem_map_of_mem (hL t i)
  let Φ : MultilinearMap ℂ (fun i => LeviCoefficients (π i)) ℂ :=
    ((LinearMap.proj (R := ℂ) (φ := fun _ : JointLevi 𝕜 B => ℂ) m).comp
      (Θ.comp (TensorProduct.mk ℂ W _ c))).compMultilinearMap (PiTensorProduct.tprod ℂ)
  refine quotient_multilinearMap_of_mem Φ
    (fun i t => leviTensorSlice (s t i) (k i) (Z t i)) V hmem fun i φ => ?_
  refine quotient_dual_of_eval (V i) (leviTensorMap (π i))
    (fun v _ hv => leviTensorMap_injective (π i) (hv.trans (map_zero _).symm))
    (fun t => ⟨_, hmem t i⟩) (fun q => ?_) φ
  change HasRightQuotientGrowth fun t => leviTensorMap (π i) (leviTensorSlice (s t i) (k i) (Z t i)) q
  simp only [leviTensorMap_leviTensorSlice]
  exact hZ i (k i) q

theorem quotient_jointTransport_of_isQuotientCombination
    (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)) (s : ℂ → ι → Fin B.length → ℂ)
    (hs : ∀ i j t, s t i j = t * s 1 i j)
    (Z : ∀ t i, inducedKFinite (π i) (s t i)) (hZ : HasQuotientCompactPictures s Z)
    {c : ℂ → W} (hc : IsQuotientCombination c) (g : ∀ i, Langlands.GeneralLinear N (𝕜 i)) :
    HasRightQuotientGrowth fun t =>
      jointTransport (s t) Θ (c t ⊗ₜ PiTensorProduct.tprod ℂ (Z t)) g := by
  obtain ⟨d, h, w, hh, hcz⟩ := hc
  have hval : ∀ t, jointTransport (s t) Θ (c t ⊗ₜ PiTensorProduct.tprod ℂ (Z t)) g =
      ∑ k, h k t * jointTransport (s t) Θ (w k ⊗ₜ PiTensorProduct.tprod ℂ (Z t)) g := by
    intro t
    rw [hcz t, TensorProduct.sum_tmul, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← TensorProduct.smul_tmul', map_smul, Pi.smul_apply, smul_eq_mul]
  simp only [hval]
  exact HasRightQuotientGrowth.sum _ fun k _ =>
    (hh k).fun_mul (quotient_jointTransport_tmul_tprod Θ s hs Z hZ (w k) g)

theorem quotient_sum_jointTransport_of_isQuotientCombination
    (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)) (s : ℂ → ι → Fin B.length → ℂ)
    (hs : ∀ i j t, s t i j = t * s 1 i j) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : κ → Type*} [∀ v, AddCommGroup (M v)] [∀ v, Module ℂ (M v)] {d : ℕ}
    (Λ : Fin d → (⨂[ℂ] v, M v) →ₗ[ℂ] W) (Y : Fin d → ∀ v, ℂ → M v)
    (hY : ∀ j v, IsQuotientCombination (Y j v))
    (Z : Fin d → ∀ t i, inducedKFinite (π i) (s t i))
    (hZ : ∀ j, HasQuotientCompactPictures s (Z j))
    (g : ∀ i, Langlands.GeneralLinear N (𝕜 i)) :
    HasRightQuotientGrowth fun t => ∑ j, jointTransport (s t) Θ
      (Λ j (PiTensorProduct.tprod ℂ fun v => Y j v t) ⊗ₜ PiTensorProduct.tprod ℂ (Z j t)) g :=
  HasRightQuotientGrowth.sum _ fun j _ =>
    quotient_jointTransport_of_isQuotientCombination Θ s hs (Z j) (hZ j)
      ((IsQuotientCombination.tprod (hY j)).map (Λ j)) g

end Langlands.NormalizedIntertwining.Archimedean
