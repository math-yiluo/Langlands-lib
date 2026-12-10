import Langlands.Representation.NormalizedIntertwining.Archimedean.JointRealization
import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetAveraging
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactFamilyRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.JointCompactExpansion

/-! # Holomorphy of joint transports of families with finite-dimensional compact pictures -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Stages
open Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet (exists_dual_eq_sum_eval)

/-- Let `x t` move in a finite-dimensional subspace `V` on which the linear map `E` into functions
on `X` is injective. If every point evaluation `t ↦ E (x t) p` is holomorphic, then so is every
coordinate `t ↦ φ (x t)`, `φ` a linear form on `V`. -/
theorem differentiable_dual_of_eval {M X : Type*} [AddCommGroup M] [Module ℂ M]
    (V : Submodule ℂ M) [FiniteDimensional ℂ V] (E : M →ₗ[ℂ] (X → ℂ))
    (hE : ∀ v ∈ V, E v = 0 → v = 0) (x : ℂ → V)
    (hx : ∀ p, Differentiable ℂ fun t => E (x t).val p) (φ : Module.Dual ℂ V) :
    Differentiable ℂ fun t => φ (x t) := by
  obtain ⟨S, γ, hφ⟩ := exists_dual_eq_sum_eval V E hE φ
  simp only [hφ]
  exact Differentiable.fun_sum fun p _ => (hx p).const_mul (γ p)

/-- A multilinear form evaluated on families `x i t` moving in finite-dimensional subspaces `V i`
is holomorphic in `t` when every coordinate of every `x i t` is. -/
theorem differentiable_multilinearMap_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    (Φ : MultilinearMap ℂ M ℂ) (x : ∀ i, ℂ → M i) (V : ∀ i, Submodule ℂ (M i))
    [∀ i, FiniteDimensional ℂ (V i)] (hx : ∀ t i, x i t ∈ V i)
    (hcoord : ∀ i (φ : Module.Dual ℂ (V i)), Differentiable ℂ fun t => φ ⟨x i t, hx t i⟩) :
    Differentiable ℂ fun t => Φ fun i => x i t := by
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
  exact Differentiable.fun_sum fun e _ =>
    (Differentiable.fun_finsetProd fun i _ => hcoord i _).mul_const _

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : ι → Type} [∀ i, RCLike (𝕜 i)]
  {N : ℕ} {B : BlockShape N} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {π : ∀ i, Blocks (𝕜 i) B}

attribute [local instance] leviCoefficientsAddCommGroup

/-- The inducing character at a fixed Levi point is holomorphic in a holomorphic exponent. -/
theorem differentiable_inducingCharacter {F : Type} [RCLike F] (s : ℂ → Fin B.length → ℂ)
    (hs : ∀ j, Differentiable ℂ fun t => s t j) (m : B.Levi F) :
    Differentiable ℂ fun t => inducingCharacter B (s t) m := by
  unfold inducingCharacter
  refine Differentiable.fun_finsetProd fun j _ => ?_
  refine ((hs j).add_const _).const_cpow (Or.inl ?_)
  exact Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (Units.ne_zero _))

/-- A family `t ↦ (Z t i)_i` of `K`-finite induced vectors, at the exponents `s t i`, **has
holomorphic compact pictures** if at every place `i` the compact pictures
`compactRestriction (Z t i)` lie, for all `t`, in one finite-dimensional space of compact charts
and are holomorphic in `t` at every point of `K × M`. -/
def HasHolomorphicCompactPictures (s : ℂ → ι → Fin B.length → ℂ)
    (Z : ∀ t i, inducedKFinite (π i) (s t i)) : Prop :=
  ∃ L : ∀ i, Submodule ℂ (CompactChart (𝕜 i) B), (∀ i, FiniteDimensional ℂ (L i)) ∧
    (∀ t i, compactRestriction (Z t i) ∈ L i) ∧
    ∀ i k m, Differentiable ℂ fun t => compactRestriction (Z t i) k m

/-- **Holomorphy of joint transports.** Let `s t` be holomorphic exponents and let `Z t i` be
`K`-finite induced vectors at the exponents `s t i` with holomorphic compact pictures. Then for
every coefficient `c` and every point `g`, the joint transport
`jointTransport (s t) Θ (c ⊗ ⊗_i Z t i) g` is holomorphic in `t`. -/
theorem differentiable_jointTransport_tmul_tprod
    (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)) (s : ℂ → ι → Fin B.length → ℂ)
    (hs : ∀ i j, Differentiable ℂ fun t => s t i j)
    (Z : ∀ t i, inducedKFinite (π i) (s t i)) (hZ : HasHolomorphicCompactPictures s Z)
    (c : W) (g : ∀ i, Langlands.GeneralLinear N (𝕜 i)) :
    Differentiable ℂ fun t => jointTransport (s t) Θ (c ⊗ₜ PiTensorProduct.tprod ℂ (Z t)) g := by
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
  refine Differentiable.mul (Differentiable.fun_finsetProd fun i _ =>
    differentiable_inducingCharacter (fun t => s t i) (hs i) (m i)) ?_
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
  refine differentiable_multilinearMap_of_mem Φ
    (fun i t => leviTensorSlice (s t i) (k i) (Z t i)) V hmem fun i φ => ?_
  refine differentiable_dual_of_eval (V i) (leviTensorMap (π i))
    (fun v _ hv => leviTensorMap_injective (π i) (hv.trans (map_zero _).symm))
    (fun t => ⟨_, hmem t i⟩) (fun q => ?_) φ
  change Differentiable ℂ fun t => leviTensorMap (π i) (leviTensorSlice (s t i) (k i) (Z t i)) q
  simp only [leviTensorMap_leviTensorSlice]
  exact hZ i (k i) q

omit [Fintype ι] [DecidableEq ι] in
/-- **Normalized flat families have holomorphic compact pictures.** Let `P i` be meromorphic
presentations, at every place `i`, with admissible target blocks, let `u` be a holomorphic curve
of parameters, and let `f z i` be sections at the parameters `θ i (u z)` with a fixed compact
picture `φ i`. Then the family `(P i).num (u z) (f z i)` has holomorphic compact pictures. -/
theorem hasHolomorphicCompactPictures_num_flat {B₀ : BlockShape N} {ρ : ∀ i, Blocks (𝕜 i) B₀}
    {κ : Type} [Fintype κ] {θ : ι → (κ → ℂ) → Fin B₀.length → ℂ}
    {θ' : ι → (κ → ℂ) → Fin B.length → ℂ} (P : ∀ i, MeromorphicFamily (ρ i) (π i) (θ i) (θ' i))
    (hadm : ∀ i j, IsAdmissibleGKModule (π i j).gkRep) (u : ℂ → κ → ℂ) (hu : Differentiable ℂ u)
    (f : ∀ z i, inducedKFinite (ρ i) (θ i (u z))) (φ : ∀ i, CompactChart (𝕜 i) B₀)
    (hf : ∀ z i, compactRestriction (f z i) = φ i) :
    HasHolomorphicCompactPictures (fun z i => θ' i (u z))
      (fun z i => ((P i).num (u z)).val (f z i)) := by
  have hex : ∀ i, ∃ L : Submodule ℂ (CompactChart (𝕜 i) B), FiniteDimensional ℂ L ∧
      ∀ t, (P i).chartNumerator t (compactRestriction (f 0 i)) ∈ L := fun i =>
    (P i).exists_finiteDimensional_chartNumerator_range _ (hadm i) _ (f 0 i)
  choose L hLfd hLmem using hex
  have hchart : ∀ z i, compactRestriction (((P i).num (u z)).val (f z i)) =
      (P i).chartNumerator (u z) (φ i) := fun z i => by
    rw [← hf z i]
    exact (P i).chart (u z) (f z i)
  refine ⟨L, hLfd, fun z i => ?_, fun i k m => ?_⟩
  · change compactRestriction (((P i).num (u z)).val (f z i)) ∈ L i
    rw [hchart z i, ← hf 0 i]
    exact hLmem i (u z)
  · change Differentiable ℂ fun z => compactRestriction (((P i).num (u z)).val (f z i)) k m
    simp only [hchart]
    exact ((P i).chartNumerator_differentiable (φ i) k m).comp hu

/-- **Normalized flat families.** Under the hypotheses of
`hasHolomorphicCompactPictures_num_flat`, if the target exponents `θ' i (u z)` are holomorphic
in `z`, then for every coefficient `c` and every point `g`, the joint transport of
`c ⊗ ⊗_i (P i).num (u z) (f z i)` is holomorphic in `z`. -/
theorem differentiable_jointTransport_num_flat {B₀ : BlockShape N} {ρ : ∀ i, Blocks (𝕜 i) B₀}
    {κ : Type} [Fintype κ] {θ : ι → (κ → ℂ) → Fin B₀.length → ℂ}
    {θ' : ι → (κ → ℂ) → Fin B.length → ℂ} (P : ∀ i, MeromorphicFamily (ρ i) (π i) (θ i) (θ' i))
    (hadm : ∀ i j, IsAdmissibleGKModule (π i j).gkRep)
    (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)) (u : ℂ → κ → ℂ)
    (hθ' : ∀ i j, Differentiable ℂ fun z => θ' i (u z) j) (hu : Differentiable ℂ u)
    (f : ∀ z i, inducedKFinite (ρ i) (θ i (u z))) (φ : ∀ i, CompactChart (𝕜 i) B₀)
    (hf : ∀ z i, compactRestriction (f z i) = φ i) (c : W)
    (g : ∀ i, Langlands.GeneralLinear N (𝕜 i)) :
    Differentiable ℂ fun z => jointTransport (fun i => θ' i (u z)) Θ
      (c ⊗ₜ PiTensorProduct.tprod ℂ fun i => ((P i).num (u z)).val (f z i)) g :=
  differentiable_jointTransport_tmul_tprod Θ (fun z i => θ' i (u z)) hθ'
    (fun z i => ((P i).num (u z)).val (f z i))
    (hasHolomorphicCompactPictures_num_flat P hadm u hu f φ hf) c g

end Langlands.NormalizedIntertwining.Archimedean
