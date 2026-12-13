import Langlands.Representation.RealReductive.MirrorTensorNonvanishing
import Langlands.Representation.RealReductive.TensorCentralSeparator

/-! # Extremal tensor coordinates in a central block -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.MirrorTensor

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Algebra.HarishChandra UniversalEnvelopingAlgebra LieModule
open scoped TensorProduct

variable {L V W F I : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup F] [Module ℂ F] {H : LieSubalgebra ℂ L} {X Y : H}

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "Z" => Subalgebra.center ℂ U

variable {D : L →ₗ⁅ℂ⁆ Module.End ℂ F} (b : Module.Basis I ℂ F) (η : I → H →ₗ[ℂ] ℂ)
  (hb : ∀ i (h : H), D h (b i) = η i h • b i)

include hb in
theorem coord_cartan (i : I) (h : H) (f : F) : b.coord i (D h f) = η i h * b.coord i f := by
  classical
  suffices (b.coord i).comp (D h) = η i h • b.coord i from DFunLike.congr_fun this f
  apply b.ext
  intro j
  change b.coord i (D h (b j)) = η i h * b.coord i (b j)
  rw [hb, map_smul]
  by_cases hj : j = i
  · subst j; rfl
  · simp [Module.Basis.coord_apply, hj]

include hb in
private theorem kill_lower [Fintype I] (i : I) (f : F)
    (hf : ∀ j, b.coord j f ≠ 0 → (η i X).re ≤ (η j X).re) :
    ∀ x ∈ positiveRootSubmodule H X, b.coord i (D x f) = 0 := by
  intro x hx
  let E := (b.coord i).comp ((LinearMap.applyₗ (R := ℂ) f).comp D.toLinearMap)
  suffices positiveRootSubmodule H X ≤ E.ker from LinearMap.mem_ker.mp (this hx)
  refine iSup₂_le fun χ hχ y hy => ?_
  change b.coord i (D y f) = 0
  rw [← b.sum_repr f, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, ← Module.Basis.coord_apply]
  by_cases hj : b.coord j f = 0
  · rw [hj, zero_mul]
  have he : D (X : L) (D y (b j)) - D y (D (X : L) (b j)) = χ X • D y (b j) := by
    change ⁅D (X : L), D y⁆ (b j) = _
    rw [← LieHom.map_lie, show ⁅(X : L), y⁆ = χ X • y from (mem_weightSpace _ _).mp hy X,
      map_smul, LinearMap.smul_apply]
  have hc := congrArg (b.coord i) he
  rw [map_sub, coord_cartan b η hb, hb, map_smul, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul] at hc
  have hn : η i X - η j X - χ X ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have ht := congrArg Complex.re h
    rw [Complex.sub_re] at ht
    linarith [hf j hj]
  have hz : (η i X - η j X - χ X) * b.coord i (D y (b j)) = 0 := by linear_combination hc
  rw [(mul_eq_zero.mp hz).resolve_left hn, mul_zero]

include hb in
/-- The nonzero coordinate of smallest real weight on the image of `p` kills
all positive-root images. -/
theorem exists_extreme [Fintype I] (p : W →ₗ[ℂ] F) (hp : p ≠ 0) (X : H) :
    ∃ i, b.coord i ∘ₗ p ≠ 0 ∧ ∀ x ∈ positiveRootSubmodule H X, ∀ w, b.coord i (D x (p w)) = 0 := by
  classical
  let s := Finset.univ.filter fun i => b.coord i ∘ₗ p ≠ 0
  have hs : s.Nonempty := by
    by_contra hn
    apply hp
    ext w
    apply b.repr.injective
    ext i
    have h : b.coord i ∘ₗ p = 0 := by
      by_contra hi
      exact hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    rw [LinearMap.zero_apply, map_zero]
    exact DFunLike.congr_fun h w
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s (fun i => (η i X).re) hs
  refine ⟨i, (Finset.mem_filter.mp hi).2, fun x hx w => kill_lower b η hb i (p w) ?_ x hx⟩
  exact fun j hj => hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he =>
    hj (DFunLike.congr_fun he w)⟩)

variable [FiniteDimensional ℂ L]

theorem central_eq (hC : IsSplitCartan H) (hX : IsRealRegular H X) (B : WeightBasis H)
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ W) (ψ : Z →ₐ[ℂ] ℂ)
    (hψ : ∀ w, w ∈ generalizedEigenspace d ψ)
    (ν : H →ₗ[ℂ] ℂ) (q : Module.Dual ℂ W) (hne : q ≠ 0)
    (hp : ∀ x ∈ positiveRootSubmodule H X, ∀ w, q (d x w) = 0)
    (hc : ∀ h : H, ∀ w, q (d h w) = ν h * q w) :
    highestWeightParameterCharacter hC (ν - B.rho X) = ψ := by
  apply AlgHom.ext
  intro z
  let c := highestWeightParameterCharacter hC (ν - B.rho X) z
  have he (w : W) : q (lift ℂ d z.val w) = c * q w :=
    transpose_eigen_center hC hX B ν (lift ℂ d) q (by simpa only [lift_ι_apply] using hp)
      (by simpa only [lift_ι_apply] using hc) z w
  let T := lift ℂ d z.val - ψ z • (1 : Module.End ℂ W)
  have hpow (w : W) (n : ℕ) : q ((T ^ n) w) = (c - ψ z) ^ n * q w := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, show ∀ v, T v = _ from fun v =>
        (show T v = lift ℂ d z.val v - ψ z • v from rfl), map_sub, he, map_smul,
        smul_eq_mul, ih, pow_succ', mul_assoc, sub_mul]
  by_contra hn
  apply hne
  ext w
  obtain ⟨n, hn'⟩ := mem_generalizedEigenspace.mp (hψ w) z
  have h := hpow w n
  rw [show (T ^ n) w = 0 from hn', map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero n (sub_ne_zero.mpr hn))

variable [Fintype I]

include hb in
/-- On any submodule of the translated block detected by a tensor coordinate,
there is a nonzero transpose eigenfunctional killed by the original positive
system. Its shifted parameter gives the character of the block. -/
theorem exists_weight (hC : IsSplitCartan H) (hX : IsRealRegular H X) (B : WeightBasis H)
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dW : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (ψ : Z →ₐ[ℂ] ℂ) (hψ : ∀ w, w ∈ generalizedEigenspace dW ψ)
    (Λ : H →ₗ[ℂ] ℂ) (q : Module.Dual ℂ V)
    (hp : ∀ x ∈ positiveRootSubmodule H X, ∀ v, q (d x v) = 0)
    (hc : ∀ h : H, ∀ v, q (d h v) = (Λ + B.rho X) h * q v)
    (j : W →ₗ[ℂ] V ⊗[ℂ] F) (hj : ∀ x w, j (dW x w) = tensorLieAction d D x (j w))
    (hn : ∃ l : Module.Dual ℂ F, ∃ w, q (slice l (j w)) ≠ 0) :
    ∃ (i : I) (g : Module.Dual ℂ W), highestWeightParameterCharacter hC (Λ + η i) = ψ ∧
      g ≠ 0 ∧ (∀ x ∈ positiveRootSubmodule H X, ∀ w, g (dW x w) = 0) ∧
      ∀ h : H, ∀ w, g (dW h w) = (Λ + B.rho X + η i) h * g w := by
  let p := (TensorProduct.lid ℂ F).toLinearMap.comp (q.rTensor F)
  have he (l : Module.Dual ℂ F) (t : V ⊗[ℂ] F) : l (p t) = q (slice l t) := by
    induction t using TensorProduct.inductionOn with
    | tmul v f => simp [p, mul_comm]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  have hn' : p.comp j ≠ 0 := by
    obtain ⟨l, w, hw⟩ := hn
    intro h
    apply hw
    rw [← he, show p (j w) = 0 from DFunLike.congr_fun h w, map_zero]
  obtain ⟨i, hi, hkill⟩ := exists_extreme b η hb _ hn' X
  let g := b.coord i ∘ₗ (p.comp j)
  have hg (w : W) : g w = q (slice (b.coord i) (j w)) := he (b.coord i) (j w)
  have hgpos : ∀ x ∈ positiveRootSubmodule H X, ∀ w, g (dW x w) = 0 := by
    intro x hx w
    rw [hg, hj, slice_lie, map_add, hp _ hx, zero_add, ← he]
    exact hkill x hx w
  have hgcart : ∀ h : H, ∀ w, g (dW h w) = (Λ + B.rho X + η i) h * g w := by
    intro h w
    rw [hg, hj, slice_lie, map_add, hc, ← he ((b.coord i).comp _), LinearMap.comp_apply,
      coord_cartan b η hb, he, hg]
    simp only [LinearMap.add_apply, add_mul]
  refine ⟨i, g, ?_, hi, hgpos, hgcart⟩
  have hh := central_eq hC hX B dW ψ hψ _ g hi hgpos hgcart
  rwa [show Λ + B.rho X + η i - B.rho X = Λ + η i by abel] at hh

include hb in
/-- Nonvanishing of a tensor coordinate in the target generalized block, given
a maximal weight in the chamber opposite `Y`. -/
theorem exists_block_slice (hC : IsSplitCartan H) (hX : IsRealRegular H X)
    (hY : IsRealRegular H Y) (B : WeightBasis H) (d : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (Λ μ : H →ₗ[ℂ] ℂ) (hΛ : ∀ i : ReflectionRoot H, (i.root Y).re < 0 → 0 ≤ (Λ i.coroot).re)
    (hscalar : ∀ (c : Z) (v : V), lift ℂ d c.val v = highestWeightParameterCharacter hC Λ c • v)
    (hμ : ∃ i, η i = μ ∧ ∀ j, (μ Y).re ≤ (η j Y).re)
    (q : Module.Dual ℂ V) (hne : q ≠ 0)
    (hp : ∀ x ∈ positiveRootSubmodule H X, ∀ v, q (d x v) = 0)
    (hc : ∀ h : H, ∀ v, q (d h v) = (Λ + B.rho X) h * q v)
    (hfin : ∀ v, FiniteDimensional ℂ (envelopingCenterOrbitSpan (tensorLieAction d D) v))
    (hs : ∀ x, ∀ y ∈ generalizedEigenspace (tensorLieAction d D)
      (highestWeightParameterCharacter hC (Λ + μ)), tensorLieAction d D x y ∈
      generalizedEigenspace (tensorLieAction d D) (highestWeightParameterCharacter hC (Λ + μ))) :
    ∃ l : Module.Dual ℂ F, ∃ y ∈ generalizedEigenspace (tensorLieAction d D)
      (highestWeightParameterCharacter hC (Λ + μ)), q (slice l y) ≠ 0 := by
  classical
  obtain ⟨z, hz', hzi⟩ := exists_tensorCentralSeparator B hC hY d D Λ hscalar b η hb hfin
    (highestWeightParameterCharacter hC (Λ + μ))
  obtain ⟨i, rfl, hi⟩ := hμ
  refine exists_slice d D B hC hX hY Λ (η i) hΛ q hne hp hc (b.coord i) ?_ ?_
    (coord_cartan b η hb i) _ hs z hz' hzi
  · intro hn
    have := DFunLike.congr_fun hn (b i)
    simp [Module.Basis.coord_apply] at this
  · intro x hx f
    exact kill_lower b η hb i f (fun j _ => hi j) x hx

end Langlands.RealReductive.MirrorTensor
