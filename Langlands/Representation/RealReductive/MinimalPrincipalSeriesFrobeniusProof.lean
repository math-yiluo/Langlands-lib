import Langlands.Representation.RealReductive.MinimalPrincipalSeriesFrobeniusStatement
import Langlands.Representation.RealReductive.InductionContinuousVectors
import Langlands.Representation.RealReductive.MinimalIwasawaCurve
import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.ProductExpChart

/-!
# Frobenius reciprocity for a minimal principal series: proof

This module proves `MinimalPrincipalSeriesFrobeniusStatement` as
`minimalPrincipalSeriesFrobenius`. For a `(𝔤_ℂ, K)`-module `X` and a linear map `S : X → σ`
that kills `𝔫 X`, intertwines `M ∩ K` with `σ` and on which `H ∈ 𝔞` acts by `(ν + ρ)(H)`:

* `ParabolicPair.frobeniusFunction X S x` is the continuous function `k ↦ S(k⁻¹ x)` on `K`;
  it is covariant for `M ∩ K` (`ParabolicPair.isCompactCovariant_frobeniusFunction`), so its
  class in `L²(K, σ)` is a vector `ParabolicPair.frobeniusVector X S ν hM x` of the induced
  representation;
* `ParabolicPair.hasDerivAt_compactExtension_frobeniusFunction`: for the extension `F_x` of this
  function to `G`, `t ↦ F_x(exp(t Y)⁻¹ h)` has derivative `F_{Y x}(h)` at `t = 0`. For `h ∈ K`
  this is computed along the Iwasawa factorization `κ(t) exp(H(t)) η(t)` of `exp(t W)`,
  `W = -Ad(h⁻¹) Y` (`ParabolicPair.exists_iwasawaCurve`): the hypotheses on `S` turn the
  `𝔨`-, `𝔞`- and `𝔫`-components of `W` into the action of `Y` on `x`. A general `h` is the
  product of `h' ∈ K` and an element of `M A N`, which acts linearly on the values;
* `ParabolicPair.normalizedInductionRep_frobeniusVector` and
  `ParabolicPair.hasLieDerivativeFrechet_frobeniusVector`: the Frobenius map intertwines the
  actions of `K` and of `𝔤`. The theorem then follows: the image of `X` consists of smooth
  `K`-finite vectors, and the map extends complex-linearly from `1 ⊗ Y` to `𝔤_ℂ`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Topology Filter Set
open scoped TensorProduct

universe u v w w'

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- A curve in a finite-dimensional complex normed space has derivative `f'` at `t` when all of
its linear coordinates have the corresponding derivatives. -/
theorem hasDerivAt_of_forall_linearMap_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : ∀ ℓ : E →ₗ[ℂ] ℂ, HasDerivAt (fun s => ℓ (f s)) (ℓ f') t) : HasDerivAt f f' t := by
  let b := Module.finBasis ℂ E
  let L : (Fin (Module.finrank ℂ E) → ℂ) →L[ℝ] E :=
    (b.equivFunL.symm : (Fin (Module.finrank ℂ E) → ℂ) →L[ℂ] E).restrictScalars ℝ
  have hL : ∀ e : E, L (fun i => b.coord i e) = e := fun e => b.equivFunL.symm_apply_apply e
  have h := L.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mpr fun i => hf (b.coord i) : HasDerivAt (fun s i => b.coord i (f s))
      (fun i => b.coord i f') t)
  rw [hL] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => (hL (f s)).symm)

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
  {σ : HilbertRepresentation.{v, w'} P.zeroLeviSubgroup} [FiniteDimensional ℂ σ.Space]
  (X : GKModule.{u, v, w} R) (S : X.Space →ₗ[ℂ] σ.Space)

/-- The compact picture `k ↦ S(k⁻¹ x)` of the vector attached to `x` by Frobenius
reciprocity. -/
def frobeniusFunction : X.Space →ₗ[ℂ] C(R.maximalCompact, σ.Space) where
  toFun x :=
    { toFun := fun k => S (X.compactAction k⁻¹ x)
      continuous_toFun := by
        let b := Module.finBasis ℂ σ.Space
        have h : (fun k : R.maximalCompact => S (X.compactAction k⁻¹ x)) =
            fun k => b.equivFunL.symm (fun i => b.coord i (S (X.compactAction k⁻¹ x))) :=
          funext fun k => (b.equivFunL.symm_apply_apply _).symm
        rw [h]
        exact b.equivFunL.symm.continuous.comp (continuous_pi fun i =>
          (X.compatible.2.1 x ((b.coord i).comp S)).comp continuous_inv) }
  map_add' x y := ContinuousMap.ext fun k => by simp
  map_smul' c x := ContinuousMap.ext fun k => by simp

theorem frobeniusFunction_apply (x : X.Space) (k : R.maximalCompact) :
    frobeniusFunction X S x k = S (X.compactAction k⁻¹ x) :=
  rfl

variable {X S}

/-- `k ↦ S(k⁻¹ x)` is covariant for `K ∩ M`, since `S` intertwines `K ∩ M` with `σ`. -/
theorem isCompactCovariant_frobeniusFunction
    (hM : ∀ (m : P.zeroLeviSubgroup) (hm : (m : G) ∈ R.maximalCompact) (x : X.Space),
      S (X.compactAction ⟨m, hm⟩ x) = σ.action m (S x)) (x : X.Space) :
    P.IsCompactCovariant σ (frobeniusFunction X S x) := by
  intro k m hk hm
  show S (X.compactAction (k * ⟨m, hk⟩)⁻¹ x) = σ.action ⟨m, hm⟩⁻¹ (S (X.compactAction k⁻¹ x))
  rw [mul_inv_rev, map_mul, Module.End.mul_apply]
  exact hM ⟨m, hm⟩⁻¹ (R.maximalCompact.inv_mem hk) (X.compactAction k⁻¹ x)

/-- The derivative of `t ↦ F_x(exp(t Y)⁻¹ k)` at `t = 0`, for `k ∈ K`, computed through the
Iwasawa curve of `-Ad(k⁻¹) Y`. -/
theorem hasDerivAt_compactExtension_frobeniusFunction_compact (hP : P.IsMinimal)
    (ν : P.ComplexDual)
    (hN : ∀ Y : R.lieAlgebra, (Y : 𝔸) ∈ P.nilradical →
      ∀ x, S (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Y) x) = 0)
    (hM : ∀ (m : P.zeroLeviSubgroup) (hm : (m : G) ∈ R.maximalCompact) (x : X.Space),
      S (X.compactAction ⟨m, hm⟩ x) = σ.action m (S x))
    (hA : ∀ (H : P.splitPart) (x : X.Space),
      S (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra)) x) =
        (ν H + (P.rho H : ℂ)) • S x)
    (Y : R.lieAlgebra) (x : X.Space) (k : R.maximalCompact) :
    HasDerivAt (fun t : ℝ => P.compactExtension σ ν (frobeniusFunction X S x)
        ((R.exp (t • Y))⁻¹ * k))
      (frobeniusFunction X S (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Y) x) k) 0 := by
  have hψ := isCompactCovariant_frobeniusFunction hM x
  set W : R.lieAlgebra := R.adjoint ((k : G)⁻¹) (-Y) with hWdef
  have hexp : ∀ t : ℝ, (R.exp (t • Y))⁻¹ * k = k * R.exp (t • W) := by
    intro t
    have h1 : R.exp (t • W) = (k : G)⁻¹ * (R.exp (t • Y))⁻¹ * k := by
      rw [hWdef, ← map_smul, R.exp_adjoint_eq, smul_neg, R.exp_neg, inv_inv]
    rw [h1]
    group
  obtain ⟨Z, H, N, hZ, hNn, hW, κ, Ht, η, hκ, hH0, hHd, hη, hev⟩ := P.exists_iwasawaCurve hP W
  set y := X.compactAction k⁻¹ x with hy
  set l : P.splitPart →ₗ[ℝ] ℂ :=
    (show P.splitPart →ₗ[ℝ] ℂ from ν) + (Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ).comp P.rho with hl
  have hlv : ∀ H' : P.splitPart, l H' = ν H' + (P.rho H' : ℂ) := fun H' => rfl
  -- the function near `0`
  have hfun : (fun t : ℝ => P.compactExtension σ ν (frobeniusFunction X S x)
        ((R.exp (t • Y))⁻¹ * k)) =ᶠ[𝓝 0]
      fun t => Complex.exp (-l (Ht t)) • S (X.compactAction (κ t)⁻¹ y) := by
    filter_upwards [hev] with t ht
    have hmem := P.mul_exp_mul_mem_inducingSubgroup P.zeroLeviSubgroup.one_mem (Ht t) (hη t)
    have hks : ((k * κ t : R.maximalCompact) : G) * (⟨_, hmem⟩ : P.inducingSubgroup) =
        (R.exp (t • Y))⁻¹ * k := by
      rw [hexp, ht]
      simp only [Subgroup.coe_mul, one_mul, mul_assoc]
    rw [compactExtension_eq hψ hks, P.inducingRep_inv_mul_exp_mul σ ν P.zeroLeviSubgroup.one_mem (Ht t) (hη t),
      hlv]
    have h1 : (⟨1, P.zeroLeviSubgroup.one_mem⟩ : P.zeroLeviSubgroup)⁻¹ = 1 := by
      rw [inv_eq_one]
      rfl
    rw [h1, map_one, smul_apply]
    congr 1
    show S (X.compactAction (k * κ t)⁻¹ x) = S (X.compactAction (κ t)⁻¹ y)
    rw [mul_inv_rev, map_mul, Module.End.mul_apply]
  -- derivative of the scalar factor
  have hc : HasDerivAt (fun t => Complex.exp (-l (Ht t))) (-l H) 0 := by
    have h := (hHd l).neg.cexp
    simp only [Pi.neg_apply, hH0, map_zero, neg_zero, Complex.exp_zero, one_mul] at h
    exact h
  -- derivative of the vector factor
  have hκ0 : (κ 0)⁻¹ = 1 := hκ.1
  have hf : HasDerivAt (fun t => S (X.compactAction (κ t)⁻¹ y))
      (S (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (-Z)) y)) 0 :=
    hasDerivAt_of_forall_linearMap_comp fun ℓ =>
      X.compatible.2.2.1 (fun t => (κ t)⁻¹) _ hκ y (ℓ.comp S)
  have hprod := hc.smul hf
  rw [hκ0, map_one, Module.End.one_apply, hH0, map_zero, neg_zero, Complex.exp_zero,
    one_smul] at hprod
  refine (hprod.congr_of_eventuallyEq hfun).congr_deriv ?_
  -- identification of the derivative
  have hAd : R.maximalCompactAdjoint k⁻¹ Y = -W := by
    rw [hWdef, map_neg, neg_neg]
    exact Subtype.ext rfl
  have hWsum : W = Z + ⟨(H : 𝔸), P.splitPart_le H.2⟩ + N := Subtype.ext hW
  have hcomm := X.compatible.2.2.2 k⁻¹ ((1 : ℂ) ⊗ₜ[ℝ] Y) x
  rw [RealReductiveGroup.harishChandraPair_ad, RealReductiveGroup.pairAdjoint_tmul, hAd,
    hWsum] at hcomm
  rw [frobeniusFunction_apply, hcomm, ← hy]
  simp only [TensorProduct.tmul_neg, TensorProduct.tmul_add, map_neg, map_add,
    LinearMap.neg_apply, LinearMap.add_apply, hA, hN N hNn, add_zero, hlv]
  rw [neg_smul]
  abel

/-- The derivative of `t ↦ F_x(exp(t Y)⁻¹ h)` at `t = 0` is `F_{Y x}(h)`, for every `h ∈ G`:
reduction to `h ∈ K` through `h = k s` with `s ∈ Z_G(A) N`. -/
theorem hasDerivAt_compactExtension_frobeniusFunction (hP : P.IsMinimal) (ν : P.ComplexDual)
    (hN : ∀ Y : R.lieAlgebra, (Y : 𝔸) ∈ P.nilradical →
      ∀ x, S (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Y) x) = 0)
    (hM : ∀ (m : P.zeroLeviSubgroup) (hm : (m : G) ∈ R.maximalCompact) (x : X.Space),
      S (X.compactAction ⟨m, hm⟩ x) = σ.action m (S x))
    (hA : ∀ (H : P.splitPart) (x : X.Space),
      S (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra)) x) =
        (ν H + (P.rho H : ℂ)) • S x)
    (Y : R.lieAlgebra) (x : X.Space) (h : G) :
    HasDerivAt (fun t : ℝ => P.compactExtension σ ν (frobeniusFunction X S x)
        ((R.exp (t • Y))⁻¹ * h))
      (P.compactExtension σ ν (frobeniusFunction X S (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Y) x)) h) 0 := by
  have hψ := isCompactCovariant_frobeniusFunction hM x
  have hφ := isCompactCovariant_frobeniusFunction hM (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Y) x)
  have hkh : (P.compactPart h : G) * P.inducingPart h = h := P.compactPart_mul_inducingPart h
  have e : ∀ t : ℝ, P.compactExtension σ ν (frobeniusFunction X S x) ((R.exp (t • Y))⁻¹ * h) =
      P.inducingRep σ ν (P.inducingPart h)⁻¹ (P.compactExtension σ ν (frobeniusFunction X S x)
        ((R.exp (t • Y))⁻¹ * P.compactPart h)) := by
    intro t
    rw [← compactExtension_mul hψ, mul_assoc, hkh]
  rw [compactExtension_eq hφ hkh]
  refine HasDerivAt.congr_of_eventuallyEq ?_ (Eventually.of_forall e)
  exact ((P.inducingRep σ ν (P.inducingPart h)⁻¹).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    0 (hasDerivAt_compactExtension_frobeniusFunction_compact hP ν hN hM hA Y x _)

/-- Translation by `k ∈ K` of the compact picture of `x` is the compact picture of `k x`. -/
theorem compactTranslate_frobeniusFunction (ν : P.ComplexDual)
    (hM : ∀ (m : P.zeroLeviSubgroup) (hm : (m : G) ∈ R.maximalCompact) (x : X.Space),
      S (X.compactAction ⟨m, hm⟩ x) = σ.action m (S x))
    (k : R.maximalCompact) (x : X.Space) :
    P.compactTranslate ν (k : G) (isCompactCovariant_frobeniusFunction hM x) =
      frobeniusFunction X S (X.compactAction k x) := by
  ext k'
  rw [compactTranslate_apply_compact, frobeniusFunction_apply, frobeniusFunction_apply, mul_inv_rev,
    inv_inv, map_mul, Module.End.mul_apply]

variable (X S) in
/-- The Frobenius map `x ↦ T x`, with `T x` the class in `L²(K, σ)` of `k ↦ S(k⁻¹ x)`, a vector
of the normalized induced representation. -/
def frobeniusVector (ν : P.ComplexDual)
    (hM : ∀ (m : P.zeroLeviSubgroup) (hm : (m : G) ∈ R.maximalCompact) (x : X.Space),
      S (X.compactAction ⟨m, hm⟩ x) = σ.action m (S x)) :
    X.Space →ₗ[ℂ] P.normalizedInductionSpace σ ν :=
  LinearMap.codRestrict (P.normalizedInductionSpace σ ν)
    ((ContinuousMap.toLp 2 R.maximalCompactHaar ℂ :
      C(R.maximalCompact, σ.Space) →L[ℂ] Lp σ.Space 2 R.maximalCompactHaar).toLinearMap ∘ₗ
        frobeniusFunction X S)
    fun x => P.toLp_mem_normalizedInductionSpace σ ν (isCompactCovariant_frobeniusFunction hM x)

theorem frobeniusVector_apply (ν : P.ComplexDual)
    (hM : ∀ (m : P.zeroLeviSubgroup) (hm : (m : G) ∈ R.maximalCompact) (x : X.Space),
      S (X.compactAction ⟨m, hm⟩ x) = σ.action m (S x)) (x : X.Space) :
    frobeniusVector X S ν hM x =
      P.compactPictureVector ν (isCompactCovariant_frobeniusFunction hM x) :=
  rfl

/-- `T` intertwines the actions of `K`. -/
theorem normalizedInductionRep_frobeniusVector (ν : P.ComplexDual)
    (hM : ∀ (m : P.zeroLeviSubgroup) (hm : (m : G) ∈ R.maximalCompact) (x : X.Space),
      S (X.compactAction ⟨m, hm⟩ x) = σ.action m (S x)) (k : R.maximalCompact) (x : X.Space) :
    P.normalizedInductionRep σ ν (k : G) (frobeniusVector X S ν hM x) =
      frobeniusVector X S ν hM (X.compactAction k x) := by
  rw [frobeniusVector_apply, normalizedInductionRep_compactPictureVector, frobeniusVector_apply]
  exact compactPictureVector_congr (compactTranslate_frobeniusFunction ν hM k x) _ _

/-- `T` intertwines the derivative along `Y ∈ 𝔤` with the action of `1 ⊗ Y`. -/
theorem hasLieDerivativeFrechet_frobeniusVector (hP : P.IsMinimal) (ν : P.ComplexDual)
    (hN : ∀ Y : R.lieAlgebra, (Y : 𝔸) ∈ P.nilradical →
      ∀ x, S (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Y) x) = 0)
    (hM : ∀ (m : P.zeroLeviSubgroup) (hm : (m : G) ∈ R.maximalCompact) (x : X.Space),
      S (X.compactAction ⟨m, hm⟩ x) = σ.action m (S x))
    (hA : ∀ (H : P.splitPart) (x : X.Space),
      S (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra)) x) =
        (ν H + (P.rho H : ℂ)) • S x)
    (Y : R.lieAlgebra) (x : X.Space) :
    HasLieDerivativeFrechet R (P.normalizedInduction σ ν).toFrechet Y
      (frobeniusVector X S ν hM x) (frobeniusVector X S ν hM (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Y) x)) :=
  hasLieDerivativeFrechet_compactPictureVector Y (isCompactCovariant_frobeniusFunction hM x)
    (isCompactCovariant_frobeniusFunction hM _)
    (hasDerivAt_compactExtension_frobeniusFunction hP ν hN hM hA Y x)

end ParabolicPair

/-- **Frobenius reciprocity for a minimal principal series**: the map `x ↦ (k ↦ S(k⁻¹ x))`
is an intertwiner into the Harish-Chandra module of the principal series. -/
theorem minimalPrincipalSeriesFrobenius :
    MinimalPrincipalSeriesFrobeniusStatement.{u, v, w, w'} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P hP d X S hN hM hA W
  have := d.finiteDimensional
  let π := d.frechetRepresentation
  let T₀ : X.Space →ₗ[ℂ] π.Space := ParabolicPair.frobeniusVector X S d.exponent hM
  have hK : ∀ (k : R.maximalCompact) (x : X.Space),
      π.action (k : G) (T₀ x) = T₀ (X.compactAction k x) :=
    fun k x => ParabolicPair.normalizedInductionRep_frobeniusVector d.exponent hM k x
  have hL : ∀ (Y : R.lieAlgebra) (x : X.Space),
      HasLieDerivativeFrechet R π Y (T₀ x) (T₀ (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Y) x)) :=
    fun Y x => ParabolicPair.hasLieDerivativeFrechet_frobeniusVector hP d.exponent hN hM hA Y x
  have hsmooth : LinearMap.range T₀ ≤ smoothVectorsFrechet R π := by
    refine le_smoothVectorsFrechet _ ?_
    rintro _ ⟨x, rfl⟩ Y
    exact ⟨_, ⟨_, rfl⟩, hL Y x⟩
  have hfin : ∀ x : X.Space,
      T₀ x ∈ Langlands.Archimedean.kFiniteVectors π.linearRepresentation R.maximalCompact := by
    intro x
    rw [Langlands.Archimedean.mem_kFiniteVectors_iff]
    have : Module.Finite ℂ
        (Submodule.span ℂ (Set.range fun k : R.maximalCompact => X.compactAction k x)) :=
      X.compatible.1 x
    have hfun : (fun k : R.maximalCompact => π.linearRepresentation (k : G) (T₀ x)) =
        T₀ ∘ fun k : R.maximalCompact => X.compactAction k x :=
      funext fun k => hK k x
    rw [hfun, Set.range_comp, Submodule.span_image]
    infer_instance
  let T : X.Space →ₗ[ℂ] W.toGKModule.Space :=
    LinearMap.codRestrict (harishChandraSpace R π) T₀ fun x => ⟨hfin x, hsmooth ⟨x, rfl⟩⟩
  refine ⟨T, ⟨fun k x => ?_, fun Z x => ?_⟩, fun x => ?_⟩
  · apply Subtype.ext
    show T₀ (X.compactAction k x) =
      ((W.compactAction k (T x) : harishChandraSpace R π) : π.Space)
    rw [W.isHarishChandraModule.1 k (T x)]
    exact (hK k x).symm
  · induction Z using TensorProduct.inductionOn with
    | tmul z Y =>
      have hz : z ⊗ₜ[ℝ] Y = z • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hz, map_smul, LinearMap.smul_apply, map_smul, map_smul, LinearMap.smul_apply]
      congr 1
      apply Subtype.ext
      show T₀ (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Y) x) =
        ((W.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Y) (T x) : harishChandraSpace R π) : π.Space)
      rw [W.isHarishChandraModule.2.1 Y (T x)]
      exact ((hL Y x).lieDerivativeFrechet_eq).symm
    | add Z₁ Z₂ h₁ h₂ =>
      rw [map_add, LinearMap.add_apply, map_add, h₁, h₂, map_add, LinearMap.add_apply]
  · exact ParabolicPair.coeFn_compactPictureVector
      (ParabolicPair.isCompactCovariant_frobeniusFunction hM x)

end Langlands.RealReductive
