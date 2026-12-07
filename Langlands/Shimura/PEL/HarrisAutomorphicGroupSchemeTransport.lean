import Langlands.Shimura.Unitary.SimilitudeGroupSchemeAutomorphic
import Langlands.Shimura.Unitary.SimilitudeAutomorphicIrreducibleComponent
import Langlands.Shimura.Unitary.SimilitudeAutomorphicGKModule
import Langlands.Shimura.PEL.HarrisKottwitzIntegratedAction
import Langlands.Shimura.PEL.HarrisInfinitesimalEquivalence
import Langlands.Shimura.PEL.HarrisFullGroupMaximalCompact
import Langlands.Shimura.Unitary.HarrisUnitaryMaximalCompact
import Langlands.Automorphic.CuspidalArchimedeanPlaceComponent

/-! # Automorphic forms on `GG` as functions on the adelic points of the group scheme -/

noncomputable section

open scoped Topology CategoryTheory.MonObj
open NumberField CategoryTheory AlgebraicGeometry

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Global Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- An automorphic form on `GG(ℝ) × GG(𝔸_f)` is continuous: it is locally constant in the
finite adelic variable and smooth in the real variable. -/
theorem continuous_automorphicForm (φ : D.automorphicForms C) :
    Continuous (φ : D.AdelicPoints → ℂ) := by
  have : Module.Finite ℚ A := D.finite_rat
  obtain ⟨hs, -, ⟨L, hL⟩, -, -⟩ := (D.mem_automorphicForms_iff C φ).mp φ.2
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hslice : Continuous fun x => (φ : D.AdelicPoints → ℂ) (x, p.2) :=
    KottwitzReal.continuous_of_isSmoothReal D.rationalInvolution (hs p.2)
  have hU : {q : D.AdelicPoints | p.2⁻¹ * q.2 ∈ L.subgroup} ∈ 𝓝 p := by
    refine (L.openSubgroup.isOpen.preimage ((continuous_const.mul continuous_snd))).mem_nhds ?_
    change p.2⁻¹ * p.2 ∈ L.subgroup
    rw [inv_mul_cancel]
    exact L.subgroup.one_mem
  refine ((hslice.comp continuous_fst).continuousAt).congr ?_
  filter_upwards [hU] with q hq
  have h := hL _ hq (q.1, p.2)
  simp only [mul_inv_cancel_left] at h
  exact h.symm

/-- Left invariance under the rational points transports from `GG(ℚ)`. -/
theorem isLeftInvariantUnder_automorphicForm (φ : D.automorphicForms C) :
    IsLeftInvariantUnder ℚ D.rationalGroupScheme
      (AdelicGroupPoints.rationalSubgroup ℚ D.rationalGroupScheme)
      fun g => (φ : D.AdelicPoints → ℂ) (D.adelicPointsContinuousEquiv g) := by
  rintro _ ⟨δ, rfl⟩ g
  obtain ⟨-, ha, -⟩ := (D.mem_automorphicForms_iff C φ).mp φ.2
  dsimp only
  rw [_root_.map_mul, adelicPointsContinuousEquiv_rational]
  exact ha _ _

/-- The infinite slices of the transported function are the real slices of the form. -/
theorem functionInfiniteSlice_automorphicForm (φ : D.automorphicForms C)
    (b : FiniteAdelicGroupPoints ℚ D.rationalGroupScheme) :
    functionInfiniteSlice ℚ D.rationalGroupScheme
        (fun g => (φ : D.AdelicPoints → ℂ) (D.adelicPointsContinuousEquiv g)) b =
      fun a => (φ : D.AdelicPoints → ℂ)
        (D.infiniteAdelicPointsContinuousEquiv a, D.finiteAdelicPointsContinuousEquiv b) := by
  funext a
  change (φ : D.AdelicPoints → ℂ) (D.adelicPointsContinuousEquiv (AdelicGroupPoints.pair ℚ _ a b)) = _
  rw [adelicPointsContinuousEquiv_pair]

/-- The finite level of an automorphic form transports to the group scheme. -/
theorem automorphicForm_mul_ofFinite (φ : D.automorphicForms C)
    (J : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints)
    (hJ : ∀ g ∈ J.subgroup, D.automorphicFiniteAction C g φ = φ)
    (b : FiniteAdelicGroupPoints ℚ D.rationalGroupScheme)
    (hb : D.finiteAdelicPointsContinuousEquiv b ∈ J.subgroup)
    (g : AdelicGroupPoints ℚ D.rationalGroupScheme) :
    (φ : D.AdelicPoints → ℂ) (D.adelicPointsContinuousEquiv (g * AdelicGroupPoints.ofFinite ℚ _ b)) =
      (φ : D.AdelicPoints → ℂ) (D.adelicPointsContinuousEquiv g) := by
  rw [_root_.map_mul, adelicPointsContinuousEquiv_ofFinite]
  have h := congrArg (fun ψ : D.automorphicForms C => (ψ : D.AdelicPoints → ℂ)
    (D.adelicPointsContinuousEquiv g)) (hJ _ hb)
  simp only [automorphicFiniteAction_apply_coe] at h
  refine Eq.trans (congrArg (φ : D.AdelicPoints → ℂ) ?_) h
  exact Prod.ext (mul_one _) rfl

/-! ### Central characters -/

section CenterCharacter

variable {D C}

/-- If a nonzero automorphic form is an eigenvector of every element `z` of the centre of
`U(𝔤_ℂ)` with eigenvalue `c z`, then `c` is a character of the centre. -/
def envelopingCenterCharacter (c : D.EnvelopingCenter → ℂ) {φ : D.automorphicForms C}
    (hφ : φ ≠ 0)
    (hc : ∀ z : D.EnvelopingCenter,
      UniversalEnvelopingAlgebra.lift ℂ (D.automorphicLie C) z φ = c z • φ) :
    D.EnvelopingCenter →ₐ[ℂ] ℂ where
  toFun := c
  map_one' := by
    apply smul_left_injective ℂ hφ
    change c 1 • φ = (1 : ℂ) • φ
    rw [← hc, one_smul, OneMemClass.coe_one, _root_.map_one, Module.End.one_apply]
  map_mul' z w := by
    apply smul_left_injective ℂ hφ
    change c (z * w) • φ = (c z * c w) • φ
    rw [← hc, MulMemClass.coe_mul, _root_.map_mul, Module.End.mul_apply, hc, map_smul, hc,
      smul_smul, mul_comm]
  map_zero' := by
    apply smul_left_injective ℂ hφ
    change c 0 • φ = (0 : ℂ) • φ
    rw [← hc, zero_smul, ZeroMemClass.coe_zero, _root_.map_zero, LinearMap.zero_apply]
  map_add' z w := by
    apply smul_left_injective ℂ hφ
    change c (z + w) • φ = (c z + c w) • φ
    rw [← hc, AddMemClass.coe_add, _root_.map_add, LinearMap.add_apply, hc, hc, add_smul]
  commutes' r := by
    apply smul_left_injective ℂ hφ
    change c (algebraMap ℂ D.EnvelopingCenter r) • φ = r • φ
    rw [← hc, Subalgebra.coe_algebraMap, AlgHom.commutes, Module.algebraMap_end_apply]

@[simp] theorem envelopingCenterCharacter_apply (c : D.EnvelopingCenter → ℂ)
    {φ : D.automorphicForms C} (hφ : φ ≠ 0)
    (hc : ∀ z : D.EnvelopingCenter,
      UniversalEnvelopingAlgebra.lift ℂ (D.automorphicLie C) z φ = c z • φ)
    (z : D.EnvelopingCenter) : envelopingCenterCharacter c hφ hc z = c z :=
  rfl

end CenterCharacter

/-- The kernel of a character of a commutative `ℂ`-algebra has codimension at most one. -/
theorem finite_quotient_ker_algHom {R : Type*} [CommRing R] [Algebra ℂ R] (χ : R →ₐ[ℂ] ℂ) :
    Module.Finite ℂ (R ⧸ (RingHom.ker χ).restrictScalars ℂ) := by
  have h : (RingHom.ker χ).restrictScalars ℂ = LinearMap.ker χ.toLinearMap := by
    ext r
    rfl
  rw [h]
  exact Module.Finite.equiv (LinearMap.quotKerEquivRange χ.toLinearMap).symm

section Center

variable [IsScalarTower ℚ K A] {d : ℕ}
  (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
  (hcalc : AdelicDifferentialCommutator ℚ D.rationalGroupScheme hsmooth)

/-- **The infinitesimal character transports.** If every `z` in the centre of `U(𝔤_ℂ)` acts
on the automorphic form `φ` by the character `χ`, then the kernel of `χ`, transported to the
centre of the adelic enveloping algebra, annihilates every infinite slice of the transported
function. -/
theorem plotSmoothCenterAction_automorphicForm (φ : D.automorphicForms C)
    (χ : D.EnvelopingCenter →ₐ[ℂ] ℂ)
    (hχ : ∀ z : D.EnvelopingCenter,
      UniversalEnvelopingAlgebra.lift ℂ (D.automorphicLie C) z φ = χ z • φ)
    (z : AdelicEnvelopingCenter ℚ D.rationalGroupScheme hsmooth)
    (hz : z ∈ RingHom.ker (χ.comp (D.centerEquiv C hsmooth).symm.toAlgHom))
    (b : FiniteAdelicGroupPoints ℚ D.rationalGroupScheme)
    (hf : functionInfiniteSlice ℚ D.rationalGroupScheme
      (fun g => (φ : D.AdelicPoints → ℂ) (D.adelicPointsContinuousEquiv g)) b ∈
        InfinitePlotSmoothFunctions ℚ D.rationalGroupScheme) :
    InfiniteAdelicGroupPoints.plotSmoothCenterAction ℚ D.rationalGroupScheme hsmooth hcalc z
      ⟨_, hf⟩ = 0 := by
  have hslice : (⟨_, hf⟩ : InfinitePlotSmoothFunctions ℚ D.rationalGroupScheme) =
      D.adelicSlice hsmooth (D.finiteAdelicPointsContinuousEquiv b) (D.automorphicToSmooth C φ) :=
    Subtype.ext (D.functionInfiniteSlice_automorphicForm C φ b)
  let w := (D.centerEquiv C hsmooth).symm z
  have hw : χ w = 0 := hz
  have hzero : D.centerAction C w (D.automorphicToSmooth C φ) = 0 := by
    have h := Langlands.Archimedean.lift_apply_of_intertwines (D.automorphicLie C) (D.smoothLie C)
      (D.automorphicToSmooth C) (fun _ _ => rfl) (w : D.EnvelopingAlgebra) φ
    change UniversalEnvelopingAlgebra.lift ℂ (D.smoothLie C) (w : D.EnvelopingAlgebra)
      (D.automorphicToSmooth C φ) = 0
    rw [← h, hχ, hw, zero_smul, _root_.map_zero]
  rw [hslice, ← (D.centerEquiv C hsmooth).apply_symm_apply z, ← adelicSlice_centerAction, hzero,
    _root_.map_zero]

end Center

/-! ### `K_∞`-types -/

section KTypes

variable {D C}

open Langlands.Automorphic.PlaceComponent Matrix

/-- A matrix representation of `K_∞`, extended by zero to `GG(ℝ)`. -/
def extendedMatrixRepresentation {d : ℕ}
    (τ : D.archimedeanCentralizer C →* Matrix (Fin d) (Fin d) ℂ)
    (g : D.rationalInvolution.Points ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  open Classical in if h : g ∈ D.archimedeanCentralizer C then τ ⟨g, h⟩ else 0

/-- The linear map sending a pair of linear forms `(ℓ₁, ℓ₂)` on matrices to the function on a
subgroup `H` of the archimedean adelic points equal to `ℓ₁ ∘ τ` on the part of `H` in `K_∞` and to
`ℓ₂ ∘ τ` translated by `a` on its complement. -/
def matrixCoefficientMap {d : ℕ} (τ : D.archimedeanCentralizer C →* Matrix (Fin d) (Fin d) ℂ)
    (H : Subgroup (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme))
    (a : D.rationalInvolution.Points ℝ) :
    ((Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ) × (Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ)) →ₗ[ℂ] (H → ℂ) :=
  open Classical in
  { toFun := fun ℓ k =>
      if D.infiniteAdelicPointsContinuousEquiv k.val ∈ D.archimedeanCentralizer C
        then ℓ.1 (extendedMatrixRepresentation τ (D.infiniteAdelicPointsContinuousEquiv k.val))
        else ℓ.2 (extendedMatrixRepresentation τ (a⁻¹ * D.infiniteAdelicPointsContinuousEquiv k.val))
    map_add' := fun ℓ ℓ' => by
      funext k
      simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, Pi.add_apply]
      split_ifs <;> rfl
    map_smul' := fun r ℓ => by
      funext k
      simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, Pi.smul_apply,
        RingHom.id_apply]
      split_ifs <;> rfl }

/-- The finite-dimensional space of functions on a subgroup `H` of the archimedean adelic points
built from matrix coefficients of `τ` on the part of `H` in `K_∞` and of `τ` translated by `a`
on its complement. -/
def matrixCoefficientSpace {d : ℕ} (τ : D.archimedeanCentralizer C →* Matrix (Fin d) (Fin d) ℂ)
    (H : Subgroup (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme))
    (a : D.rationalInvolution.Points ℝ) : Submodule ℂ (H → ℂ) :=
  LinearMap.range (matrixCoefficientMap τ H a)

instance finiteDimensional_matrixCoefficientSpace {d : ℕ}
    (τ : D.archimedeanCentralizer C →* Matrix (Fin d) (Fin d) ℂ)
    (H : Subgroup (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme))
    (a : D.rationalInvolution.Points ℝ) :
    FiniteDimensional ℂ (matrixCoefficientSpace τ H a) := by
  unfold matrixCoefficientSpace
  infer_instance

/-- **`K_∞`-types.** Let `T` be a `K_∞`-intertwiner from `τ` to the automorphic forms and `H` a
subgroup of the archimedean adelic points such that every element of `H` outside `K_∞` lies in
`a K_∞`. The right `H`-translates of the transported form `T x` are matrix coefficients. -/
theorem mem_matrixCoefficientSpace {d : ℕ}
    (τ : D.archimedeanCentralizer C →* Matrix (Fin d) (Fin d) ℂ)
    (H : Subgroup (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme))
    (a : D.rationalInvolution.Points ℝ)
    (ha : ∀ k ∈ H, D.infiniteAdelicPointsContinuousEquiv k ∉ D.archimedeanCentralizer C →
      a⁻¹ * D.infiniteAdelicPointsContinuousEquiv k ∈ D.archimedeanCentralizer C)
    {W : Submodule ℂ (D.automorphicForms C)}
    (T : (Fin d → ℂ) →ₗ[ℂ] D.automorphicForms C) (hT : T ∈ intertwiners (D.automorphicKAction C) W d τ)
    (x : Fin d → ℂ) (g : AdelicGroupPoints ℚ D.rationalGroupScheme) :
    (fun k : H => ((T x : D.automorphicForms C) : D.AdelicPoints → ℂ)
      (D.adelicPointsContinuousEquiv (g * AdelicGroupPoints.ofInfinite ℚ _ k.val))) ∈
        matrixCoefficientSpace τ H a := by
  classical
  let p := D.adelicPointsContinuousEquiv g
  let ℓ (q : D.AdelicPoints) : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => ((T (M *ᵥ x) : D.automorphicForms C) : D.AdelicPoints → ℂ) q
      map_add' := fun M M' => by
        simp only [Matrix.add_mulVec, _root_.map_add, Submodule.coe_add, Pi.add_apply]
      map_smul' := fun r M => by
        simp only [Matrix.smul_mulVec, _root_.map_smul, Submodule.coe_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply] }
  refine LinearMap.mem_range.mpr ⟨(ℓ p, ℓ (p.1 * a, p.2)), ?_⟩
  funext k
  have hmul : D.adelicPointsContinuousEquiv (g * AdelicGroupPoints.ofInfinite ℚ _ k.val) =
      (p.1 * D.infiniteAdelicPointsContinuousEquiv k.val, p.2) := by
    rw [_root_.map_mul, adelicPointsContinuousEquiv_ofInfinite]
    exact Prod.ext rfl (mul_one _)
  have hκ (m : D.archimedeanCentralizer C) (q : D.AdelicPoints) :
      ((T x : D.automorphicForms C) : D.AdelicPoints → ℂ) (q.1 * m, q.2) = ℓ q (τ m) := by
    change _ = ((T (τ m *ᵥ x) : D.automorphicForms C) : D.AdelicPoints → ℂ) q
    rw [hT.2 m x, automorphicKAction_apply_coe]
  change (if _ then _ else _) = _
  rw [hmul]
  split_ifs with h
  · simp only [extendedMatrixRepresentation, h, ↓reduceDIte]
    exact (hκ ⟨_, h⟩ p).symm
  · have h' := ha k.val k.2 h
    simp only [extendedMatrixRepresentation, h', ↓reduceDIte]
    rw [← hκ ⟨_, h'⟩ (p.1 * a, p.2)]
    simp only [mul_assoc, mul_inv_cancel_left]

omit [IsScalarTower E K A] in
/-- The multiplier of an element of a compact subgroup of `GG(ℝ)` is `1` or `-1`. -/
theorem multiplier_eq_one_or_neg_one_of_isCompact (L : Subgroup (D.rationalInvolution.Points ℝ))
    (hL : IsCompact (L : Set (D.rationalInvolution.Points ℝ))) {g : D.rationalInvolution.Points ℝ}
    (hg : g ∈ L) :
    KottwitzReal.multiplier D.rationalInvolution g = 1 ∨
      KottwitzReal.multiplier D.rationalInvolution g = -1 := by
  have hc : Continuous fun x : D.rationalInvolution.Points ℝ =>
      |((KottwitzReal.multiplier D.rationalInvolution x : ℝˣ) : ℝ)| :=
    (Units.continuous_val.comp
      (AlgebraInvolution.Points.continuous_multiplier D.rationalInvolution ℝ)).abs
  have habs : |((KottwitzReal.multiplier D.rationalInvolution g : ℝˣ) : ℝ)| = 1 :=
    eq_one_of_pos_of_zpow_mem (abs_pos.mpr (KottwitzReal.multiplier D.rationalInvolution g).ne_zero)
      (hL.image hc)
      (fun k => ⟨g ^ k, L.pow_mem hg k, by
        change |((KottwitzReal.multiplier D.rationalInvolution (g ^ k) : ℝˣ) : ℝ)| = _
        rw [_root_.map_pow, Units.val_pow_eq_pow_val, abs_pow]⟩)
      (fun k => ⟨g⁻¹ ^ k, L.pow_mem (L.inv_mem hg) k, by
        change |((KottwitzReal.multiplier D.rationalInvolution (g⁻¹ ^ k) : ℝˣ) : ℝ)| = _
        rw [_root_.map_pow, _root_.map_inv, Units.val_pow_eq_pow_val,
          Units.val_inv_eq_inv_val, abs_pow, abs_inv]⟩)
  rcases le_total 0 ((KottwitzReal.multiplier D.rationalInvolution g : ℝˣ) : ℝ) with h | h
  · left
    exact Units.ext ((abs_of_nonneg h).symm.trans habs)
  · right
    apply Units.ext
    change ((KottwitzReal.multiplier D.rationalInvolution g : ℝˣ) : ℝ) = -1
    rwa [abs_of_nonpos h, neg_eq_iff_eq_neg] at habs

variable (D C) in
/-- **A maximal compact subgroup adapted to `K_∞`.** There is a maximal compact subgroup `H`
of the archimedean adelic points of the similitude group scheme and an element `a` of `GG(ℝ)`
such that every element of `H` outside `K_∞` lies in `a K_∞`. -/
theorem exists_isMaximalCompact_archimedeanCentralizer_coset :
    ∃ H : Subgroup (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme),
      Langlands.CompactIwasawa.IsMaximalCompact H ∧ ∃ a : D.rationalInvolution.Points ℝ,
        ∀ k ∈ H, D.infiniteAdelicPointsContinuousEquiv k ∉ D.archimedeanCentralizer C →
          a⁻¹ * D.infiniteAdelicPointsContinuousEquiv k ∈ D.archimedeanCentralizer C := by
  classical
  obtain ⟨K, hK, hKker, hKcent⟩ := KottwitzReal.harrisFullGroupMaximalCompact D C
  let Θ := D.infiniteAdelicPointsContinuousEquiv
  refine ⟨K.map Θ.symm.toMonoidHom, hK.map Θ.symm, ?_⟩
  have hmem (k : InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) :
      k ∈ K.map Θ.symm.toMonoidHom ↔ Θ k ∈ K := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      change Θ (Θ.symm y) ∈ K
      rwa [ContinuousMulEquiv.apply_symm_apply]
    · intro hk
      exact ⟨Θ k, hk, Θ.symm_apply_apply k⟩
  have hK₀ : K ⊓ (KottwitzReal.multiplier D.rationalInvolution).ker ≤
      D.archimedeanCentralizer C := by
    rw [hKker, ← hKcent]
    exact inf_le_right
  have hneg {k : D.rationalInvolution.Points ℝ} (hk : k ∈ K)
      (hk' : k ∉ D.archimedeanCentralizer C) :
      KottwitzReal.multiplier D.rationalInvolution k = -1 := by
    rcases multiplier_eq_one_or_neg_one_of_isCompact K hK.1 hk with h | h
    · exact (hk' (hK₀ ⟨hk, h⟩)).elim
    · exact h
  by_cases hex : ∃ b ∈ K, b ∉ D.archimedeanCentralizer C
  · obtain ⟨b, hb, hb'⟩ := hex
    refine ⟨b, fun k hk hk' => hK₀ ⟨K.mul_mem (K.inv_mem hb) ((hmem k).mp hk), ?_⟩⟩
    change KottwitzReal.multiplier D.rationalInvolution (b⁻¹ * Θ k) = 1
    rw [_root_.map_mul, _root_.map_inv, hneg hb hb', hneg ((hmem k).mp hk) hk']
    simp
  · push Not at hex
    exact ⟨1, fun k hk hk' => (hk' (hex _ ((hmem k).mp hk))).elim⟩

end KTypes

end Langlands.Shimura.CentralSimpleUnitaryData
