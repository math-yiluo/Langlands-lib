import Langlands.BaseChange.SupercuspidalCutoffCoefficient
import Langlands.JacquetLanglands.DivisionCentralCharacterTwist
import Langlands.JacquetLanglands.CorrespondenceInputs.DivisionUnitsFiniteDimensionalProof
import Langlands.JacquetLanglands.RegularElliptic
import Langlands.Algebra.ReducedCharpolyRegularElements
import Langlands.Algebra.DivisionReducedNormValuation

/-! # Cut-off inverse coefficients on division units -/

noncomputable section

namespace Langlands.JacquetLanglands.DivisionCutoff

open Langlands.BaseChange
open Langlands.Plancherel Langlands.CentralSimple
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open scoped Pointwise TensorProduct

universe u uV

variable (F D : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [TopologicalSpace D] [IsModuleTopology F D]

/-- The integer order of the determinant of left multiplication by a division unit. -/
def ord (x : Dˣ) : ℤ := (divisionNormOrder F D x).toAdd

omit [FiniteDimensional F D] [TopologicalSpace D] [IsModuleTopology F D] in
theorem ord_mul (x y : Dˣ) : ord F D (x * y) = ord F D x + ord F D y := by
  rw [ord, map_mul]
  rfl

omit [TopologicalSpace D] [IsModuleTopology F D] in
theorem ord_scalar (a : Fˣ) :
    ord F D (Units.map (algebraMap F D).toMonoidHom a) =
      (Module.finrank F D : ℤ) * (fieldOrderUnits F a).toAdd := by
  rw [ord, divisionNormOrder_scalar, Int.toAdd_pow, mul_comm]

theorem isLocallyConstant_ord : IsLocallyConstant (ord F D) :=
  (divisionNormOrder_isLocallyConstant F D).comp Multiplicative.toAdd

private theorem isCompact_fieldOrder_preimage (S : Set ℤ) (hS : S.Finite) :
    IsCompact ((fun a : Fˣ => (fieldOrderUnits F a).toAdd) ⁻¹' S) := by
  let o (a : Fˣ) := (fieldOrderUnits F a).toAdd
  have he : o ⁻¹' S = ⋃ i ∈ S, o ⁻¹' {i} := by
    ext x
    simp
  rw [he]
  refine hS.isCompact_biUnion fun i _ => ?_
  obtain ⟨a, ha⟩ := fieldOrderUnits_surjective F (Multiplicative.ofAdd i)
  let K := (fieldOrderUnits F).ker
  have hK : IsCompact (K : Set Fˣ) := by
    dsimp only [K]
    rw [fieldOrderUnits_ker]
    exact SplitTorus.isCompact_fieldUnitGroup F
  have htranslate : (fun u : Fˣ => a * u) '' (K : Set Fˣ) = o ⁻¹' {i} := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      change fieldOrderUnits F u = 1 at hu
      change (fieldOrderUnits F (a * u)).toAdd = i
      rw [map_mul, ha, hu, mul_one]
      rfl
    · intro hx
      have hx' : fieldOrderUnits F x = Multiplicative.ofAdd i := Multiplicative.toAdd.injective hx
      refine ⟨a⁻¹ * x, ?_, by group⟩
      change fieldOrderUnits F (a⁻¹ * x) = 1
      rw [map_mul, map_inv, ha, hx', inv_mul_cancel]
  rw [← htranslate]
  exact hK.image (continuous_const.mul continuous_id)

/-- The inverse image of a finite set of orders in the division group is compact. -/
theorem isCompact_ord_preimage (S : Set ℤ) (hS : S.Finite) :
    IsCompact (ord F D ⁻¹' S) := by
  let := units_isTopologicalGroup F D
  let := units_t2Space F D
  let := continuousInv₀_division F D
  let := IsModuleTopology.toContinuousAdd F D
  obtain ⟨π, C, hπ, hC, hC₀, hcover⟩ := exists_isCompact_zpow_smul_mem F D
  let K : Set Dˣ := (Units.val : Dˣ → D) ⁻¹' C
  have hK : IsCompact K := Units.isEmbedding_val₀.isInducing.isCompact_preimage' hC (by
    intro x hx
    have hx₀ : x ≠ 0 := fun hx₀ => hC₀ (hx₀ ▸ hx)
    exact ⟨Units.mk0 x hx₀, rfl⟩)
  have hfinite : (ord F D '' K).Finite :=
    (hK.image (isLocallyConstant_ord F D).continuous).finite_of_discrete
  let A := (fun a : ℤ => (Module.finrank F D : ℤ) * a) ⁻¹' (S - ord F D '' K)
  have hd : (Module.finrank F D : ℤ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := F) (M := D)).ne'
  have hA : A.Finite := (hS.sub hfinite).preimage (mul_right_injective₀ hd).injOn
  let U := (fun a : Fˣ => (fieldOrderUnits F a).toAdd) ⁻¹' A
  have hU : IsCompact U := isCompact_fieldOrder_preimage F A hA
  let s : Fˣ →* Dˣ := Units.map (algebraMap F D).toMonoidHom
  have hs : Continuous s :=
    (IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F D)).units_map _
  have hsub : ord F D ⁻¹' S ⊆ (s '' U) * K := by
    intro x hx
    obtain ⟨m, hm⟩ := hcover x.val x.ne_zero
    let a : Fˣ := Units.mk0 (π ^ m) (zpow_ne_zero _ hπ)
    have hk : s a * x ∈ K := by
      change algebraMap F D (π ^ m) * x.val ∈ C
      rwa [← Algebra.smul_def]
    refine ⟨s a⁻¹, ⟨a⁻¹, ?_, rfl⟩, s a * x, hk, ?_⟩
    · change (Module.finrank F D : ℤ) * (fieldOrderUnits F a⁻¹).toAdd ∈
        S - ord F D '' K
      refine ⟨ord F D x, hx, ord F D (s a * x), ⟨_, hk, rfl⟩, ?_⟩
      rw [ord_mul, show ord F D (s a) = (Module.finrank F D : ℤ) *
        (fieldOrderUnits F a).toAdd from ord_scalar F D a, map_inv, toAdd_inv]
      ring
    · change s a⁻¹ * (s a * x) = x
      rw [map_inv, inv_mul_cancel_left]
  exact ((hU.image hs).mul hK).of_isClosed_subset
    ((isClosed_discrete S).preimage (isLocallyConstant_ord F D).continuous) hsub

omit [TopologicalSpace D] [IsModuleTopology F D] in
/-- Corresponding elements have the same reduced-norm order. The integer order of the
regular norm on the division group is the reduced degree times this common order. -/
theorem ord_eq_degree_mul_detOrd [Algebra.IsCentral F D] {n : ℕ}
    {g : GeneralLinear n F} {x : Dˣ}
    (h : Corresponds F D g x) :
    ord F D x = (n : ℤ) * BaseChange.SupercuspidalCutoff.detOrd g := by
  have hd : n = reducedDegree F D := h.eq_reducedDegree
  have hnorm : (GeneralLinear.determinant g : F) = reducedNorm F D F (1 ⊗ₜ[F] x.val) := by
    change g.val.det = _
    rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, h.2.2,
      reducedCharpoly_coeff_zero, hd, ← mul_assoc, ← mul_pow]
    simp
  have hu : Units.map (Algebra.norm F : D →* F) x = GeneralLinear.determinant g ^ n := by
    apply Units.ext
    change Algebra.norm F x.val = ((GeneralLinear.determinant g ^ n : Fˣ) : F)
    rw [Units.val_pow_eq_pow_val, CentralDivision.regularNorm_eq_reducedNorm_pow, ← hnorm, ← hd]
  change (fieldOrderUnits F (Units.map (Algebra.norm F : D →* F) x)).toAdd = _
  rw [hu, map_pow, Int.toAdd_pow, mul_comm]
  exact congrArg ((n : ℤ) * ·) (fieldOrderUnits_toAdd F (GeneralLinear.determinant g))

/-- The inverse coefficient cut off to one interval of orders for the scalar-uniformizer
period. Multiplication by a scalar uniformizer translates the regular-norm order by
`Module.finrank F D`. -/
def cutoff {V : Type uV} [AddCommGroup V] [Module ℂ V] [IsTopologicalRing D]
    (ρ : Representation ℂ Dˣ V) (hρ : IsSmooth ρ) (v : V) (ℓ : SmoothDual ρ) :
    SchwartzBruhat Dˣ := by
  classical
  let U := PeriodicWindow.window (ord F D) (Module.finrank F D) 0
  let f := fun x : Dˣ => ℓ.val (ρ x⁻¹ v)
  have hf : IsLocallyConstant f :=
    ((Hecke.orbitMap_locallyConstant ρ (hρ v)).comp_continuous continuous_inv).comp ℓ.val
  have hU : IsCompact U := by
    convert isCompact_ord_preimage F D _ (Set.finite_Ico (0 : ℤ) (Module.finrank F D : ℤ)) using 1
    ext x
    simp [U, PeriodicWindow.mem_window]
  let := units_t2Space F D
  refine ⟨U.indicator f, ?_, HasCompactSupport.intro hU (fun _ hx => Set.indicator_of_notMem hx f)⟩
  have he : U.indicator f = fun x =>
      (fun (k : ℤ) (c : ℂ) => if 0 ≤ k ∧ k < Module.finrank F D then c else 0)
        (ord F D x) (f x) := by
    funext x
    simp only [Set.indicator_apply, PeriodicWindow.mem_window, U, zero_add]
  rw [he]
  exact (isLocallyConstant_ord F D).comp₂ hf
    (fun (k : ℤ) (c : ℂ) => if 0 ≤ k ∧ k < Module.finrank F D then c else 0)

@[simp]
theorem cutoff_apply {V : Type uV} [AddCommGroup V] [Module ℂ V] [IsTopologicalRing D]
    (ρ : Representation ℂ Dˣ V) (hρ : IsSmooth ρ) (v : V) (ℓ : SmoothDual ρ) (x : Dˣ) :
    cutoff F D ρ hρ v ℓ x =
      (PeriodicWindow.window (ord F D) (Module.finrank F D) 0).indicator
        (fun y => ℓ.val (ρ y⁻¹ v)) x := rfl

end Langlands.JacquetLanglands.DivisionCutoff
