import Langlands.Covering.KazhdanPatterson.KPSimpleCongruence
import Langlands.Covering.KazhdanPatterson.KPTameShellCutoff
import Langlands.Covering.KazhdanPatterson.KPTameCanonicalExtension
import Langlands.Representation.Twist.ContinuousCharacterProof
import Langlands.HarmonicAnalysis.CharacterTransport

/-! # Scaling the additive character of Whittaker functionals -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection sectionMap)
open HarmonicAnalysis (UnitaryAdditiveCharacter)

attribute [local instance] trivialCoefficientAction

universe u

section Conductor

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The lattices `FML.lattice F k` form a basis of neighborhoods of zero. -/
theorem exists_lattice_subset_of_mem_nhds {s : Set F} (hs : s ∈ nhds (0 : F)) :
    ∃ k : ℤ, (FML.lattice F k : Set F) ⊆ s := by
  obtain ⟨U, hUs, hU, h0⟩ := mem_nhds_iff.mp hs
  let K : Set F := (FML.lattice F 0 : Set F) \ U
  have hK : IsCompact K := (isCompact_lattice 0).diff hU
  have hcov : K ⊆ ⋃ N : ℕ, (FML.lattice F (N : ℤ) : Set F)ᶜ := by
    intro x hx
    have hx0 : x ≠ 0 := fun h => hx.2 (h ▸ h0)
    obtain ⟨m, hm⟩ := exists_ord_eq_of_ne_zero hx0
    rw [Set.mem_iUnion]
    refine ⟨m.toNat + 1, fun hxN => ?_⟩
    rw [SetLike.mem_coe, FML.mem_lattice, hm, WithTop.coe_le_coe] at hxN
    omega
  have hdir : Directed (· ⊆ ·) fun N : ℕ => (FML.lattice F (N : ℤ) : Set F)ᶜ := by
    refine Monotone.directed_le ?_
    intro N N' hNN'
    exact Set.compl_subset_compl.mpr (lattice_subset_lattice (by omega))
  obtain ⟨N, hN⟩ := hK.elim_directed_cover _ (fun N => (isClosed_lattice _).isOpen_compl) hcov hdir
  refine ⟨N, fun x hx => hUs ?_⟩
  by_contra hxU
  have hx0 : x ∈ (FML.lattice F 0 : Set F) := lattice_subset_lattice (by omega) hx
  exact hN ⟨hx0, hxU⟩ hx

/-- An additive character is trivial on some lattice `FML.lattice F k`. -/
theorem exists_lattice_trivial (ψ : UnitaryAdditiveCharacter F) :
    ∃ k : ℤ, ∀ z ∈ FML.lattice F k, ψ.complex z = 1 := by
  have hs : {z : F | ‖ψ.complex z - 1‖ < (1 / 2 : ℝ)} ∈ nhds (0 : F) := by
    refine IsOpen.mem_nhds ?_ ?_
    · exact isOpen_lt ((ψ.continuous_complex.sub continuous_const).norm) continuous_const
    · simp
  obtain ⟨k, hk⟩ := exists_lattice_subset_of_mem_nhds hs
  refine ⟨k, fun z hz => complex_eq_one_of_forall_norm_pow_sub_one_lt fun m => ?_⟩
  have hmz : m • z ∈ FML.lattice F k := (FML.lattice F k).toAddSubgroup.nsmul_mem hz m
  have h := hk hmz
  rwa [Set.mem_ofPred_eq, AddChar.map_nsmul_eq_pow] at h

/-- Every additive character has a conductor exponent: it is trivial on `FML.lattice F k` and
not on `FML.lattice F (k - 1)`. -/
theorem exists_conductor (ψ : UnitaryAdditiveCharacter F) :
    ∃ k : ℤ, (∀ z ∈ FML.lattice F k, ψ.complex z = 1) ∧
      ∃ y ∈ FML.lattice F (k - 1), ψ.complex y ≠ 1 := by
  obtain ⟨x, hx⟩ : ∃ x : F, ψ.complex x ≠ 1 := by
    by_contra h
    apply ψ.nontrivial
    ext x
    have h' : ψ.complex x = 1 := by
      by_contra hne
      exact h ⟨x, hne⟩
    rw [UnitaryAdditiveCharacter.complex_apply] at h'
    rw [AddChar.one_apply]
    exact h'
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx (AddChar.map_zero_eq_one _)
  obtain ⟨m, hm⟩ := exists_ord_eq_of_ne_zero hx0
  let S : Set ℤ := {k | ∀ z ∈ FML.lattice F k, ψ.complex z = 1}
  have hbdd : ∀ k ∈ S, m + 1 ≤ k := by
    intro k hk
    by_contra hlt
    exact hx (hk x (by rw [FML.mem_lattice, hm, WithTop.coe_le_coe]; omega))
  obtain ⟨k₀, hk₀⟩ := exists_lattice_trivial ψ
  obtain ⟨k, hkS, hkmin⟩ := Int.exists_least_of_bdd ⟨m + 1, hbdd⟩ ⟨k₀, hk₀⟩
  refine ⟨k, hkS, ?_⟩
  by_contra h
  have h' : k - 1 ∈ S := by
    intro z hz
    by_contra hne
    exact h ⟨z, hz, hne⟩
  have := hkmin (k - 1) h'
  omega

local notation "ϖ₀" => Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F)

/-- Every additive character has a rescaling `ψ(a ·)` of conductor `𝒪`: trivial on the valuation
ring and nontrivial on `𝔭⁻¹`. -/
theorem exists_scale_conductor_zero (ψ : UnitaryAdditiveCharacter F) :
    ∃ a : Fˣ, (∀ z ∈ FML.lattice F 0, (ψ.scale a).complex z = 1) ∧
      ∃ y : F, ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y ∧ (ψ.scale a).complex y ≠ 1 := by
  obtain ⟨k, hk, y, hy, hψy⟩ := exists_conductor ψ
  have hπ : ∀ j : ℤ, FML.ord F (((ϖ₀ ^ j : Fˣ) : F)) = ((j : ℤ) : WithTop ℤ) := by
    intro j
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ord_uniformizer_zpow]
  refine ⟨ϖ₀ ^ k, fun z hz => ?_, ((ϖ₀ ^ k)⁻¹ : Fˣ) * y, ?_, ?_⟩
  · rw [UnitaryAdditiveCharacter.complex_apply, HarmonicAnalysis.UnitaryAdditiveCharacter.scale_apply,
      ← UnitaryAdditiveCharacter.complex_apply]
    apply hk
    rw [FML.mem_lattice, FML.ord_mul, hπ]
    rw [FML.mem_lattice] at hz
    generalize FML.ord F z = o at hz ⊢
    induction o using WithTop.recTopCoe with
    | top => simp
    | coe m =>
      have hm : 0 ≤ m := WithTop.coe_le_coe.mp hz
      change ((k : ℤ) : WithTop ℤ) ≤ ((k + m : ℤ) : WithTop ℤ)
      exact WithTop.coe_le_coe.mpr (by omega)
  · rw [FML.ord_mul, Units.val_inv_eq_inv_val, (FML.ord F).map_inv, hπ]
    rw [FML.mem_lattice] at hy
    generalize FML.ord F y = o at hy ⊢
    induction o using WithTop.recTopCoe with
    | top => simp
    | coe m =>
      have hm : k - 1 ≤ m := WithTop.coe_le_coe.mp hy
      change ((-1 : ℤ) : WithTop ℤ) ≤ ((-k + m : ℤ) : WithTop ℤ)
      exact WithTop.coe_le_coe.mpr (by omega)
  · rw [UnitaryAdditiveCharacter.complex_apply, HarmonicAnalysis.UnitaryAdditiveCharacter.scale_apply,
      ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
      ← UnitaryAdditiveCharacter.complex_apply]
    exact hψy

end Conductor

section Scaling

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The diagonal `diag(a^r, a^{r-1}, …, 1)`, whose conjugation multiplies each simple root
coordinate by `a`. -/
def kpScalingDiagonal (r : ℕ) (a : Fˣ) : Fin (r + 1) → Fˣ := fun i => a ^ ((r : ℤ) - i)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpScalingDiagonal_castSucc (a : Fˣ) (i : Fin r) :
    kpScalingDiagonal r a i.castSucc = a * kpScalingDiagonal r a i.succ := by
  simp only [kpScalingDiagonal, Fin.val_castSucc, Fin.val_succ]
  rw [← zpow_one_add]
  congr 1
  push_cast
  ring

/-- Conjugating by a lift of `diag(a^r, …, 1)` turns the Whittaker character for `ψ` into the
one for `ψ(a ·)`. -/
theorem kpWhittakerCharacter_conj (ψ : UnitaryAdditiveCharacter F) (a : Fˣ)
    (u : kpWhittakerSubgroup σ D hn) :
    letI := D.topology
    (kpWhittakerCharacter σ D hn ψ ⟨sectionMap σ (diagonalUnits (kpScalingDiagonal r a)) * u.val *
        (sectionMap σ (diagonalUnits (kpScalingDiagonal r a)))⁻¹,
        conj_mem_kpWhittakerSubgroup hn (torusSection σ (kpScalingDiagonal r a)).property
          u.property⟩ : ℂ) =
      (kpWhittakerCharacter σ D hn (ψ.scale a) u : ℂ) := by
  rw [kpWhittakerCharacter_apply, kpWhittakerCharacter_apply,
    UnitaryAdditiveCharacter.complex_apply, UnitaryAdditiveCharacter.complex_apply,
    HarmonicAnalysis.UnitaryAdditiveCharacter.scale_apply, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_inv, NormalizedTwoCocycle.Extension.projection_sectionMap, ← map_inv,
    Units.val_mul, Units.val_mul, GeneralLinear.Iwasawa.diagonalUnits_val,
    GeneralLinear.Iwasawa.diagonalUnits_val, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Pi.inv_apply, kpScalingDiagonal_castSucc, Units.val_inv_eq_inv_val, Units.val_mul]
  have h0 : ((kpScalingDiagonal r a i.succ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  field_simp

/-- The Whittaker functionals for `ψ` and for `ψ(a ·)` on any representation of the cover form
spaces of the same dimension. -/
theorem rank_kpWhittakerFunctionals_scale (ψ : UnitaryAdditiveCharacter F) (a : Fˣ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ σ.Extension V) :
    Module.rank ℂ (kpWhittakerFunctionals σ D hn ψ ρ) =
      Module.rank ℂ (kpWhittakerFunctionals σ D hn (ψ.scale a) ρ) := by
  let x : σ.Extension := sectionMap σ (diagonalUnits (kpScalingDiagonal r a))
  have hx : x ∈ leviPreimage (singletons (r + 1)) σ :=
    (torusSection σ (kpScalingDiagonal r a)).property
  have hxi : x⁻¹ ∈ leviPreimage (singletons (r + 1)) σ := inv_mem hx
  have hρ : ∀ v, ρ x⁻¹ (ρ x v) = v := fun v => by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hρ' : ∀ v, ρ x (ρ x⁻¹ v) = v := fun v => by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hconj (u : kpWhittakerSubgroup σ D hn) :
      (kpWhittakerCharacter σ D hn ψ ⟨x * u.val * x⁻¹,
        conj_mem_kpWhittakerSubgroup hn hx u.property⟩ : ℂ) =
        (kpWhittakerCharacter σ D hn (ψ.scale a) u : ℂ) :=
    kpWhittakerCharacter_conj D hn ψ a u
  let Φ : kpWhittakerFunctionals σ D hn ψ ρ →ₗ[ℂ] kpWhittakerFunctionals σ D hn (ψ.scale a) ρ :=
    { toFun := fun ℓ => ⟨ℓ.val ∘ₗ ρ x, by
        intro u v
        change ℓ.val (ρ x (ρ u.val v)) = _ * ℓ.val (ρ x v)
        have h : ρ x (ρ u.val v) = ρ (x * u.val * x⁻¹) (ρ x v) := by
          rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
            inv_mul_cancel_right]
        rw [h, ← hconj u]
        exact ℓ.property ⟨_, conj_mem_kpWhittakerSubgroup hn hx u.property⟩ (ρ x v)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Ψ : kpWhittakerFunctionals σ D hn (ψ.scale a) ρ →ₗ[ℂ] kpWhittakerFunctionals σ D hn ψ ρ :=
    { toFun := fun m => ⟨m.val ∘ₗ ρ x⁻¹, by
        intro u v
        change m.val (ρ x⁻¹ (ρ u.val v)) = _ * m.val (ρ x⁻¹ v)
        let u' : kpWhittakerSubgroup σ D hn :=
          ⟨x⁻¹ * u.val * x⁻¹⁻¹, conj_mem_kpWhittakerSubgroup hn hxi u.property⟩
        have h : ρ x⁻¹ (ρ u.val v) = ρ u'.val (ρ x⁻¹ v) := by
          change _ = ρ (x⁻¹ * u.val * x⁻¹⁻¹) (ρ x⁻¹ v)
          rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
            inv_mul_cancel_right]
        have hu : (⟨x * u'.val * x⁻¹, conj_mem_kpWhittakerSubgroup hn hx u'.property⟩ :
            kpWhittakerSubgroup σ D hn) = u := by
          apply Subtype.ext
          change x * (x⁻¹ * u.val * x⁻¹⁻¹) * x⁻¹ = u.val
          group
        have hc := hconj u'
        rw [hu] at hc
        rw [h, hc]
        exact m.property u' (ρ x⁻¹ v)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e : kpWhittakerFunctionals σ D hn ψ ρ ≃ₗ[ℂ] kpWhittakerFunctionals σ D hn (ψ.scale a) ρ :=
    LinearEquiv.ofLinearMap Φ Ψ
      (LinearMap.ext fun m => Subtype.ext (LinearMap.ext fun v => by
        change m.val (ρ x⁻¹ (ρ x v)) = m.val v
        rw [hρ]))
      (LinearMap.ext fun ℓ => Subtype.ext (LinearMap.ext fun v => by
        change ℓ.val (ρ x (ρ x⁻¹ v)) = ℓ.val v
        rw [hρ']))
  exact e.rank_eq

end Scaling

end Langlands.KazhdanPatterson
