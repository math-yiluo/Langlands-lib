import Langlands.Geometry.Building.ValuedSU3CoordinateAssembly
import Langlands.Geometry.Building.UnitaryDoubleAffineRootJumps
import Langlands.Geometry.Building.AlgebraicRankOneCoordinateCalibration
import Langlands.GroupScheme.Examples.SU3RootNormalizedJumps
import Langlands.BruhatTits.SpecialCompact.LeviSpecialPoint
import Mathlib.Tactic.Module

/-! # Affine roots of a `BC₁` root system from coherent `SU_3` coordinates -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.BruhatTits

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

/-- In a torsion-free additive group, four times `±b` is none of `±b`, `±2b` unless `b = 0`. -/
private theorem two_nsmul_two_nsmul_ne_of_bc {M : Type*} [AddCommGroup M] [IsAddTorsionFree M]
    {b : M} (hb : b ≠ 0) (y : M) (hy : y = b ∨ y = -b) (c : M)
    (hc : c = b ∨ c = -b ∨ c = 2 • b ∨ c = -(2 • b)) : 2 • (2 • y) ≠ c := by
  intro h
  apply hb
  have key : ∀ n : ℤ, n ≠ 0 → n • b = 0 → b = 0 := fun n hn h =>
    (IsAddTorsionFree.zsmul_eq_zero_iff_right hn).mp h
  have h' := sub_eq_zero.mpr h
  rcases hc with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl
  all_goals first
    | exact key 2 (by norm_num) (by rw [← h']; module)
    | exact key 3 (by norm_num) (by rw [← h']; module)
    | exact key 5 (by norm_num) (by rw [← h']; module)
    | exact key 6 (by norm_num) (by rw [← h']; module)
    | exact key (-2) (by norm_num) (by rw [← h']; module)
    | exact key (-3) (by norm_num) (by rw [← h']; module)
    | exact key (-5) (by norm_num) (by rw [← h']; module)
    | exact key (-6) (by norm_num) (by rw [← h']; module)

/-- Every real value is attained by the evaluation of a relative root of a split torus. -/
theorem exists_eval_eq_of_isSplitTorus {k : Type u} [Field k]
    {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (i : S.toGrp ⟶ G) (hS : IsSplitTorus S.toGrp) (c : relativeRoots i) (r : ℝ) :
    ∃ v : V S, eval S c.1 v = r := by
  have h := Langlands.BruhatTits.SpecialCompact.rootForm_ne_zero_of_split hS i c
  obtain ⟨q, hq⟩ : ∃ q, rootForm i c q ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h (LinearMap.ext hcon)
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [rootForm_mk] at hq
  refine ⟨(r / eval S c.1 v) • v, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hq]

namespace AlgebraicSU3RootCoordinates

variable {k : Type u} [Field k]
  {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {i : S.toGrp ⟶ G} [Mono i.hom.hom.left] [IsAffineHom G.X.hom]
  (Z : CentralizerDatum i) (hZ : IsTorus Z.Z) {b : characterLattice S}
  (C : AlgebraicSU3RootCoordinates (Z := Z.asTorus hZ) i Z.j Z.s b)
  {v : Valuation k (WithZero (Multiplicative ℤ))}
  (A : KPApartmentData i (IntegerValuation.order v))

/-- At the coordinate origin, the affine roots in the four directions `±b`, `±2b` are read
off the quotient and central jump sets of the coordinate valuation. -/
theorem mem_affineRoots_coordinateOrigin_iff [IsAffine S.toGrp.X.left] [IsAffine Z.Z.X.left]
    (hA : IntegerValuation.IsOmegaCompatible v A Z)
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hb : b ∈ relativeRoots i) (h2b : 2 • b ∈ relativeRoots i)
    (hroots : ∀ c ∈ relativeRoots i, c = b ∨ c = -b ∨ c = 2 • b ∨ c = -(2 • b))
    (hn : C.rho (RankOneCoordinateMatrices.su3WeylPoint
      (SU3Root.fieldInvolution C.base C.extension)) ∈ normalizerPoints i)
    {w : AddValuation C.extension (WithTop ℝ)}
    (hw : IntegerValuation.IsNormCalibrated v w)
    (hbar : ∀ t, w ((SU3Root.fieldInvolution C.base C.extension).bar t) = w t)
    (ψ : A.Apartment →ᵃ[ℝ] ℝ) :
    ψ ∈ A.affineRoots ↔ ∃ c : relativeRoots i, ψ.linear = rootForm i c ∧
      ((((c : characterLattice S) = b ∨ (c : characterLattice S) = -b) ∧
          ψ (C.coordinateOrigin Z hZ A hn) ∈
            SU3Root.Parameters.quotientJumpValues
              (c := SU3Root.fieldInvolution C.base C.extension) w) ∨
        (((c : characterLattice S) = 2 • b ∨ (c : characterLattice S) = -(2 • b)) ∧
          ψ (C.coordinateOrigin Z hZ A hn) ∈
            SU3Root.Parameters.centralJumpValues
              (c := SU3Root.fieldInvolution C.base C.extension) w)) := by
  have hS := hi.1.1
  have : HasUniqueDiv (ℚ ⊗[ℤ] characterLattice S) := HasUniqueDiv.of_module_rat _
  have : IsAddTorsionFree (characterLattice S) :=
    hS.character_toRat_injective.isAddTorsionFree Langlands.LinearAlgebra.RationalSpan.toRat
  have hb0 : b ≠ 0 := hb.1
  have hnroot := C.weylNormalizer_root Z hZ hS hb0 hn
  have hmb : -b ∈ relativeRoots i := by
    rw [← hnroot]
    exact weylAction_mapsTo_relativeRoots i (C.weylNormalizer Z hZ hn) hb
  have hsm : ∀ (e : characterLattice S ≃ₗ[ℤ] characterLattice S) (y : characterLattice S),
      e (2 • y) = 2 • e y := fun e y => e.toLinearMap.toAddMonoidHom.map_nsmul 2 y
  have h2mb : 2 • (-b) ∈ relativeRoots i := by
    have hh := weylAction_mapsTo_relativeRoots i (C.weylNormalizer Z hZ hn) h2b
    simpa only [hsm, hnroot] using hh
  have hNo4 : ∀ y : characterLattice S, (y = b ∨ y = -b) → 2 • (2 • y) ∉ relativeRoots i :=
    fun y hy h4 => two_nsmul_two_nsmul_ne_of_bc hb0 y hy _ (hroots _ h4) rfl
  obtain ⟨hp, hm⟩ := C.coordinateOrigin_depths Z hZ A hA hG hi hb hn hw hbar
  set x := C.coordinateOrigin Z hZ A hn with hx
  have hP : ∀ φ : A.Apartment →ᵃ[ℝ] ℝ, φ.linear = rootForm i ⟨b, hb⟩ →
      (φ ∈ A.affineRoots ↔ φ x ∈ SU3Root.Parameters.quotientJumpValues
        (c := SU3Root.fieldInvolution C.base C.extension) w) := fun φ hφ =>
    RootUnitaryCoordinates.mem_affineRoots_iff_coordinateDepthJump A hS ⟨b, hb⟩
      C.positive.toRootUnitaryCoordinates h2b w x hp hφ
  have hM : ∀ φ : A.Apartment →ᵃ[ℝ] ℝ, φ.linear = rootForm i ⟨-b, hmb⟩ →
      (φ ∈ A.affineRoots ↔ φ x ∈ SU3Root.Parameters.quotientJumpValues
        (c := SU3Root.fieldInvolution C.base C.extension) w) := fun φ hφ =>
    RootUnitaryCoordinates.mem_affineRoots_iff_coordinateDepthJump A hS ⟨-b, hmb⟩
      C.negative.toRootUnitaryCoordinates h2mb w x hm hφ
  have hP2 : ∀ φ : A.Apartment →ᵃ[ℝ] ℝ, φ.linear = rootForm i ⟨2 • b, h2b⟩ →
      (φ ∈ A.affineRoots ↔ φ x ∈ SU3Root.Parameters.centralJumpValues
        (c := SU3Root.fieldInvolution C.base C.extension) w) := fun φ hφ =>
    RootUnitaryCoordinates.mem_affineRoots_double_iff_centralDepthJump A hS ⟨b, hb⟩
      C.positive.toRootUnitaryCoordinates h2b (hNo4 b (Or.inl rfl)) w x hp hφ
  have hM2 : ∀ φ : A.Apartment →ᵃ[ℝ] ℝ, φ.linear = rootForm i ⟨2 • (-b), h2mb⟩ →
      (φ ∈ A.affineRoots ↔ φ x ∈ SU3Root.Parameters.centralJumpValues
        (c := SU3Root.fieldInvolution C.base C.extension) w) := fun φ hφ =>
    RootUnitaryCoordinates.mem_affineRoots_double_iff_centralDepthJump A hS ⟨-b, hmb⟩
      C.negative.toRootUnitaryCoordinates h2mb (hNo4 (-b) (Or.inr rfl)) w x hm hφ
  constructor
  · intro hψ
    obtain ⟨c, hc, -⟩ := id hψ
    refine ⟨c, hc, ?_⟩
    rcases hroots c c.2 with h | h | h | h
    · obtain rfl : c = ⟨b, hb⟩ := Subtype.ext h
      exact Or.inl ⟨Or.inl rfl, (hP ψ hc).mp hψ⟩
    · obtain rfl : c = ⟨-b, hmb⟩ := Subtype.ext h
      exact Or.inl ⟨Or.inr rfl, (hM ψ hc).mp hψ⟩
    · obtain rfl : c = ⟨2 • b, h2b⟩ := Subtype.ext h
      exact Or.inr ⟨Or.inl rfl, (hP2 ψ hc).mp hψ⟩
    · obtain rfl : c = ⟨2 • (-b), h2mb⟩ := Subtype.ext (h.trans (smul_neg 2 b).symm)
      exact Or.inr ⟨Or.inr (smul_neg 2 b), (hM2 ψ hc).mp hψ⟩
  · rintro ⟨c, hc, ⟨h | h, hj⟩ | ⟨h | h, hj⟩⟩
    · obtain rfl : c = ⟨b, hb⟩ := Subtype.ext h
      exact (hP ψ hc).mpr hj
    · obtain rfl : c = ⟨-b, hmb⟩ := Subtype.ext h
      exact (hM ψ hc).mpr hj
    · obtain rfl : c = ⟨2 • b, h2b⟩ := Subtype.ext h
      exact (hP2 ψ hc).mpr hj
    · obtain rfl : c = ⟨2 • (-b), h2mb⟩ := Subtype.ext (h.trans (smul_neg 2 b).symm)
      exact (hM2 ψ hc).mpr hj

/-- **Unramified base point.** If the coordinate valuation takes integer values on the nonzero
elements of the coordinate extension and the value `1` at some element of the coordinate base,
then some point of the apartment is an unramified base point: the affine roots are the affine
functions with derivative a relative root and an integer value there (the shape of KP
Corollary 3.2.6 (1)). -/
theorem exists_unramifiedBasePoint [IsAffine S.toGrp.X.left] [IsAffine Z.Z.X.left]
    (hA : IntegerValuation.IsOmegaCompatible v A Z)
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hb : b ∈ relativeRoots i) (h2b : 2 • b ∈ relativeRoots i)
    (hroots : ∀ c ∈ relativeRoots i, c = b ∨ c = -b ∨ c = 2 • b ∨ c = -(2 • b))
    (hn : C.rho (RankOneCoordinateMatrices.su3WeylPoint
      (SU3Root.fieldInvolution C.base C.extension)) ∈ normalizerPoints i)
    {w : AddValuation C.extension (WithTop ℝ)}
    (hw : IntegerValuation.IsNormCalibrated v w)
    (hbar : ∀ t, w ((SU3Root.fieldInvolution C.base C.extension).bar t) = w t)
    (hint : ∀ y : C.extension, y ≠ 0 → ∃ n : ℤ, w y = ((n : ℝ) : WithTop ℝ))
    (hunit : ∃ π : C.base, w (algebraMap C.base C.extension π) = ((1 : ℝ) : WithTop ℝ)) :
    ∃ x₀ : A.Apartment, ∀ ψ : A.Apartment →ᵃ[ℝ] ℝ, ψ ∈ A.affineRoots ↔
      ∃ c : relativeRoots i, ψ.linear = rootForm i c ∧ ∃ n : ℤ, ψ x₀ = n := by
  obtain ⟨t, ht, hmax⟩ := SU3Root.exists_maximal_traceOne_of_integer_values w hbar hint
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp only [map_zero, zero_add, zero_ne_one] at ht
  obtain ⟨m, hm⟩ := hint t ht0
  obtain ⟨π, hπ⟩ := hunit
  have hπ0 : algebraMap C.base C.extension π ≠ 0 := by
    intro h0
    rw [h0, w.map_zero] at hπ
    exact WithTop.top_ne_coe hπ
  have hπpow : ∀ n : ℤ, w (algebraMap C.base C.extension (π ^ n)) = ((n : ℝ) : WithTop ℝ) := by
    intro n
    rw [map_zpow₀, SU3Root.omega_zpow w hπ0 1 hπ, mul_one]
  have hJb : ∀ r : ℝ, r ∈ SU3Root.Parameters.quotientJumpValues
      (c := SU3Root.fieldInvolution C.base C.extension) w ↔ ∃ n : ℤ, r = n + (m : ℝ) / 2 := by
    intro r
    rw [SU3Root.Parameters.mem_quotientJumpValues_iff w hbar ht hmax, hm,
      SU3Root.halfTop_coe]
    constructor
    · rintro ⟨y, hy, hyr⟩
      obtain ⟨n, hn⟩ := hint y hy
      rw [hn, ← WithTop.coe_add, WithTop.coe_eq_coe] at hyr
      exact ⟨n, hyr.symm⟩
    · rintro ⟨n, rfl⟩
      refine ⟨algebraMap C.base C.extension (π ^ n),
        (map_ne_zero _).mpr (zpow_ne_zero n (fun h0 => hπ0 (by rw [h0, map_zero]))), ?_⟩
      rw [hπpow, ← WithTop.coe_add]
  have hJ2b : ∀ r : ℝ, r ∈ SU3Root.Parameters.centralJumpValues
      (c := SU3Root.fieldInvolution C.base C.extension) w ↔ ∃ n : ℤ, r = n := by
    intro r
    rw [SU3Root.Parameters.mem_centralJumpValues_iff_traceZero]
    constructor
    · rintro ⟨y, hy, -, hyr⟩
      obtain ⟨n, hn⟩ := hint y hy
      rw [hn, WithTop.coe_eq_coe] at hyr
      exact ⟨n, hyr.symm⟩
    · rintro ⟨n, rfl⟩
      obtain ⟨d, hd⟩ := hint (SU3Root.traceZeroElement C.base C.extension)
        (SU3Root.traceZeroElement_ne_zero _ _)
      have hπ0' : π ≠ 0 := fun h0 => hπ0 (by rw [h0, map_zero])
      refine ⟨algebraMap C.base C.extension (π ^ (n - d)) *
          SU3Root.traceZeroElement C.base C.extension,
        mul_ne_zero ((map_ne_zero _).mpr (zpow_ne_zero _ hπ0'))
          (SU3Root.traceZeroElement_ne_zero _ _), ?_, ?_⟩
      · change algebraMap C.base C.extension (π ^ (n - d)) *
            SU3Root.traceZeroElement C.base C.extension +
          SU3Root.conjugation C.base C.extension (algebraMap C.base C.extension (π ^ (n - d)) *
            SU3Root.traceZeroElement C.base C.extension) = 0
        rw [map_mul, AlgEquiv.commutes, ← mul_add, SU3Root.traceZeroElement_add, mul_zero]
      · rw [w.map_mul, hπpow, hd, ← WithTop.coe_add, WithTop.coe_eq_coe]
        push_cast
        ring
  obtain ⟨v, hv⟩ := exists_eval_eq_of_isSplitTorus i hi.1.1 ⟨b, hb⟩ (-((m : ℝ) / 2))
  change eval S b v = _ at hv
  set x := C.coordinateOrigin Z hZ A hn with hx
  refine ⟨(Submodule.Quotient.mk v : TranslationSpace i) +ᵥ x, fun ψ => ?_⟩
  rw [C.mem_affineRoots_coordinateOrigin_iff Z hZ A hA hG hi hb h2b hroots hn hw hbar ψ]
  have hshift : ∀ c : relativeRoots i, ψ.linear = rootForm i c →
      ψ x = ψ ((Submodule.Quotient.mk v : TranslationSpace i) +ᵥ x) - eval S c.1 v := by
    intro c hc
    rw [AffineMap.map_vadd, hc, rootForm_mk, vadd_eq_add]
    ring
  set y := ψ ((Submodule.Quotient.mk v : TranslationSpace i) +ᵥ x)
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    rw [hshift c hc] at h
    rcases h with ⟨h | h, hj⟩ | ⟨h | h, hj⟩ <;>
      simp only [h, eval_neg_char, eval_nsmul_char, hv, hJb, hJ2b] at hj <;>
      obtain ⟨n, hn⟩ := hj
    · exact ⟨n, by linarith⟩
    · exact ⟨n + m, by push_cast at hn ⊢; linarith⟩
    · exact ⟨n - m, by push_cast at hn ⊢; linarith⟩
    · exact ⟨n + m, by push_cast at hn ⊢; linarith⟩
  · rintro ⟨c, hc, n, hn⟩
    refine ⟨c, hc, ?_⟩
    rw [hshift c hc]
    rcases hroots c c.2 with h | h | h | h <;>
      simp only [h, eval_neg_char, eval_nsmul_char, hv, hJb, hJ2b, true_or, or_true,
        true_and]
    · exact Or.inl ⟨n, by linarith⟩
    · exact Or.inl ⟨n - m, by push_cast; linarith⟩
    · exact Or.inr ⟨n + m, by push_cast; linarith⟩
    · exact Or.inr ⟨n - m, by push_cast; linarith⟩

/-- **Ramified base point.** If the coordinate valuation is a ramified quadratic valuation
of the coordinate extension (conjugation invariant, integral on the coordinate base, and
attaining `1/2`), then some point of the apartment is a ramified base point for `b`: the
affine roots are the affine functions with derivative `±b` and a value in `½ℤ` there, or with
derivative `±2b` and a value in `½ + ℤ` there (the shape of KP Corollary 3.2.6 (2)). -/
theorem exists_ramifiedBasePoint [IsAffine S.toGrp.X.left] [IsAffine Z.Z.X.left]
    (hA : IntegerValuation.IsOmegaCompatible v A Z)
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hb : b ∈ relativeRoots i) (h2b : 2 • b ∈ relativeRoots i)
    (hroots : ∀ c ∈ relativeRoots i, c = b ∨ c = -b ∨ c = 2 • b ∨ c = -(2 • b))
    (hn : C.rho (RankOneCoordinateMatrices.su3WeylPoint
      (SU3Root.fieldInvolution C.base C.extension)) ∈ normalizerPoints i)
    {w : AddValuation C.extension (WithTop ℝ)}
    (hw : IntegerValuation.IsNormCalibrated v w)
    (hram : SU3Root.IsRamifiedQuadraticValuation C.base C.extension w) :
    ∃ x₀ : A.Apartment, ∀ ψ : A.Apartment →ᵃ[ℝ] ℝ, ψ ∈ A.affineRoots ↔
      ∃ c : relativeRoots i, ψ.linear = rootForm i c ∧
        ((((c : characterLattice S) = b ∨ (c : characterLattice S) = -b) ∧
            ∃ n : ℤ, ψ x₀ = (n : ℝ) / 2) ∨
          (((c : characterLattice S) = 2 • b ∨ (c : characterLattice S) = -(2 • b)) ∧
            ∃ n : ℤ, ψ x₀ = (n : ℝ) + 1 / 2)) := by
  have hbar := hram.bar_eq
  set mu := SU3Root.mu C.base C.extension w with hmudef
  obtain ⟨k, hk⟩ := hram.exists_half_integer hram.traceOneMax_ne_zero
  have hmu : mu = (k : ℝ) / 2 := by
    rw [hram.omega_traceOneMax, WithTop.coe_eq_coe] at hk
    exact hk
  have hJb : ∀ r : ℝ, r ∈ SU3Root.Parameters.quotientJumpValues
      (c := SU3Root.fieldInvolution C.base C.extension) w ↔
        ∃ n : ℤ, r = (n : ℝ) / 2 + mu / 2 := by
    intro r
    rw [SU3Root.Parameters.mem_quotientJumpValues_iff w hbar hram.traceOneMax_add
      (fun y hy => by rw [hram.omega_traceOneMax]; exact hram.omega_le_mu hy),
      hram.omega_traceOneMax, SU3Root.halfTop_coe]
    constructor
    · rintro ⟨y, hy, hyr⟩
      obtain ⟨n, hn⟩ := hram.exists_half_integer hy
      rw [hn, ← WithTop.coe_add, WithTop.coe_eq_coe] at hyr
      exact ⟨n, hyr.symm⟩
    · rintro ⟨n, rfl⟩
      refine ⟨hram.uniformizer ^ n, zpow_ne_zero n hram.uniformizer_ne_zero, ?_⟩
      rw [SU3Root.omega_zpow w hram.uniformizer_ne_zero (1 / 2) hram.omega_uniformizer n,
        ← WithTop.coe_add, WithTop.coe_eq_coe]
      ring
  have hJ2b : ∀ r : ℝ, r ∈ SU3Root.Parameters.centralJumpValues
      (c := SU3Root.fieldInvolution C.base C.extension) w ↔
        ∃ n : ℤ, r = (n : ℝ) + 1 / 2 + mu := by
    intro r
    rw [SU3Root.Parameters.mem_centralJumpValues_iff_traceZero]
    constructor
    · rintro ⟨y, hy, hy', hyr⟩
      obtain ⟨n, hn⟩ := hram.traceZero_parity hy hy'
      rw [hn, WithTop.coe_eq_coe] at hyr
      exact ⟨n, hyr.symm⟩
    · rintro ⟨n, rfl⟩
      obtain ⟨y, hy', hyr⟩ := hram.exists_traceZero_omega_eq n
      refine ⟨y, ?_, hy', hyr⟩
      rintro rfl
      rw [w.map_zero] at hyr
      exact WithTop.top_ne_coe hyr
  obtain ⟨v, hv⟩ := exists_eval_eq_of_isSplitTorus i hi.1.1 ⟨b, hb⟩ (-(mu / 2))
  change eval S b v = _ at hv
  set x := C.coordinateOrigin Z hZ A hn with hx
  refine ⟨(Submodule.Quotient.mk v : TranslationSpace i) +ᵥ x, fun ψ => ?_⟩
  rw [C.mem_affineRoots_coordinateOrigin_iff Z hZ A hA hG hi hb h2b hroots hn hw hbar ψ]
  have hshift : ∀ c : relativeRoots i, ψ.linear = rootForm i c →
      ψ x = ψ ((Submodule.Quotient.mk v : TranslationSpace i) +ᵥ x) - eval S c.1 v := by
    intro c hc
    rw [AffineMap.map_vadd, hc, rootForm_mk, vadd_eq_add]
    ring
  set y := ψ ((Submodule.Quotient.mk v : TranslationSpace i) +ᵥ x)
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    rw [hshift c hc] at h
    rcases h with ⟨h | h, hj⟩ | ⟨h | h, hj⟩ <;>
      simp only [h, eval_neg_char, eval_nsmul_char, hv, hJb, hJ2b] at hj <;>
      obtain ⟨n, hn⟩ := hj
    · exact Or.inl ⟨Or.inl h, n, by linarith⟩
    · exact Or.inl ⟨Or.inr h, n + k, by push_cast; linarith⟩
    · exact Or.inr ⟨Or.inl h, n, by linarith⟩
    · exact Or.inr ⟨Or.inr h, n + k, by push_cast; linarith⟩
  · rintro ⟨c, hc, ⟨h | h, n, hn⟩ | ⟨h | h, n, hn⟩⟩ <;> refine ⟨c, hc, ?_⟩ <;>
      rw [hshift c hc] <;>
      simp only [h, eval_neg_char, eval_nsmul_char, hv, hJb, hJ2b, true_or, or_true,
        true_and]
    · exact Or.inl ⟨n, by linarith⟩
    · exact Or.inl ⟨n - k, by push_cast; linarith⟩
    · exact Or.inr ⟨n, by linarith⟩
    · exact Or.inr ⟨n - k, by push_cast; linarith⟩

end AlgebraicSU3RootCoordinates

end Langlands.Geometry.Building
