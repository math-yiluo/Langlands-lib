import Langlands.Endoscopy.Data.OutCentralizerCore
import Langlands.Group.FormSelfAdjointMean
import Langlands.Stabilization.Elliptic.OutFiniteWeights

/-! # A maximal torus of the centralizer and the normalizer of the centralizer

Let `G ≤ GL_n(ℂ)` be a closed, connected, polynomially defined subgroup stable under conjugate
transpose, whose unitary part `K = G ∩ U(n)` is connected and whose Lie algebra `𝔤` is a complex
subspace. Let `d` be a unitary matrix of finite order normalizing `G` and `s ∈ G` an element with
the same commutant as `d` in the matrix algebra. Write `Z = G ∩ Z_G(s)` and `G'` for the identity
component of `Z`.

This module proves that the quotient of the elements of `G` normalizing `Z` by `G'` embeds into
the maps `Fin n → Fin n`: there is `Φ : GL_n(ℂ) → (Fin n → Fin n)` such that `Φ x = Φ y` forces
`x⁻¹ y ∈ G'` for `x, y ∈ G ∩ N(Z)` (`Setting.exists_separating_map`). The route:

* `Setting.exists_torus`: a maximal commutative subspace `𝔱` of the Lie algebra `𝔨` of `K`
  commuting with `d`, with a regular element `H₀`. It comes from `exists_fixed_torus`, applied to
  the unitary polar factor of `s`.
* `Setting.mem_G'_of_commute`: an element of `G` commuting with `𝔱` lies in `G'`. Its unitary
  polar factor is the exponential of an element of `𝔱`, and its positive polar factor is the
  exponential of a Hermitian element `L` with `i L ∈ 𝔱`.
* `Setting.exists_mapsTo`: every coset `x G'` with `x ∈ G ∩ N(Z)` contains an element whose
  conjugation maps `𝔱` into itself. The positive polar factor of `x` lies in `G'`: its logarithm
  `L` satisfies `[θ L - L, 𝔱] = 0` for `θ = Ad d`, so `θ L - L` is `θ`-fixed and
  `θ^m L = L + m (θ L - L)` forces `θ L = L`. Hunt's conjugacy in `G' ∩ U(n)` moves the unitary
  factor to an element normalizing `𝔱`.
* The weights of `𝔱` (`OutFiniteWeights.exists_weight_map`) separate the restrictions to `𝔱` of
  these conjugations.
-/

noncomputable section
set_option autoImplicit false

open Matrix NormedSpace Langlands.LinearLieGroup
open Langlands.GroupScheme.GeneralLinear Langlands.Group.AlgebraicMatrixPowers
  Langlands.Group.AlgebraicPolar Langlands.Group.FormSelfAdjointMean
open Langlands.Endoscopy.Data.OutKernel
open scoped ComplexOrder

namespace Langlands.Stabilization.Elliptic.OutFiniteTorus

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n : ℕ}

local notation "𝕄" => Matrix (Fin n) (Fin n) ℂ

/-- The intersection of two polynomially defined subgroups is polynomially defined. -/
theorem isPolynomiallyDefined_inf {A B : Subgroup (GL (Fin n) ℂ)} (hA : IsPolynomiallyDefined A)
    (hB : IsPolynomiallyDefined B) : IsPolynomiallyDefined (A ⊓ B) := by
  obtain ⟨SA, hSA⟩ := hA
  obtain ⟨SB, hSB⟩ := hB
  refine ⟨SA ∪ SB, fun g => ?_⟩
  rw [Subgroup.mem_inf, hSA, hSB]
  constructor
  · rintro ⟨h1, h2⟩ p (hp | hp)
    exacts [h1 p hp, h2 p hp]
  · intro h
    exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩

/-- A matrix fixed by conjugation by `d` commutes with `d`. -/
theorem commute_of_conjLin_eq {d : GL (Fin n) ℂ} {Y : 𝕄} (h : conjLin d Y = Y) :
    Commute Y (d : 𝕄) := by
  rw [conjLin_apply] at h
  unfold Commute SemiconjBy
  conv_lhs => rw [← h]
  rw [mul_assoc, Units.inv_mul, mul_one]

/-- Conjugation by `d` fixes a matrix commuting with `d`. -/
theorem conjLin_eq_of_commute' {d : GL (Fin n) ℂ} {Y : 𝕄} (h : Commute Y (d : 𝕄)) :
    conjLin d Y = Y := by
  rw [conjLin_apply, ← h.eq, mul_assoc, Units.mul_inv, mul_one]

/-- The unitary matrices form a closed subset of `GL_n(ℂ)`. -/
theorem isClosed_unitaryUnits : IsClosed (unitaryUnits n : Set (GL (Fin n) ℂ)) :=
  isCompact_unitaryUnits.isClosed

/-- **The derivative of a conjugation curve.** If `exp (t L) T exp (-t L)` commutes with `a` for
all real `t`, so does its derivative `L T - T L` at `0`. -/
theorem commute_of_forall_commute_conj {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {L T a : 𝔸}
    (hc : ∀ t : ℝ, Commute (exp (t • L) * T * exp (-(t • L))) a) :
    Commute (L * T - T * L) a := by
  let φ : 𝔸 →L[ℝ] 𝔸 := (ContinuousLinearMap.mul ℝ 𝔸).flip a - ContinuousLinearMap.mul ℝ 𝔸 a
  have hφ : ∀ M, φ M = M * a - a * M := fun M => rfl
  have h2 := φ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_exp_conj L T)
  have h3 : (φ ∘ fun t : ℝ => exp (t • L) * T * exp (-(t • L))) = fun _ => 0 := by
    funext t
    rw [Function.comp_apply, hφ, (hc t).eq, sub_self]
  rw [h3] at h2
  have h4 := h2.unique (hasDerivAt_const (0 : ℝ) (0 : 𝔸))
  rw [hφ, sub_eq_zero] at h4
  exact h4

/-- The data of the comparison: a star-stable reductive matrix group `G` with connected unitary
part and complex Lie algebra, a unitary element `d` of finite order normalizing `G`, and an
element `s ∈ G` with the same commutant as `d`. -/
structure Setting (n : ℕ) where
  /-- The group. -/
  G : Subgroup (GL (Fin n) ℂ)
  poly : IsPolynomiallyDefined G
  closed : IsClosed (G : Set (GL (Fin n) ℂ))
  conn : IsConnected (G : Set (GL (Fin n) ℂ))
  star_mem : ∀ g ∈ G, star g ∈ G
  unitary_conn : IsConnected ((G ⊓ unitaryUnits n : Subgroup (GL (Fin n) ℂ)) :
    Set (GL (Fin n) ℂ))
  smul_I : ∀ X ∈ lieSubmodule G closed, Complex.I • X ∈ lieSubmodule G closed
  /-- The unitary element of finite order. -/
  d : GL (Fin n) ℂ
  d_unitary : d ∈ unitaryUnits n
  /-- The order of `d`. -/
  m : ℕ
  m_pos : 0 < m
  d_pow : d ^ m = 1
  d_conj : ∀ g ∈ G, d * g * d⁻¹ ∈ G
  /-- The element whose centralizer is studied. -/
  s : GL (Fin n) ℂ
  s_mem : s ∈ G
  commute_s_iff : ∀ X : Matrix (Fin n) (Fin n) ℂ, Commute X (s : Matrix (Fin n) (Fin n) ℂ) ↔
    Commute X (d : Matrix (Fin n) (Fin n) ℂ)

namespace Setting

variable (S : Setting n)

/-- The unitary part `K = G ∩ U(n)`. -/
def K : Subgroup (GL (Fin n) ℂ) := S.G ⊓ unitaryUnits n

/-- The centralizer `Z = G ∩ Z(s)`. -/
def Z : Subgroup (GL (Fin n) ℂ) := S.G ⊓ Subgroup.centralizer {S.s}

/-- The identity component `G'` of `Z`. -/
def G' : Subgroup (GL (Fin n) ℂ) := identityComponent S.Z

theorem K_le_unitary : S.K ≤ unitaryUnits n := inf_le_right

theorem K_le : S.K ≤ S.G := inf_le_left

theorem isCompact_K : IsCompact (S.K : Set (GL (Fin n) ℂ)) := by
  refine isCompact_unitaryUnits.of_isClosed_subset ?_ (fun _ h => h.2)
  rw [K, Subgroup.coe_inf]
  exact S.closed.inter isClosed_unitaryUnits

theorem mem_Z {g : GL (Fin n) ℂ} : g ∈ S.Z ↔ g ∈ S.G ∧ g * S.s = S.s * g := by
  rw [Z, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]

theorem isClosed_Z : IsClosed (S.Z : Set (GL (Fin n) ℂ)) := isClosed_inf_centralizer S.closed S.s

theorem G'_le_Z : S.G' ≤ S.Z := identityComponent_le _

theorem G'_le : S.G' ≤ S.G := S.G'_le_Z.trans inf_le_left

theorem isClosed_G' : IsClosed (S.G' : Set (GL (Fin n) ℂ)) := isClosed_identityComponent S.isClosed_Z

/-- Commuting with `s` in the group is commuting with `d` in the matrix algebra. -/
theorem commute_d_iff_units {g : GL (Fin n) ℂ} :
    g * S.s = S.s * g ↔ Commute (g : 𝕄) (S.d : 𝕄) := by
  rw [← S.commute_s_iff]
  constructor
  · intro h
    exact congrArg Units.val h
  · intro h
    exact Units.ext h

/-- A matrix commuting with the unitary `d` has conjugate transpose commuting with `d`. -/
theorem commute_conjTranspose_d {X : 𝕄} (h : Commute X (S.d : 𝕄)) : Commute Xᴴ (S.d : 𝕄) := by
  have h1 : Commute Xᴴ (S.d : 𝕄)ᴴ := by
    have := h.star_star
    rwa [star_eq_conjTranspose, star_eq_conjTranspose] at this
  rw [← coe_inv_of_mem_unitaryUnits S.d_unitary] at h1
  exact Commute.units_inv_right_iff.mp h1

/-- `Z` is stable under conjugate transpose. -/
theorem star_mem_Z {g : GL (Fin n) ℂ} (hg : g ∈ S.Z) : star g ∈ S.Z := by
  rw [S.mem_Z] at hg ⊢
  refine ⟨S.star_mem g hg.1, S.commute_d_iff_units.mpr ?_⟩
  rw [Units.coe_star, star_eq_conjTranspose]
  exact S.commute_conjTranspose_d (S.commute_d_iff_units.mp hg.2)

/-- The normalizer of `Z` is stable under conjugate transpose. -/
theorem star_mem_normalizer {x : GL (Fin n) ℂ}
    (hx : x ∈ Subgroup.normalizer (S.Z : Set (GL (Fin n) ℂ))) :
    star x ∈ Subgroup.normalizer (S.Z : Set (GL (Fin n) ℂ)) := by
  have hxi : x⁻¹ ∈ Subgroup.normalizer (S.Z : Set (GL (Fin n) ℂ)) := Subgroup.inv_mem _ hx
  rw [Subgroup.mem_normalizer_iff] at hx hxi ⊢
  intro h
  have e : star x * h * (star x)⁻¹ = star (x⁻¹ * star h * x⁻¹⁻¹) := by
    simp only [star_mul, star_inv, star_star, inv_inv, mul_assoc]
  rw [e]
  constructor
  · intro hh
    exact S.star_mem_Z ((hxi _).mp (S.star_mem_Z hh))
  · intro hh
    have h1 := S.star_mem_Z hh
    rw [star_star] at h1
    have h2 := (hxi _).mpr h1
    have h3 := S.star_mem_Z h2
    rwa [star_star] at h3

/-- `G ∩ N(Z)` is polynomially defined. -/
theorem isPolynomiallyDefined_N :
    IsPolynomiallyDefined (S.G ⊓ Subgroup.normalizer (S.Z : Set (GL (Fin n) ℂ))) :=
  isPolynomiallyDefined_inf S.poly (isPolynomiallyDefined_normalizer _
    (isPolynomiallyDefined_inf S.poly (isPolynomiallyDefined_centralizer {S.s})))

/-- An element normalizing `Z` normalizes its identity component `G'`. -/
theorem normalizes_G' {g : GL (Fin n) ℂ}
    (hg : g ∈ Subgroup.normalizer (S.Z : Set (GL (Fin n) ℂ))) {h : GL (Fin n) ℂ}
    (hh : h ∈ S.G') : g * h * g⁻¹ ∈ S.G' := by
  let φ : S.Z → S.Z := fun z => ⟨g * z * g⁻¹, (Subgroup.mem_normalizer_iff.mp hg z).mp z.2⟩
  have hφ : Continuous φ :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have hφ1 : φ 1 = 1 := Subtype.ext (by simp [φ])
  obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hh
  have hz' : φ z ∈ connectedComponent (1 : S.Z) := by
    have := hφ.image_connectedComponent_subset (1 : S.Z) ⟨z, hz, rfl⟩
    rwa [hφ1] at this
  exact Subgroup.mem_map.mpr ⟨φ z, hz', rfl⟩

/-- An element of the Lie algebra of `G` commuting with `d` exponentiates into `G'`. -/
theorem expUnit_mem_G' {X : 𝕄} (hX : X ∈ lieSubmodule S.G S.closed)
    (hXd : Commute X (S.d : 𝕄)) : expUnit 𝕄 X ∈ S.G' := by
  have h : ∀ t : ℝ, expUnit 𝕄 (t • X) ∈ S.Z := by
    intro t
    rw [S.mem_Z]
    refine ⟨hX t, Units.ext ?_⟩
    rw [Units.val_mul, Units.val_mul, coe_expUnit]
    have hs : Commute (t • X) (S.s : 𝕄) := ((S.commute_s_iff X).mpr hXd).smul_left t
    exact hs.exp_left.eq
  have h1 := expUnit_smul_mem_identityComponent h 1
  rw [one_smul] at h1
  exact h1

/-- An element of the Lie algebra of `G` that is skew-Hermitian lies in the Lie algebra of
`K`. -/
theorem mem_lieK_of_skew {X : 𝕄} (hX : X ∈ lieSubmodule S.G S.closed) (hXs : Xᴴ = -X) :
    X ∈ lieSubmodule S.K S.isCompact_K.isClosed := fun t =>
  ⟨hX t, expUnit_mem_unitaryUnits (by rw [conjTranspose_smul, hXs, smul_neg, star_trivial])⟩

/-- The positive polar factor of `y ∈ G` is `exp (L / 2)` for the logarithm `L` of `y* y`, a
Hermitian element of the Lie algebra of `G` commuting with every unit that commutes with `y` and
`y*`; the unitary factor `y exp (-L / 2)` lies in `K`. -/
theorem exists_polar {y : GL (Fin n) ℂ} (hy : y ∈ S.G) :
    ∃ L : 𝕄, L ∈ lieSubmodule S.G S.closed ∧ L.IsHermitian ∧
      (∀ a : GL (Fin n) ℂ, Commute a y → Commute a (star y) → Commute (a : 𝕄) L) ∧
      y * (expUnit 𝕄 ((1 / 2 : ℝ) • L))⁻¹ ∈ S.K := by
  set P := star y * y with hPdef
  have hP : P.val.PosDef := posDef_star_mul_self y
  have hPG : P ∈ S.G := S.G.mul_mem (S.star_mem y hy) hy
  refine ⟨posLog P hP, posLog_mem_lieSubmodule S.poly S.closed hP hPG, posLog_isHermitian P hP,
    fun a h1 h2 => commute_posLog hP (h2.mul_right h1), ?_⟩
  set q := expUnit 𝕄 ((1 / 2 : ℝ) • posLog P hP) with hqdef
  have hqP : q = positivePower P hP (1 / 2) := by rw [hqdef, expUnit_smul_posLog]
  have hqG : q ∈ S.G := by rw [hqP]; exact positivePower_mem S.G S.poly P hP hPG _
  have hq : q.val.PosDef := by rw [hqP]; exact positivePower_posDef P hP _
  have hqstar : star q = q := star_eq_self_of_posDef hq
  have hqq : q * q = P := by rw [hqP]; exact positivePower_half_sq P hP
  refine ⟨S.G.mul_mem hy (S.G.inv_mem hqG), ?_⟩
  show y * q⁻¹ ∈ unitaryUnits n
  rw [mem_unitaryUnits, mem_unitaryGroup_iff']
  have h : star (y * q⁻¹) * (y * q⁻¹) = 1 := by
    rw [star_mul, star_inv, hqstar]
    calc q⁻¹ * star y * (y * q⁻¹) = q⁻¹ * (star y * y) * q⁻¹ := by simp only [mul_assoc]
      _ = 1 := by rw [← hPdef, ← hqq]; group
  have h' := congrArg Units.val h
  rwa [Units.val_mul, Units.coe_star, Units.val_one] at h'

/-- A matrix equal to `(-i) (i L)`. -/
theorem eq_neg_I_smul_I_smul (L : 𝕄) : L = (-Complex.I) • (Complex.I • L) := by
  rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- `i L` is skew-Hermitian for Hermitian `L`. -/
theorem conjTranspose_I_smul {L : 𝕄} (hL : L.IsHermitian) :
    (Complex.I • L)ᴴ = -(Complex.I • L) := by
  rw [conjTranspose_smul, hL.eq, Complex.star_def, Complex.conj_I, neg_smul]

/-- Units commuting with a matrix commuting with `d`: exponentials of matrices commuting with
`d` commute with `s` and `s*`. -/
theorem expUnit_commute_s {X : 𝕄} (hX : Commute X (S.d : 𝕄)) (t : ℝ) :
    Commute (expUnit 𝕄 (t • X)) S.s ∧ Commute (expUnit 𝕄 (t • X)) (star S.s) := by
  have h1 : Commute X (S.s : 𝕄) := (S.commute_s_iff X).mpr hX
  have h2 : Commute X ((star S.s : GL (Fin n) ℂ) : 𝕄) := by
    have h3 : Commute Xᴴ (S.s : 𝕄) := (S.commute_s_iff _).mpr (S.commute_conjTranspose_d hX)
    have h4 := h3.star_star
    rw [star_eq_conjTranspose, conjTranspose_conjTranspose] at h4
    rw [Units.coe_star]
    exact h4
  constructor
  · apply units_commute_iff.mpr
    rw [coe_expUnit]
    exact (h1.smul_left t).exp_left
  · apply units_commute_iff.mpr
    rw [coe_expUnit]
    exact (h2.smul_left t).exp_left

/-- **A torus of the centralizer.** There is a maximal commutative subspace `𝔱` of the Lie
algebra of `K` commuting with `d` and containing a regular element `H₀`: every element of the Lie
algebra of `K` commuting with `H₀` lies in `𝔱`. -/
theorem exists_torus : ∃ 𝔱 : Submodule ℝ 𝕄,
    IsMaximalCommutative (lieSubmodule S.K S.isCompact_K.isClosed) 𝔱 ∧
    (∀ T ∈ 𝔱, Commute T (S.d : 𝕄)) ∧
    ∃ H₀ ∈ 𝔱, ∀ X ∈ lieSubmodule S.K S.isCompact_K.isClosed, Commute H₀ X → X ∈ 𝔱 := by
  obtain ⟨L, hLG, hLh, hLc, huK⟩ := S.exists_polar S.s_mem
  set q := expUnit 𝕄 ((1 / 2 : ℝ) • L) with hqdef
  set u := S.s * q⁻¹ with hudef
  have hXL : ∀ X : 𝕄, Commute X (S.d : 𝕄) → Commute X L := by
    intro X hX
    apply Commute.symm
    apply commute_of_forall_commute_expUnit_smul
    intro t
    exact (hLc _ (S.expUnit_commute_s hX t).1 (S.expUnit_commute_s hX t).2).symm
  have hXu : ∀ X : 𝕄, Commute X (S.d : 𝕄) → Commute X (u : 𝕄) := by
    intro X hX
    have hXq : Commute X (q : 𝕄) := by
      rw [hqdef, coe_expUnit]
      exact ((hXL X hX).smul_right _).exp_right
    rw [hudef, Units.val_mul]
    exact ((S.commute_s_iff X).mpr hX).mul_right hXq.units_inv_right
  have hdK : ∀ k ∈ S.K, S.d * k * S.d⁻¹ ∈ S.K := fun k hk =>
    ⟨S.d_conj k hk.1, (unitaryUnits n).mul_mem ((unitaryUnits n).mul_mem S.d_unitary hk.2)
      ((unitaryUnits n).inv_mem S.d_unitary)⟩
  obtain ⟨𝔱, h𝔱, -, ⟨H₀, hH₀, hH₀θ, hreg⟩, Y, hY, hYu⟩ :=
    exists_fixed_torus S.K S.K_le_unitary S.isCompact_K S.unitary_conn S.d S.m_pos S.d_pow hdK
      huK (fun X _ hX => (hXu X (commute_of_conjLin_eq hX)).symm)
  refine ⟨𝔱, h𝔱, ?_, H₀, hH₀, hreg⟩
  have hH₀d : Commute H₀ (S.d : 𝕄) := commute_of_conjLin_eq hH₀θ
  have hIL : Complex.I • L ∈ 𝔱 :=
    hreg _ (S.mem_lieK_of_skew (S.smul_I L hLG) (conjTranspose_I_smul hLh))
      ((hXL H₀ hH₀d).smul_right Complex.I)
  intro T hT
  have hTu : Commute T (u : 𝕄) := by
    rw [← hYu, coe_expUnit]
    exact (h𝔱.commute T hT Y hY).exp_right
  have hTL : Commute T L := by
    rw [eq_neg_I_smul_I_smul L]
    exact (h𝔱.commute T hT _ hIL).smul_right _
  have hTq : Commute T (q : 𝕄) := by
    rw [hqdef, coe_expUnit]
    exact (hTL.smul_right _).exp_right
  have hs : (S.s : 𝕄) = (u : 𝕄) * (q : 𝕄) := by
    rw [← Units.val_mul, hudef, inv_mul_cancel_right]
  rw [← S.commute_s_iff, hs]
  exact hTu.mul_right hTq

/-- Elements of a maximal commutative subspace of the Lie algebra of `K` are skew-Hermitian. -/
theorem skew_of_mem {𝔱 : Submodule ℝ 𝕄}
    (h𝔱 : IsMaximalCommutative (lieSubmodule S.K S.isCompact_K.isClosed) 𝔱) {T : 𝕄}
    (hT : T ∈ 𝔱) : Tᴴ = -T :=
  conjTranspose_eq_neg_of_mem_lieAlgebra S.K_le_unitary (h𝔱.le hT)

/-- Elements of a subspace of the Lie algebra of `K` lie in the Lie algebra of `G`. -/
theorem mem_lieG_of_mem {𝔱 : Submodule ℝ 𝕄}
    (h𝔱 : IsMaximalCommutative (lieSubmodule S.K S.isCompact_K.isClosed) 𝔱) {T : 𝕄}
    (hT : T ∈ 𝔱) : T ∈ lieSubmodule S.G S.closed := fun t => (h𝔱.le hT t).1

/-- A matrix commuting with every skew-Hermitian `T ∈ 𝔱` has conjugate transpose commuting with
`𝔱`. -/
theorem commute_conjTranspose_of_commute {𝔱 : Submodule ℝ 𝕄}
    (h𝔱 : IsMaximalCommutative (lieSubmodule S.K S.isCompact_K.isClosed) 𝔱) {Y : 𝕄}
    (hY : ∀ T ∈ 𝔱, Commute Y T) : ∀ T ∈ 𝔱, Commute Yᴴ T := by
  intro T hT
  have h := (hY T hT).star_star
  rw [star_eq_conjTranspose, star_eq_conjTranspose, S.skew_of_mem h𝔱 hT] at h
  exact Commute.neg_right_iff.mp h

/-- **The centralizer of the torus in the Lie algebra.** An element of the Lie algebra of `G`
commuting with `𝔱` commutes with `d`: its skew-Hermitian and Hermitian parts lie in `𝔱`. -/
theorem commute_d_of_commute_torus {𝔱 : Submodule ℝ 𝕄}
    (h𝔱 : IsMaximalCommutative (lieSubmodule S.K S.isCompact_K.isClosed) 𝔱)
    (h𝔱d : ∀ T ∈ 𝔱, Commute T (S.d : 𝕄)) {Y : 𝕄} (hY : Y ∈ lieSubmodule S.G S.closed)
    (hYc : ∀ T ∈ 𝔱, Commute Y T) : Commute Y (S.d : 𝕄) := by
  have hYs : Yᴴ ∈ lieSubmodule S.G S.closed := conjTranspose_mem_lieSubmodule S.closed S.star_mem hY
  have hYsc := S.commute_conjTranspose_of_commute h𝔱 hYc
  have hA : Y - Yᴴ ∈ 𝔱 := by
    refine h𝔱.maximal _ (S.mem_lieK_of_skew (Submodule.sub_mem _ hY hYs) ?_)
      (fun T hT => (hYc T hT).sub_left (hYsc T hT))
    rw [conjTranspose_sub, conjTranspose_conjTranspose, neg_sub]
  have hB : Complex.I • (Y + Yᴴ) ∈ 𝔱 := by
    refine h𝔱.maximal _ (S.mem_lieK_of_skew (S.smul_I _ (Submodule.add_mem _ hY hYs)) ?_)
      (fun T hT => ((hYc T hT).add_left (hYsc T hT)).smul_left Complex.I)
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm,
      Complex.star_def, Complex.conj_I, neg_smul]
  have e : Y = (1 / 2 : ℂ) • ((Y - Yᴴ) + (-Complex.I) • (Complex.I • (Y + Yᴴ))) := by
    rw [← eq_neg_I_smul_I_smul]
    have h2 : (Y - Yᴴ) + (Y + Yᴴ) = (2 : ℂ) • Y := by rw [two_smul]; abel
    rw [h2, smul_smul]
    norm_num
  rw [e]
  exact ((h𝔱d _ hA).add_left ((h𝔱d _ hB).smul_left _)).smul_left _

/-- **The centralizer of the torus in the group.** An element of `G` commuting with `𝔱` lies in
`G'`. -/
theorem mem_G'_of_commute {𝔱 : Submodule ℝ 𝕄}
    (h𝔱 : IsMaximalCommutative (lieSubmodule S.K S.isCompact_K.isClosed) 𝔱)
    (h𝔱d : ∀ T ∈ 𝔱, Commute T (S.d : 𝕄)) {y : GL (Fin n) ℂ} (hy : y ∈ S.G)
    (hyc : ∀ T ∈ 𝔱, Commute (y : 𝕄) T) : y ∈ S.G' := by
  have hyc' : ∀ T ∈ 𝔱, Commute ((star y : GL (Fin n) ℂ) : 𝕄) T := by
    intro T hT
    rw [Units.coe_star, star_eq_conjTranspose]
    exact S.commute_conjTranspose_of_commute h𝔱 hyc T hT
  obtain ⟨L, hLG, hLh, hLc, huK⟩ := S.exists_polar hy
  have hunit : ∀ (a : GL (Fin n) ℂ) {T : 𝕄}, Commute (a : 𝕄) T → ∀ t : ℝ,
      Commute (expUnit 𝕄 (t • T)) a := by
    intro a T h t
    apply units_commute_iff.mpr
    rw [coe_expUnit]
    exact ((h.smul_right t).exp_right).symm
  have hTL : ∀ T ∈ 𝔱, Commute T L := by
    intro T hT
    apply Commute.symm
    apply commute_of_forall_commute_expUnit_smul
    intro t
    exact (hLc _ (hunit y (hyc T hT) t) (hunit _ (hyc' T hT) t)).symm
  have hIL : Complex.I • L ∈ 𝔱 :=
    h𝔱.maximal _ (S.mem_lieK_of_skew (S.smul_I L hLG) (conjTranspose_I_smul hLh))
      (fun T hT => (hTL T hT).symm.smul_left Complex.I)
  have hLd : Commute L (S.d : 𝕄) := by
    rw [eq_neg_I_smul_I_smul L]
    exact (h𝔱d _ hIL).smul_left _
  set q := expUnit 𝕄 ((1 / 2 : ℝ) • L) with hqdef
  have hqG' : q ∈ S.G' :=
    S.expUnit_mem_G' (Submodule.smul_mem _ _ hLG) (hLd.smul_left _)
  set u := y * q⁻¹ with hudef
  have huc : ∀ X ∈ 𝔱, Commute (u : 𝕄) X := by
    intro X hX
    have hqX : Commute (q : 𝕄) X := by
      rw [hqdef, coe_expUnit]
      exact ((hTL X hX).symm.smul_left _).exp_left
    rw [hudef, Units.val_mul]
    exact (hyc X hX).mul_left hqX.units_inv_left
  obtain ⟨Y, hY, hYu⟩ := exists_mem_expUnit_eq_of_commute isInvariantPositiveForm_traceForm
    S.K_le_unitary S.isCompact_K S.unitary_conn h𝔱 huK huc
  have huG' : u ∈ S.G' := by
    rw [← hYu]
    exact S.expUnit_mem_G' (S.mem_lieG_of_mem h𝔱 hY) (h𝔱d Y hY)
  have e : y = u * q := by rw [hudef, inv_mul_cancel_right]
  rw [e]
  exact S.G'.mul_mem huG' hqG'

/-- **Representatives normalizing the torus.** Every coset `x G'` with `x ∈ G ∩ N(Z)` contains
an element whose conjugation maps `𝔱` into itself. -/
theorem exists_mapsTo {𝔱 : Submodule ℝ 𝕄}
    (h𝔱 : IsMaximalCommutative (lieSubmodule S.K S.isCompact_K.isClosed) 𝔱)
    (h𝔱d : ∀ T ∈ 𝔱, Commute T (S.d : 𝕄)) {H₀ : 𝕄} (hH₀ : H₀ ∈ 𝔱)
    (hreg : ∀ X ∈ lieSubmodule S.K S.isCompact_K.isClosed, Commute H₀ X → X ∈ 𝔱)
    {x : GL (Fin n) ℂ} (hx : x ∈ S.G)
    (hxN : x ∈ Subgroup.normalizer (S.Z : Set (GL (Fin n) ℂ))) :
    ∃ g ∈ S.G', ∀ T ∈ 𝔱, conjLin (x * g) T ∈ 𝔱 := by
  -- the positive part `P = x* x` and its powers normalize `Z`
  have hxs : star x ∈ S.G ⊓ Subgroup.normalizer (S.Z : Set (GL (Fin n) ℂ)) :=
    ⟨S.star_mem x hx, S.star_mem_normalizer hxN⟩
  set P := star x * x with hPdef
  have hP : P.val.PosDef := posDef_star_mul_self x
  have hPN : P ∈ S.G ⊓ Subgroup.normalizer (S.Z : Set (GL (Fin n) ℂ)) :=
    Subgroup.mul_mem _ hxs ⟨hx, hxN⟩
  set L := posLog P hP with hLdef
  have hLG : L ∈ lieSubmodule S.G S.closed := posLog_mem_lieSubmodule S.poly S.closed hP hPN.1
  have hexpN : ∀ t : ℝ, expUnit 𝕄 (t • L) ∈ Subgroup.normalizer (S.Z : Set (GL (Fin n) ℂ)) := by
    intro t
    rw [hLdef, expUnit_smul_posLog]
    exact (positivePower_mem _ S.isPolynomiallyDefined_N P hP hPN t).2
  have hTG' : ∀ T ∈ 𝔱, ∀ r : ℝ, expUnit 𝕄 (r • T) ∈ S.G' := fun T hT r =>
    S.expUnit_mem_G' (Submodule.smul_mem _ _ (S.mem_lieG_of_mem h𝔱 hT)) ((h𝔱d T hT).smul_left r)
  -- `[L, T]` commutes with `s` for `T ∈ 𝔱`
  have hbr : ∀ T ∈ 𝔱, Commute (L * T - T * L) (S.s : 𝕄) := by
    intro T hT
    apply commute_of_forall_commute_conj
    intro t
    set e := expUnit 𝕄 (t • L) with hedef
    show Commute (conjLin e T) (S.s : 𝕄)
    have hZ : ∀ r : ℝ, expUnit 𝕄 (r • conjLin e T) ∈ S.Z := by
      intro r
      rw [← map_smul, expUnit_conjLin]
      exact (Subgroup.mem_normalizer_iff.mp (hexpN t) _).mp (S.G'_le_Z (hTG' T hT r))
    apply Commute.symm
    apply commute_of_forall_commute_expUnit_smul
    intro r
    have h := ((S.mem_Z).mp (hZ r)).2
    exact (congrArg Units.val h).symm
  -- `θ L - L` commutes with `𝔱`, hence with `d`
  have hθT : ∀ T ∈ 𝔱, conjLin S.d T = T := fun T hT => conjLin_eq_of_commute' (h𝔱d T hT)
  have hYc : ∀ T ∈ 𝔱, Commute (conjLin S.d L - L) T := by
    intro T hT
    have h1 : conjLin S.d (L * T - T * L) = L * T - T * L :=
      conjLin_eq_of_commute' ((S.commute_s_iff _).mp (hbr T hT))
    rw [map_sub, conjLin_mul, conjLin_mul, hθT T hT] at h1
    unfold Commute SemiconjBy
    rw [sub_mul, mul_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mp h1
  have hYG : conjLin S.d L - L ∈ lieSubmodule S.G S.closed :=
    Submodule.sub_mem _ (conjLin_mem_lieSubmodule S.closed S.d_conj hLG) hLG
  have hθY : conjLin S.d (conjLin S.d L - L) = conjLin S.d L - L :=
    conjLin_eq_of_commute' (S.commute_d_of_commute_torus h𝔱 h𝔱d hYG hYc)
  have hpow : ∀ k : ℕ, conjLin (S.d ^ k) L = L + (k : ℝ) • (conjLin S.d L - L) := by
    intro k
    induction k with
    | zero => rw [pow_zero, conjLin_one, Nat.cast_zero, zero_smul, add_zero]
    | succ k ih =>
      rw [pow_succ', conjLin_mul_left, ih, map_add, map_smul, hθY, Nat.cast_succ, add_smul,
        one_smul]
      abel
  have hY0 : conjLin S.d L - L = 0 := by
    have h := hpow S.m
    rw [S.d_pow, conjLin_one] at h
    have h' : (S.m : ℝ) • (conjLin S.d L - L) = 0 := by
      have := congrArg (· - L) h
      simp only [sub_self, add_sub_cancel_left] at this
      exact this.symm
    exact (smul_eq_zero.mp h').resolve_left (Nat.cast_ne_zero.mpr S.m_pos.ne')
  have hLd : Commute L (S.d : 𝕄) := commute_of_conjLin_eq (sub_eq_zero.mp hY0)
  -- the polar decomposition `x = u q` with `q ∈ G'`
  set q := expUnit 𝕄 ((1 / 2 : ℝ) • L) with hqdef
  have hqG' : q ∈ S.G' := S.expUnit_mem_G' (Submodule.smul_mem _ _ hLG) (hLd.smul_left _)
  have hqP : q = positivePower P hP (1 / 2) := by rw [hqdef, hLdef, expUnit_smul_posLog]
  have hq : q.val.PosDef := by rw [hqP]; exact positivePower_posDef P hP _
  have hqstar : star q = q := star_eq_self_of_posDef hq
  have hqq : q * q = P := by rw [hqP]; exact positivePower_half_sq P hP
  set u := x * q⁻¹ with hudef
  have huU : u ∈ unitaryUnits n := by
    rw [mem_unitaryUnits, mem_unitaryGroup_iff']
    have h : star (x * q⁻¹) * (x * q⁻¹) = 1 := by
      rw [star_mul, star_inv, hqstar]
      calc q⁻¹ * star x * (x * q⁻¹) = q⁻¹ * (star x * x) * q⁻¹ := by simp only [mul_assoc]
        _ = 1 := by rw [← hPdef, ← hqq]; group
    have h' := congrArg Units.val h
    rwa [Units.val_mul, Units.coe_star, Units.val_one] at h'
  have huK : u ∈ S.K := ⟨S.G.mul_mem hx (S.G.inv_mem (S.G'_le hqG')), huU⟩
  have huN : u ∈ Subgroup.normalizer (S.Z : Set (GL (Fin n) ℂ)) :=
    Subgroup.mul_mem _ hxN (Subgroup.inv_mem _ (Subgroup.le_normalizer (S.G'_le_Z hqG')))
  -- Hunt's conjugacy in `K' = G' ∩ U(n)`
  set K' := S.G' ⊓ unitaryUnits n with hK'def
  have hK'c : IsCompact (K' : Set (GL (Fin n) ℂ)) := by
    refine isCompact_unitaryUnits.of_isClosed_subset ?_ (fun _ h => h.2)
    rw [hK'def, Subgroup.coe_inf]
    exact S.isClosed_G'.inter isClosed_unitaryUnits
  have hK'K : K' ≤ S.K := inf_le_inf_right _ S.G'_le
  have h𝔱' : IsMaximalCommutative (lieSubmodule K' hK'c.isClosed) 𝔱 :=
    ⟨fun T hT t => ⟨hTG' T hT t, (h𝔱.le hT t).2⟩, h𝔱.commute,
      fun X hX hc => h𝔱.maximal X (fun t => hK'K (hX t)) hc⟩
  have huK' : ∀ k ∈ K', u⁻¹ * k * u⁻¹⁻¹ ∈ K' := fun k hk =>
    ⟨S.normalizes_G' (Subgroup.inv_mem _ huN) hk.1,
      (unitaryUnits n).mul_mem ((unitaryUnits n).mul_mem ((unitaryUnits n).inv_mem huU) hk.2)
        ((unitaryUnits n).inv_mem ((unitaryUnits n).inv_mem huU))⟩
  have hX : conjLin u⁻¹ H₀ ∈ lieSubmodule K' hK'c.isClosed :=
    conjLin_mem_lieSubmodule hK'c.isClosed huK' (h𝔱'.le hH₀)
  obtain ⟨k, hk, hkX⟩ :=
    exists_conj_mem_of_isCompact isInvariantPositiveForm_traceForm inf_le_right hK'c h𝔱' hX
  set v := k * u⁻¹ with hvdef
  have hvK : v ∈ S.K := S.K.mul_mem (hK'K hk) (S.K.inv_mem huK)
  have hvH : conjLin v H₀ ∈ 𝔱 := by
    rw [hvdef, conjLin_mul_left]
    exact hkX
  refine ⟨q⁻¹ * k⁻¹, S.G'.mul_mem (S.G'.inv_mem hqG') (S.G'.inv_mem hk.1), fun T hT => ?_⟩
  have e : x * (q⁻¹ * k⁻¹) = v⁻¹ := by rw [hvdef, hudef]; group
  rw [e]
  apply hreg
  · refine conjLin_mem_lieSubmodule S.isCompact_K.isClosed (fun g hg => ?_) (h𝔱.le hT)
    exact S.K.mul_mem (S.K.mul_mem (S.K.inv_mem hvK) hg) (S.K.inv_mem (S.K.inv_mem hvK))
  · have h1 : conjLin v⁻¹ (conjLin v H₀) = H₀ := by
      rw [← conjLin_mul_left, inv_mul_cancel, conjLin_one]
    rw [← h1]
    exact conjLin_commute _ (h𝔱.commute _ hvH T hT)

/-- **The separating map.** There is `Φ : GL_n(ℂ) → (Fin n → Fin n)` such that for `x, y` in
`G ∩ N(Z)`, `Φ x = Φ y` implies `x⁻¹ y ∈ G'`. -/
theorem exists_separating_map : ∃ Φ : GL (Fin n) ℂ → (Fin n → Fin n), ∀ x y : GL (Fin n) ℂ,
    x ∈ S.G → x ∈ Subgroup.normalizer (S.Z : Set (GL (Fin n) ℂ)) →
    y ∈ S.G → y ∈ Subgroup.normalizer (S.Z : Set (GL (Fin n) ℂ)) →
    Φ x = Φ y → x⁻¹ * y ∈ S.G' := by
  obtain ⟨𝔱, h𝔱, h𝔱d, H₀, hH₀, hreg⟩ := S.exists_torus
  obtain ⟨Φ₀, hΦ₀⟩ := OutFiniteWeights.exists_weight_map 𝔱 (fun T hT => S.skew_of_mem h𝔱 hT)
    h𝔱.commute
  have hrep : ∀ x : GL (Fin n) ℂ, ∃ g : GL (Fin n) ℂ, x ∈ S.G →
      x ∈ Subgroup.normalizer (S.Z : Set (GL (Fin n) ℂ)) →
      g ∈ S.G' ∧ ∀ T ∈ 𝔱, conjLin (x * g) T ∈ 𝔱 := by
    intro x
    by_cases h : x ∈ S.G ∧ x ∈ Subgroup.normalizer (S.Z : Set (GL (Fin n) ℂ))
    · obtain ⟨g, hg, hg'⟩ := S.exists_mapsTo h𝔱 h𝔱d hH₀ hreg h.1 h.2
      exact ⟨g, fun _ _ => ⟨hg, hg'⟩⟩
    · exact ⟨1, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose r hr using hrep
  refine ⟨fun x => Φ₀ (x * r x), fun x y hx hxN hy hyN hΦ => ?_⟩
  obtain ⟨hgx, hmx⟩ := hr x hx hxN
  obtain ⟨hgy, hmy⟩ := hr y hy hyN
  have h := hΦ₀ _ _ hmx hmy hΦ
  set w := (x * r x)⁻¹ * (y * r y) with hwdef
  have hwG : w ∈ S.G := S.G.mul_mem (S.G.inv_mem (S.G.mul_mem hx (S.G'_le hgx)))
    (S.G.mul_mem hy (S.G'_le hgy))
  have hwc : ∀ T ∈ 𝔱, Commute (w : 𝕄) T := by
    intro T hT
    have e1 : conjLin w T = T := by
      rw [hwdef, conjLin_mul_left, ← h T hT, ← conjLin_mul_left, inv_mul_cancel, conjLin_one]
    exact (commute_of_conjLin_eq e1).symm
  have hw := S.mem_G'_of_commute h𝔱 h𝔱d hwG hwc
  have e : x⁻¹ * y = r x * w * (r y)⁻¹ := by rw [hwdef]; group
  rw [e]
  exact S.G'.mul_mem (S.G'.mul_mem hgx hw) (S.G'.inv_mem hgy)

end Setting

end Langlands.Stabilization.Elliptic.OutFiniteTorus
