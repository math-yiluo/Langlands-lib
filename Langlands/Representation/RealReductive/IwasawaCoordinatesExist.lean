import Langlands.Representation.RealReductive.IwasawaDecompositionProof
import Langlands.Representation.RealReductive.IwasawaLieAlgebra
import Langlands.Representation.RealReductive.SphericalFunction

/-!
# Existence of Iwasawa coordinates

Every real reductive group has a maximal abelian subspace `𝔞` of `𝔭` and an element of `𝔞`
whose centralizer in `𝔤` is the centralizer of `𝔞`, so `RealReductiveGroup.IwasawaCoordinates`
is nonempty.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace Langlands.RealReductive

section Abstract

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- A vector in a subspace and in its orthogonal complement is zero. -/
private theorem eq_zero_of_mem_of_mem_orthogonal {K : Submodule ℝ V} {v : V} (hv : v ∈ K)
    (hv' : v ∈ Kᗮ) : v = 0 :=
  inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hv hv')

/-- For commuting symmetric operators `A` and `B` on a finite-dimensional real inner product
space there is `t ≠ 0` with `ker (A + t B) ≤ ker A ⊓ ker B`. -/
theorem exists_ker_add_smul_le_inf {A B : V →ₗ[ℝ] V} (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) (hAB : Commute A B) :
    ∃ t : ℝ, t ≠ 0 ∧ LinearMap.ker (A + t • B) ≤ LinearMap.ker A ⊓ LinearMap.ker B := by
  set W : Submodule ℝ V := (LinearMap.ker A)ᗮ with hW
  have hBA (v : V) : A (B v) = B (A v) := by
    simpa using congrArg (fun T : V →ₗ[ℝ] V => T v) hAB.eq
  -- `A` and `B` preserve `W`.
  have hAW {w : V} (hw : w ∈ W) : A w ∈ W := by
    rw [hW, Submodule.mem_orthogonal]
    intro u hu
    rw [← hA u w, LinearMap.mem_ker.mp hu, inner_zero_left]
  have hBW {w : V} (hw : w ∈ W) : B w ∈ W := by
    rw [hW, Submodule.mem_orthogonal]
    intro u hu
    rw [← hB u w]
    exact Submodule.inner_right_of_mem_orthogonal
      (LinearMap.mem_ker.mpr (by rw [hBA, LinearMap.mem_ker.mp hu, map_zero])) hw
  -- `A` is injective on `W`, hence bounded below there.
  have hker : LinearMap.ker (A ∘ₗ W.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    exact Subtype.ext (eq_zero_of_mem_of_mem_orthogonal (LinearMap.mem_ker.mpr hw) w.2)
  obtain ⟨K, -, hK⟩ := (A ∘ₗ W.subtype).exists_antilipschitzWith hker
  set b : ℝ := ‖LinearMap.toContinuousLinearMap B‖ with hb
  have hBle (v : V) : ‖B v‖ ≤ b * ‖v‖ := by
    have := (LinearMap.toContinuousLinearMap B).le_opNorm v
    rwa [LinearMap.coe_toContinuousLinearMap'] at this
  have hb0 : 0 ≤ b := norm_nonneg _
  set t : ℝ := 1 / (2 * ((K : ℝ) * b + 1)) with ht
  have hden : 0 < 2 * ((K : ℝ) * b + 1) := by positivity
  have ht0 : 0 < t := by positivity
  have htKb : t * ((K : ℝ) * b) ≤ 1 / 2 := by
    rw [ht, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_nonneg K.coe_nonneg hb0]
  -- `A + t B` is injective on `W`.
  have hinjW {w : V} (hw : w ∈ W) (h0 : A w + t • B w = 0) : w = 0 := by
    have h1 : ‖w‖ ≤ K * ‖A w‖ := by
      simpa using hK.le_mul_norm (map_zero _) (⟨w, hw⟩ : W)
    have h2 : A w = -(t • B w) := eq_neg_of_add_eq_zero_left h0
    have h3 : ‖A w‖ ≤ t * (b * ‖w‖) := by
      rw [h2, norm_neg, norm_smul, Real.norm_of_nonneg ht0.le]
      exact mul_le_mul_of_nonneg_left (hBle w) ht0.le
    have h4 : ‖w‖ ≤ ‖w‖ / 2 := by
      calc ‖w‖ ≤ K * ‖A w‖ := h1
        _ ≤ K * (t * (b * ‖w‖)) := mul_le_mul_of_nonneg_left h3 K.coe_nonneg
        _ = (t * ((K : ℝ) * b)) * ‖w‖ := by ring
        _ ≤ (1 / 2) * ‖w‖ := mul_le_mul_of_nonneg_right htKb (norm_nonneg _)
        _ = ‖w‖ / 2 := by ring
    exact norm_eq_zero.mp (by linarith [norm_nonneg w])
  refine ⟨t, ht0.ne', fun v hv => ?_⟩
  obtain ⟨v₀, hv₀, w, hw, rfl⟩ := (LinearMap.ker A).exists_add_mem_mem_orthogonal v
  have hAv₀ : A v₀ = 0 := LinearMap.mem_ker.mp hv₀
  have hsum : t • B v₀ + (A w + t • B w) = 0 := by
    have := LinearMap.mem_ker.mp hv
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, hAv₀] at this
    rw [← this]
    abel
  have hx₁ : t • B v₀ ∈ LinearMap.ker A := by
    rw [LinearMap.mem_ker, map_smul, hBA, hAv₀, map_zero, smul_zero]
  have hx₂ : A w + t • B w ∈ W := W.add_mem (hAW hw) (W.smul_mem t (hBW hw))
  have hx₁W : t • B v₀ ∈ W := by
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact W.neg_mem hx₂
  have h₁ : t • B v₀ = 0 := eq_zero_of_mem_of_mem_orthogonal hx₁ hx₁W
  have h₂ : A w + t • B w = 0 := by rw [h₁, zero_add] at hsum; exact hsum
  have hw0 : w = 0 := hinjW hw h₂
  have hBv₀ : B v₀ = 0 := by
    rcases smul_eq_zero.mp h₁ with h | h
    · exact absurd h ht0.ne'
    · exact h
  subst hw0
  rw [add_zero]
  exact ⟨hv₀, LinearMap.mem_ker.mpr hBv₀⟩

/-- For a linear family `φ` of pairwise commuting symmetric operators on a finite-dimensional
real inner product space there is a member whose kernel is contained in the kernel of every
member: one whose kernel has least dimension. -/
theorem exists_ker_le_of_isSymmetric_of_commute {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E →ₗ[ℝ] V →ₗ[ℝ] V) (hsym : ∀ e, (φ e).IsSymmetric)
    (hcomm : ∀ e e', Commute (φ e) (φ e')) :
    ∃ e₀ : E, ∀ e : E, LinearMap.ker (φ e₀) ≤ LinearMap.ker (φ e) := by
  classical
  have hP : ∃ n : ℕ, ∃ e : E, Module.finrank ℝ (LinearMap.ker (φ e)) = n := ⟨_, 0, rfl⟩
  obtain ⟨e₀, he₀⟩ := Nat.find_spec hP
  have hmin (e : E) : Nat.find hP ≤ Module.finrank ℝ (LinearMap.ker (φ e)) :=
    Nat.find_min' hP ⟨e, rfl⟩
  refine ⟨e₀, fun e => ?_⟩
  obtain ⟨t, -, ht⟩ := exists_ker_add_smul_le_inf (hsym e₀) (hsym e) (hcomm e₀ e)
  have hφ : φ (e₀ + t • e) = φ e₀ + t • φ e := by rw [map_add, map_smul]
  have h1 : Module.finrank ℝ (LinearMap.ker (φ (e₀ + t • e))) ≤
      Module.finrank ℝ (LinearMap.ker (φ e₀) ⊓ LinearMap.ker (φ e) : Submodule ℝ V) := by
    rw [hφ]
    exact Submodule.finrank_mono ht
  have h2 : Module.finrank ℝ (LinearMap.ker (φ e₀) ⊓ LinearMap.ker (φ e) : Submodule ℝ V) ≤
      Module.finrank ℝ (LinearMap.ker (φ e₀)) := Submodule.finrank_mono inf_le_left
  have h3 := hmin (e₀ + t • e)
  have heq : (LinearMap.ker (φ e₀) ⊓ LinearMap.ker (φ e) : Submodule ℝ V) =
      LinearMap.ker (φ e₀) :=
    Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
  rw [← heq]
  exact inf_le_right

end Abstract

namespace RealReductiveGroup

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The Lie algebra has a maximal abelian subspace of `𝔭`. -/
theorem exists_isMaximalAbelianSubspace :
    ∃ a : LieSubalgebra ℝ R.lieAlgebra, R.IsMaximalAbelianSubspace a := by
  let S : Set (LieSubalgebra ℝ R.lieAlgebra) :=
    {b | b.toSubmodule ≤ R.pSpace ∧ IsLieAbelian b}
  have hbot : (⊥ : LieSubalgebra ℝ R.lieAlgebra) ∈ S := by
    refine ⟨?_, ⟨fun x y => ?_⟩⟩
    · intro x hx
      rw [LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_bot] at hx
      rw [hx]
      exact R.pSpace.zero_mem
    · have hx := x.2
      rw [LieSubalgebra.mem_bot] at hx
      ext
      simp [hx]
  obtain ⟨a, haS, hmax⟩ := (wellFounded_gt (α := LieSubalgebra ℝ R.lieAlgebra)).has_min S
    ⟨⊥, hbot⟩
  exact ⟨a, haS, fun b hb hab => (eq_of_le_of_not_lt hab (hmax b hb)).ge⟩

/-- A maximal abelian subspace of `𝔭` contains an element whose centralizer in the Lie
algebra is the centralizer of the subspace. -/
theorem exists_isRestrictedRegular (a : LieSubalgebra ℝ R.lieAlgebra)
    (ha : R.IsMaximalAbelianSubspace a) : ∃ H : a, R.IsRestrictedRegular a H := by
  let B := involutionTraceForm R.dagger
  have hpos (X : R.lieAlgebra) (hX : X ≠ 0) : 0 < B (X : 𝔸) X :=
    involutionTraceForm_self_pos R.dagger_isPositive (by
      intro h
      exact hX (Subtype.ext h))
  let core : InnerProductSpace.Core ℝ R.lieAlgebra :=
    { inner := fun X Y => B (X : 𝔸) Y
      conj_inner_symm := fun X Y => involutionTraceForm_comm R.dagger Y X
      re_inner_nonneg := fun X => by
        by_cases hX : X = 0
        · subst X
          change 0 ≤ B 0 0
          simp
        · exact (hpos X hX).le
      add_left := fun X Y Z => by
        change B ((X : 𝔸) + Y) Z = B X Z + B Y Z
        rw [map_add, LinearMap.add_apply]
      smul_left := fun X Y r => by
        change B (r • (X : 𝔸)) Y = r * B X Y
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      definite := fun X hX => by
        by_contra h
        exact (hpos X h).ne' hX }
  let := core.toNormedAddCommGroup
  let := InnerProductSpace.ofCore
    (show PreInnerProductSpace.Core ℝ R.lieAlgebra from inferInstance)
  let φ : a →ₗ[ℝ] R.lieAlgebra →ₗ[ℝ] R.lieAlgebra :=
    (LieAlgebra.ad ℝ R.lieAlgebra : R.lieAlgebra →ₗ[ℝ] Module.End ℝ R.lieAlgebra) ∘ₗ
      a.toSubmodule.subtype
  have hφ (X : a) (Y : R.lieAlgebra) : φ X Y = ⁅(X : R.lieAlgebra), Y⁆ := rfl
  have hsym (X : a) : (φ X).IsSymmetric := by
    have hXp : (X : R.lieAlgebra) ∈ R.pSpace := ha.1.1 X.2
    intro Y Z
    change B ((X : 𝔸) * Y - Y * X) Z = B Y ((X : 𝔸) * Z - Z * X)
    have h := R.mem_pSpace.mp hXp
    simp only [map_sub, LinearMap.sub_apply, B]
    rw [involutionTraceForm_mul_left R.dagger (X : 𝔸) (Y : 𝔸) (Z : 𝔸),
      involutionTraceForm_mul_right R.dagger (X : 𝔸) (Y : 𝔸) (Z : 𝔸), h]
  have hcomm (X Y : a) : Commute (φ X) (φ Y) := by
    have hab : ⁅(X : R.lieAlgebra), (Y : R.lieAlgebra)⁆ = 0 := by
      have := ha.1.2
      have : ⁅X, Y⁆ = 0 := trivial_lie_zero a a X Y
      simpa using congrArg Subtype.val this
    refine LinearMap.ext fun Z => ?_
    change ⁅(X : R.lieAlgebra), ⁅(Y : R.lieAlgebra), Z⁆⁆ =
      ⁅(Y : R.lieAlgebra), ⁅(X : R.lieAlgebra), Z⁆⁆
    rw [leibniz_lie, hab, zero_lie, zero_add]
  obtain ⟨H, hH⟩ := exists_ker_le_of_isSymmetric_of_commute φ hsym hcomm
  refine ⟨H, fun Y => ⟨fun hY X => ?_, fun hY => hY H⟩⟩
  have hYker : Y ∈ LinearMap.ker (φ H) := LinearMap.mem_ker.mpr hY
  exact LinearMap.mem_ker.mp (hH X hYker)

/-- Iwasawa coordinates from a maximal abelian subspace and a regular element in it. -/
def iwasawaCoordinatesOf (a : LieSubalgebra ℝ R.lieAlgebra) (ha : R.IsMaximalAbelianSubspace a)
    (H : a) (hH : R.IsRestrictedRegular a H) : R.IwasawaCoordinates :=
  { split := a
    isMaximalAbelian := ha
    direction := H
    isRegular := hH
    homeomorph := ((iwasawaDecomposition 𝔸 G R a ha H hH).1).choose
    homeomorph_eq_iwasawaMap := ((iwasawaDecomposition 𝔸 G R a ha H hH).1).choose_spec }

/-- Every real reductive group has Iwasawa coordinates. -/
theorem nonempty_iwasawaCoordinates : Nonempty R.IwasawaCoordinates := by
  obtain ⟨a, ha⟩ := R.exists_isMaximalAbelianSubspace
  obtain ⟨H, hH⟩ := R.exists_isRestrictedRegular a ha
  exact ⟨R.iwasawaCoordinatesOf a ha H hH⟩

end RealReductiveGroup

end Langlands.RealReductive
