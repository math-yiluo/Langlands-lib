import Langlands.Endoscopy.GenericIntertwining.ArchimedeanStableCharts

/-! The split residual plane and its reflected parameter. -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm
open Langlands.RealReductive Langlands.Shimura SelfDualBlocks EvenOrthogonal.MatrixModel
open SmoothModel
open scoped _root_.Matrix

variable (m : ℕ) (lab : Coord m → ℤ) (h : IsResidualPlane lab)
  (hd : IsSelfDual lab) (hm : Monotone lab)

/-- Orient the residual plane by the first middle coordinate. -/
def middlePlane (h : IsResidualPlane lab) (hd : IsSelfDual lab) (hm : Monotone lab) :
    ResidualPlane lab := by
  have hz : lab (mid m) = 0 := by
    have e := hd (mid m)
    rw [rev_mid, ← residual_mid m lab h hd hm] at e
    omega
  refine ⟨hd,mid m,by rw [rev_mid]; exact mid_ne_mid' m,hz,?_⟩
  obtain ⟨D⟩ := ResidualPlane.nonempty_of_even (m := m) hd h
  intro k hk
  rcases D.only (mid m) hz with he|he <;> rw [he]
  · exact D.only k hk
  · rw [Fin.rev_rev]
    exact (D.only k hk).symm

variable (K : Type*) [RCLike K] [IsModuleTopology ℝ (evenMat m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)
local notation "P" => FlagPair.pair (specialFlag m true K hp lab hd)
local notation "e" => stableTransport m true K lab hp hd (residual_mid m lab h hd hm)
local notation "D" => middlePlane m lab h hd hm
local notation "a" => mid m
local notation "b" => mid' m

/-- The distinguished split direction with entries 1 and -1 on the middle plane. -/
def middleDirection : (P).splitPart :=
  ⟨(D).direction K, (D).direction_mem (specialLie m true K hp) rfl rfl rfl
    (specialFlag m true K hp lab hd)⟩

local notation "Z" => middleDirection m lab h hd hm K hp

private theorem split_is_diag (X : (P).splitPart) : X.val.IsDiag := by
  let F := specialLie m true K hp
  have hf : F.FixedAxes := by
    intro i j _ hi _
    change i.rev = i at hi
    have he := congrArg Fin.val hi
    rw [Fin.val_rev] at he
    simp only [SplitBC.size] at he
    omega
  exact F.split_diagonal (specialFlag m true K hp lab hd) hf X.property

private theorem middle_diag (X : (P).splitPart) :
    ((e).split X).val = Matrix.diagonal (fun i => X.val.diag (Equiv.swap a b i)) := by
  have hx := split_is_diag m lab hd K hp X
  unfold stableTransport
  rw [Component.Realized.selfOuter_split, RealReductiveGroup.ad_apply]
  let u := monomial (Equiv.swap a b) (1 : Coord m → Kˣ)
  change u.val * X.val * (u⁻¹).val = _
  suffices hmul : u.val * X.val = Matrix.diagonal (fun i => X.val.diag (Equiv.swap a b i)) * u.val by
    rw [hmul, mul_assoc, Units.mul_inv, mul_one]
  conv_lhs => rw [← hx.diagonal_diag]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  unfold u
  rw [monomial_apply]
  split
  · rename_i hij
    rw [hij, Equiv.swap_apply_self, mul_comm]
  · rw [zero_mul, mul_zero]

private theorem middle_entries (X : (P).splitPart) :
    X.val b b = -X.val a a ∧ (RCLike.re (X.val a a) : K) = X.val a a := by
  let F := specialLie m true K hp
  have hx := (F.mem X.val).mp ((P).splitPart_le X.property) a a
  change X.val (mid m).rev (mid m).rev * 1 + 1 * X.val a a = 0 at hx
  rw [rev_mid, mul_one, one_mul] at hx
  have hy := (P).dagger_eq _ X.property
  rw [F.dagger] at hy
  change X.valᴴ = X.val at hy
  exact ⟨eq_neg_of_add_eq_zero_left hx, RCLike.conj_eq_iff_re.mp
    (congrArg (fun A : evenMat m K => A a a) hy)⟩

include h hm

theorem middle_direction_left : (Z).val a a = 1 := by
  change (D).direction K a a = 1
  simp [ResidualPlane.direction, ResidualPlane.weight, middlePlane, rev_mid, mid_ne_mid']

theorem middle_direction_right : (Z).val b b = -1 := by
  rw [(middle_entries m lab hd K hp Z).1, middle_direction_left m lab h hd hm K hp]

theorem middle_direction_ne : (Z) ≠ 0 := by
  intro he
  have hx := middle_direction_left m lab h hd hm K hp
  rw [he] at hx
  exact zero_ne_one hx

theorem middle_split (X : (P).splitPart) :
    (e).split X = X - (2 * RCLike.re (X.val a a)) • (Z) := by
  obtain ⟨hr,hl⟩ := middle_entries m lab hd K hp X
  have hx := split_is_diag m lab hd K hp X
  apply Subtype.ext
  rw [middle_diag m lab h hd hm K hp, Submodule.coe_sub, Submodule.coe_smul_of_tower]
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply]
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.diag_apply, RCLike.real_smul_eq_coe_mul,
      RCLike.ofReal_mul, RCLike.ofReal_ofNat, hl]
    by_cases hi : i = a
    · rw [hi, Equiv.swap_apply_left, middle_direction_left m lab h hd hm K hp, hr]
      ring
    by_cases hj : i = b
    · rw [hj, Equiv.swap_apply_right, middle_direction_right m lab h hd hm K hp, hr]
      ring
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
    have hz : (Z).val i i = 0 := by
      change (D).direction K i i = 0
      simp [ResidualPlane.direction, ResidualPlane.weight, middlePlane, rev_mid, hi, hj]
    rw [hz, mul_zero, sub_zero]
  · have hz : (Z).val i j = 0 := Matrix.diagonal_apply_ne _ hij
    rw [Matrix.diagonal_apply_ne _ hij, hx hij, hz, smul_zero, sub_zero]

theorem middle_split_neg : (e).split (Z) = -(Z) := by
  rw [middle_split m lab h hd hm K hp, middle_direction_left m lab h hd hm K hp,
    RCLike.one_re, mul_one, two_smul]
  abel

theorem middle_parameter_iff (ν : (P).ComplexDual) : (e).parameter ν = ν ↔ ν (Z) = 0 := by
  constructor
  · intro hn
    have hZ : ν ((e).split (Z)) = ν (Z) := DFunLike.congr_fun hn (Z)
    rw [middle_split_neg m lab h hd hm K hp, map_neg] at hZ
    exact neg_eq_self.mp hZ
  · intro hn
    apply DFunLike.ext
    intro X
    rw [Component.Outer.parameter_apply, middle_split m lab h hd hm K hp,
      map_sub, map_smul, hn, smul_zero, sub_zero]

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
