import Langlands.Endoscopy.Real.ProductRealStart
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-! # The scalar centre in the mixed real construction -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField

namespace Langlands.Endoscopy.Real.ProductGlobalization

open NumberField Parameter CM

universe u v w
variable {s : Shape} {D : RealData.{w} s} {x : RealSum} {k : s.I → ℕ}

/-- Sum of the orthogonal plane half-weights, read on standard classes. -/
def scalarHalf (x : RealSum) : ℕ :=
  ((x.map readRow).map fun p => match p with
    | some (c, m) => if c = .orthogonal then m / 2 else 0
    | none => 0).sum

theorem Discrete.scalarHalf_eq (hx : Discrete D x k) :
    scalarHalf x = ∑ i : Orthogonal s, k i.val / 2 := by
  rw [scalarHalf, hx.read, Multiset.map_map]
  change (∑ i : s.I, if s.kind i = .orthogonal then k i / 2 else 0) = _
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) (fun i => k i / 2)

/-- Sum of the half-sum coordinates in increasing order. They begin at
zero in type D and at one in type C. -/
def Shape.rhoSum (s : Shape) : ℕ := ∑ j : Fin (s.NO / 2), (j.val + s.NO % 2)

/-- With no orthogonal plane the orthogonal side consists of at most two
lines, since a sign cannot occur twice. -/
theorem Discrete.no_plane_le_two (hx : Discrete D x k) [IsEmpty (Orthogonal s)] : s.NO ≤ 2 := by
  have line (i : OrthogonalSide s) : s.kind i.val = .line (s.kind i.val).detSign := by
    cases he : s.kind i.val with
    | line => rfl
    | orthogonal => exact isEmptyElim (α := Orthogonal s) ⟨i.val,he⟩
    | symplectic => exact (i.property he).elim
  have hzero (i : OrthogonalSide s) : k i.val = 0 := by
    have hw := hx.weights i.val
    rw [line i] at hw
    exact hw
  have he := (weightModel_iff _ _ _).mp hx.weightModel
  have hinj := (realSum_nodup_iff hx.weights).mp (he ▸ hx.distinct)
  have hd : Function.Injective fun i : OrthogonalSide s => (s.kind i.val).detSign := by
    intro i j h
    apply Subtype.ext
    apply hinj
    exact Prod.ext ((line i).trans ((congrArg Kind.line h).trans (line j).symm))
      ((hzero i).trans (hzero j).symm)
  have hr (i : OrthogonalSide s) : (s.rank i.val : ℕ) = 1 := by
    rw [Shape.rank, line i]; rfl
  rw [← card_OIndex, Fintype.card_sigma]
  simpa only [Fintype.card_fin, hr, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Fintype.card_units_int] using Fintype.card_le_of_injective _ hd

theorem Discrete.no_plane_rho (hx : Discrete D x k) [IsEmpty (Orthogonal s)] : s.rhoSum = 0 := by
  have h := hx.no_plane_le_two
  apply Finset.sum_eq_zero
  intro i _
  have hi := i.isLt
  omega

/-- A scalar test character on the unordered standard class. -/
def scalarCentre (s : Shape) {Z : Type w} [CommGroup Z] (a : Z →* ℂˣ) (x : RealSum) : Z →* ℂˣ :=
  a ^ scalarHalf x / a ^ s.rhoSum

/-- All planes see the same scalar. -/
def scalarChart (D : RealData s) (a : D.Z →* ℂˣ) (ha : a ^ 2 = 1) : CentreChart D where
  coord _ := a
  shift := a ^ s.rhoSum
  period := 2
  positive := by decide
  torsion _ := ha

variable (a : D.Z →* ℂˣ) (ha : a ^ 2 = 1)

theorem scalarChart_reads_iff : (scalarChart D a ha).Reads ↔
    ∀ (y : RealSum) (l : s.I → ℕ), Discrete D y l → D.centre y = scalarCentre s a y := by
  have eq (y : RealSum) (l : s.I → ℕ) (hy : Discrete D y l) :
      scalarCentre s a y = (scalarChart D a ha).weight l / (scalarChart D a ha).shift := by
    rw [scalarCentre, hy.scalarHalf_eq, CentreChart.weight]
    erw [Finset.prod_pow_eq_pow_sum]
    rfl
  exact ⟨fun h y l hy => (h y l hy).trans (eq y l hy).symm,
    fun h y l hy => (h y l hy).trans (eq y l hy)⟩

/-- Put the full shift on a single orthogonal plane if one is present. -/
def Shape.scalarResidues (s : Shape) (i : s.I) : ℕ :=
  if h : Nonempty (Orthogonal s) then
    if i = (Classical.choice h).val then s.rhoSum else 0
  else 0

theorem Discrete.scalar_solution (hx : Discrete D x k) :
    (∏ i : Orthogonal s, (scalarChart D a ha).coord i ^ s.scalarResidues i.val) /
      (scalarChart D a ha).shift = 1 := by
  have cancel (f g : D.Z →* ℂˣ) (h : f = g) : f / g = 1 := by
    subst g
    exact MonoidHom.ext fun z => div_self' (f z)
  apply cancel
  by_cases h : Nonempty (Orthogonal s)
  · let j := Classical.choice h
    rw [Finset.prod_eq_single j]
    · simp [Shape.scalarResidues, h, j, scalarChart]
    · intro i _ hi
      have hne : i.val ≠ (Classical.choice h).val := fun he => hi (Subtype.ext he)
      simp [Shape.scalarResidues, h, hne]
      exact pow_zero a
    · simp
  · let _ : IsEmpty (Orthogonal s) := not_nonempty_iff.mp h
    simp [scalarChart, hx.no_plane_rho]
    exact (pow_zero a).symm

/-- Starting from a single distinguished parameter, one common auxiliary
problem works for any two fields with the indicated corrections. -/
theorem Discrete.scalar_common (hx : Discrete D x k) (B : ℕ)
    (hs : DirectSumLStatement.{0}) (hc : D.AcceptsStandard)
    (hχ : ∀ (y : RealSum) (l : s.I → ℕ), Discrete D y l → D.centre y = scalarCentre s a y) :
    let P := (scalarChart D a ha).problem B s.scalarResidues hx hs hc 1
    ∀ {K : Type u} [Field K] [NumberField K] {L : Type v} [Field L] [NumberField L]
      (T : CentralTests s K) (U : CentralTests s L) (u₀ : InfinitePlace K) (t : InfinitePlace L),
      CommonScales P u₀ (T.corrected P u₀ 1) t (U.corrected P t 1) := by
  intro _ K _ _ L _ _ T U u₀ t
  exact (scalarChart D a ha).common_start B s.scalarResidues hx hs hc
    ((scalarChart_reads_iff a ha).mpr hχ) 1 (hx.scalar_solution a ha) T U u₀ t

end Langlands.Endoscopy.Real.ProductGlobalization
