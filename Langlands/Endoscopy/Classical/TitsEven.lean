import Langlands.Endoscopy.Classical.TitsProduct
import Langlands.Endoscopy.Classical.TitsSplitBC
import Langlands.Endoscopy.Classical.EvenOrthogonalJacquetCell

/-! # Quasi-split even special orthogonal coordinates for Tits lifts -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits

open GenericIntertwining
open EvenOrthogonal (Cuts StandardFlag)
open EvenOrthogonal.MatrixModel (points standardParabolic cells wingBasis)
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v

namespace Even

variable {F : Type u} [Field F] [NeZero (2 : F)] {K : Type v} [Field K] [NeZero (2 : K)]
  [Algebra F K] {m : ℕ} {d : Fˣ}

omit [NeZero (2 : F)] [NeZero (2 : K)] in
theorem root_ne_zero {r : K} (hr : r ^ 2 = algebraMap F K d) : r ≠ 0 := by
  rintro rfl
  rw [zero_pow two_ne_zero, eq_comm, map_eq_zero_iff _ (algebraMap F K).injective] at hr
  exact d.ne_zero hr

variable (m d) in
/-- The split coordinates over `K` attached to the root `r` of `d`: the wing basis of `r`. -/
def splitting (r : K) (hr : r ^ 2 = algebraMap F K d) :
    GeneralLinear (SplitBC.size .sp (m + 1)) K :=
  wingBasis m r (root_ne_zero hr)

variable (m d) in
/-- The quasi-split group `SO_{2m+2}` read in the split coordinates of the root `r`,
where the form is the antidiagonal matrix of ones. The whole group is connected. -/
def frame (r : K) (hr : r ^ 2 = algebraMap F K d) : Frame .even (m + 1) K (points m d) where
  read g := ((splitting m d r hr)⁻¹ : GeneralLinear _ K).val *
    (g.val.val.map (algebraMap F K)) * (splitting m d r hr).val
  connected := ⊤
  both := false

/-- The wing of the flag maps to the opposite root `-r` in `K`. -/
def Turned (s : StandardFlag m d) (r : K) : Prop :=
  ∃ w ∈ s.wing, algebraMap F K w.1 = -r

open Classical in
/-- The dominant level of the flag `s` in the split coordinates of `r`: minus the cut labels
of `cells s` on the first `m + 1` axes, with the last sign changed when the wing of `s` is
the opposite root. The Galois generator is the last sign change exactly when `d` is not a
square. -/
def level (s : StandardFlag m d) (r : K) : Levi .even (m + 1) where
  level i := (if i.val = m ∧ Turned s r then 1 else -1) *
    SplitBC.cutLabel .sp (cells s) (SplitBC.row .sp i)
  galois := if IsSquare d.val then Signed.identity (m + 1) else swapLast (m + 1)
  extended := false

end Even

namespace Even

/-- Actual split central cocharacters, exact range and transport of the standard Levis of
the quasi-split `SO_{2m+2}`, in the split coordinates of a root of `d`. -/
def GeometryStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
    (K : Type v) [Field K] [CharZero K] [Algebra F.Carrier K] (r : K)
    (hr : r ^ 2 = algebraMap F.Carrier K d) (s : StandardFlag m d),
    let A := frame m d r hr
    let D := standardParabolic F s
    A.Realizes (level s r) D F.Carrier ∧ A.Exhausts (level s r) D F.Carrier ∧
    ∀ t : StandardFlag m d, A.Transport (level s r) (level t r) D (standardParabolic F t)

/-- The rational elements of `SO_{2m+2}` carrying the standard Levi of `s` to that of `t`
are, modulo the Levi of `s`, exactly the matrices of the relative signed permutations with
an even number of sign changes. -/
def ClassifiesStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
    (K : Type v) [Field K] [CharZero K] [Algebra F.Carrier K] (r : K)
    (hr : r ^ 2 = algebraMap F.Carrier K d) (s t : StandardFlag m d),
    (frame m d r hr).Classifies (level s r) (level t r) (standardParabolic F s)
      (standardParabolic F t)

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ} {d : F.Carrierˣ}
  {K : Type v} [Field K] [CharZero K] [Algebra F.Carrier K] {r : K}

/-- Specialize the product constructor to the standard parabolics of `SO_{2m+2}`. -/
def correction (hp : ProductStatement.{u, v, u}) (hg : GeometryStatement.{u, v})
    (hr : r ^ 2 = algebraMap F.Carrier K d) (s t q : StandardFlag m d) (a z : Signed (m + 1))
    (ha : (level s r).Relative (level t r) a) (hz : (level t r).Relative (level q r) z)
    (ea : Even a.flips.card) (ez : Even z.flips.card) :=
  product hp (hg F m d K r hr s).1 (hg F m d K r hr t).1.2.1 (hg F m d K r hr q).1.2.1
    ((hg F m d K r hr s).2.2 t) ((hg F m d K r hr t).2.2 q) ((hg F m d K r hr s).2.2 q)
    a z (fun _ _ => ea) (fun _ _ => ez) ⟨ha, rfl, by simp [level]⟩ ⟨hz, rfl, by simp [level]⟩

end Even
end Langlands.Endoscopy.ClassicalTits
