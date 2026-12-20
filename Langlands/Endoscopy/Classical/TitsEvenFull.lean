import Langlands.Endoscopy.Classical.TitsEven
import Langlands.Endoscopy.Classical.EvenOrthogonalLeviStatement

/-! # The full even orthogonal group and its determinant minus one component -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits

open GenericIntertwining
open EvenOrthogonal (Cuts StandardFlag)
open EvenOrthogonal.MatrixModel (points standardParabolic cells basis gramUnit mid' coord)
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v

namespace Even

variable {F : Type u} [Field F] [NeZero (2 : F)] {K : Type v} [Field K] [NeZero (2 : K)]
  [Algebra F K] {m : ℕ} {d : Fˣ}

variable (m d) in
/-- The full isometry group `O_{2m+2}` of `EvenOrthogonal.form m d`, as a subgroup of
`GL_{2m+2}(F)` in the coordinates of `points m d`. -/
def fullPoints : Subgroup (GeneralLinear (SplitBC.size .sp (m + 1)) F) :=
  UnitaryGroup.ofForm (AlgHom.id F F) (gramUnit m d : Matrix _ _ F)

variable (m d) in
/-- The special orthogonal group `points m d` inside `fullPoints m d`. -/
def special : Subgroup (fullPoints m d) := (points m d).comap (fullPoints m d).subtype

variable (m) in
/-- The matrix of the reflection `EvenOrthogonal.epsilon`: the sign change of the coordinate
`m + 1`, the trace-zero direction of the binary plane. -/
def epsilonMatrix : Matrix (Fin (SplitBC.size .sp (m + 1))) (Fin (SplitBC.size .sp (m + 1))) F :=
  Matrix.diagonal fun y => if y = mid' m then -1 else 1

/-- The flag whose stabilizer in `O_{2m+2}` is the standard parabolic of `s`. A wing after
the last cut `m` defines the same parabolic of `SO_{2m+2}` as the flag without it, which
the reflection `ε` normalizes; that flag is used. -/
def stableFlag (s : StandardFlag m d) : StandardFlag m d :=
  if s.cuts.last = m then s.eraseWing else s

/-- The standard parabolic of `s` and its parts in `O_{2m+2}`: the matrices of
`fullPoints m d` in the conjugate by `basis` of the block parabolic, Levi and unipotent
radical of the label shape of `stableFlag s`. -/
def fullP (s : StandardFlag m d) : Subgroup (fullPoints m d) :=
  (Aubert.General.conjugateSubgroup (basis (stableFlag s))
    ((SelfDualBlocks.shape (SplitBC.cutLabel .sp (cells (stableFlag s)))).parabolic F)).comap
      (fullPoints m d).subtype

def fullM (s : StandardFlag m d) : Subgroup (fullPoints m d) :=
  (Aubert.General.conjugateSubgroup (basis (stableFlag s))
    ((SelfDualBlocks.shape (SplitBC.cutLabel .sp (cells (stableFlag s)))).leviSubgroup F)).comap
      (fullPoints m d).subtype

def fullN (s : StandardFlag m d) : Subgroup (fullPoints m d) :=
  (Aubert.General.conjugateSubgroup (basis (stableFlag s))
    ((SelfDualBlocks.shape
      (SplitBC.cutLabel .sp (cells (stableFlag s)))).unipotentSubgroup F)).comap
      (fullPoints m d).subtype

variable (m d) in
/-- `O_{2m+2}` in the split coordinates of the root `r`, with connected component
`SO_{2m+2}` and both components allowed. -/
def fullFrame (r : K) (hr : r ^ 2 = algebraMap F K d) :
    Frame .even (m + 1) K (fullPoints m d) where
  read g := ((splitting m d r hr)⁻¹ : GeneralLinear _ K).val *
    (g.val.val.map (algebraMap F K)) * (splitting m d r hr).val
  connected := special m d
  both := true

/-- The level of `s`, recording whether the Levi of `O_{2m+2}` contains `ε`: exactly when
there is no wing or the wing follows the last cut `m`. -/
def fullLevel (s : StandardFlag m d) (r : K) : Levi .even (m + 1) :=
  { level s r with extended := s.wing.isNone || decide (s.cuts.last = m) }

end Even

namespace Even

/-- The matrix group `fullPoints m d` is the full isometry group `EvenOrthogonal.full m d` of
the rational model in the coordinates `coord m`. The isomorphism carries
`EvenOrthogonal.special m d` to `special m d`, the reflection `EvenOrthogonal.epsilon m d` to
the matrix `epsilonMatrix m`, and the parabolic and Levi subgroups `s.parabolic` and `s.levi`
of the full group to `fullP s` and `fullM s`. -/
def FullComparisonStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ),
    ∃ e : EvenOrthogonal.full m d ≃* fullPoints m d,
      (∀ (g : EvenOrthogonal.full m d) (i j : EvenOrthogonal.Index m),
        (e g).val.val (coord m i) (coord m j) = EvenOrthogonal.matrix g i j) ∧
      (EvenOrthogonal.special m d).map e.toMonoidHom = special m d ∧
      (e (EvenOrthogonal.epsilon m d)).val.val = epsilonMatrix m ∧
      ∀ s : StandardFlag m d,
        s.parabolic.map e.toMonoidHom = fullP s ∧ s.levi.map e.toMonoidHom = fullM s

/-- The parabolic, Levi and unipotent parts of each standard flag form a parabolic of the
p-adic group `O_{2m+2}`. -/
def FullParabolicStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
    (s : StandardFlag m d),
    Aubert.General.IsSemidirectDecomposition (fullP s) (fullM s) (fullN s) ∧
      IsClosed (fullN s : Set (fullPoints m d))

/-- The standard parabolic of `s` in `O_{2m+2}`. -/
def fullParabolic (h : FullParabolicStatement.{u}) {p : ℕ} [Fact p.Prime]
    (F : PadicField.{u} p) {m : ℕ} {d : F.Carrierˣ} (s : StandardFlag m d) :
    Parabolic (fullPoints m d) where
  P := fullP s
  M := fullM s
  N := fullN s
  split := (h F m d s).1
  closed := (h F m d s).2

/-- The reflection `ε` lies in `O_{2m+2}` outside `SO_{2m+2}`, has order two and lies in
the Levi of every flag whose Levi is extended; in the split coordinates of any root of
`d` it is the exchange of the two middle axes, the factor `componentMatrix` of the
representatives of outer Weyl elements. -/
def EpsilonStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ),
    ∃ ε : fullPoints m d, (ε : GeneralLinear _ F.Carrier).val = epsilonMatrix m ∧
      ε ∉ special m d ∧ ε ^ 2 = 1 ∧
      (∀ s : StandardFlag m d, s.wing = none ∨ s.cuts.last = m → ε ∈ fullM s) ∧
      ∀ (K : Type v) [Field K] [CharZero K] [Algebra F.Carrier K] (r : K)
        (hr : r ^ 2 = algebraMap F.Carrier K d),
        (fullFrame m d r hr).read ε = componentMatrix K .even (swapLast (m + 1)) ∧
        (fullFrame m d r hr).read ε = matrix .even K (swapLast (m + 1))

/-- Actual split central cocharacters, exact range and transport of the standard Levis of
the p-adic group `O_{2m+2}`. The Levis are those of `fullM`; only the Levis enter the
transport. -/
def FullGeometryStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
    (K : Type v) [Field K] [CharZero K] [Algebra F.Carrier K] (r : K)
    (hr : r ^ 2 = algebraMap F.Carrier K d) (s : StandardFlag m d)
    (D : Parabolic (fullPoints m d)), D.M = fullM s →
    let A := fullFrame m d r hr
    A.Realizes (fullLevel s r) D F.Carrier ∧ A.Exhausts (fullLevel s r) D F.Carrier ∧
    ∀ (t : StandardFlag m d) (E : Parabolic (fullPoints m d)), E.M = fullM t →
      A.Transport (fullLevel s r) (fullLevel t r) D E

/-- The rational elements of `O_{2m+2}` carrying the connected Levi of `s` to that of `t`
are, modulo the connected Levi of `s`, exactly the matrices of the relative signed
permutations, of either parity. -/
def FullClassifiesStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
    (K : Type v) [Field K] [CharZero K] [Algebra F.Carrier K] (r : K)
    (hr : r ^ 2 = algebraMap F.Carrier K d) (s t : StandardFlag m d)
    (D E : Parabolic (fullPoints m d)), D.M = fullM s → E.M = fullM t →
    (fullFrame m d r hr).Classifies (fullLevel s r) (fullLevel t r) D E

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ} {d : F.Carrierˣ}
  {K : Type v} [Field K] [CharZero K] [Algebra F.Carrier K] {r : K}

/-- Specialize the product constructor to the standard parabolics of `O_{2m+2}`. The
relative elements may lie in either component; the lifts transport the full Levis. -/
def fullCorrection (hp : ProductStatement.{u, v, u}) (hf : FullParabolicStatement.{u})
    (hg : FullGeometryStatement.{u, v}) (hr : r ^ 2 = algebraMap F.Carrier K d)
    (s t q : StandardFlag m d) (a z : Signed (m + 1))
    (ha : (fullLevel s r).FullRelative (fullLevel t r) a)
    (hz : (fullLevel t r).FullRelative (fullLevel q r) z) :=
  product hp (hg F m d K r hr s (fullParabolic hf F s) rfl).1
    (hg F m d K r hr t (fullParabolic hf F t) rfl).1.2.1
    (hg F m d K r hr q (fullParabolic hf F q) rfl).1.2.1
    ((hg F m d K r hr s (fullParabolic hf F s) rfl).2.2 t (fullParabolic hf F t) rfl)
    ((hg F m d K r hr t (fullParabolic hf F t) rfl).2.2 q (fullParabolic hf F q) rfl)
    ((hg F m d K r hr s (fullParabolic hf F s) rfl).2.2 q (fullParabolic hf F q) rfl)
    a z (fun _ h => absurd h (by simp [fullFrame])) (fun _ h => absurd h (by simp [fullFrame]))
    ha hz

end Even
end Langlands.Endoscopy.ClassicalTits
