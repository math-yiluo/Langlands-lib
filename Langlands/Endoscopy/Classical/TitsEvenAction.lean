import Langlands.Endoscopy.Classical.TitsEvenFull
import Langlands.Endoscopy.Classical.TitsBlocks
import Langlands.Endoscopy.Tempered.EvenSignedLiftStatement

/-! # Signed block maps and the pinned Levi action in type D -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Even

open GenericIntertwining Tempered
open EvenOrthogonal (Cuts StandardFlag)
open EvenOrthogonal.MatrixModel (points standardParabolic)
open EvenOrthogonal.MatrixModel.Comparison (specialEquiv)
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v

section Coordinates

variable {F : Type u} [Field F] {K : Type v} [Field K] [Algebra F K] {m : ℕ} {d : Fˣ}

open Classical in
/-- The cuts of the GL blocks of the Levi of `s` among the `m + 1` axes. The last axis lies in
a GL block, and `s.cuts.finish` is used, when `s` has a wing or when `d` is a square and the
last cut is `m`; otherwise `s.cuts.widen` is used, followed by the residual axes. -/
def chartCuts (s : StandardFlag m d) : Cuts (m + 1) :=
  if s.wing.isSome ∨ (IsSquare d.val ∧ s.cuts.last = m) then s.cuts.finish else s.cuts.widen

open Classical in
/-- The sign change of the last axis when the wing of `s` is the root `-r`, else the
identity. -/
def turn (s : StandardFlag m d) (r : K) : Signed (m + 1) :=
  if Turned s r then swapLast (m + 1) else Signed.identity (m + 1)

open Classical in
/-- `1` when the wing of `s` is the root `-r`, else `0`. -/
def turnParity (s : StandardFlag m d) (r : K) : ZMod 2 := if Turned s r then 1 else 0

end Coordinates

/-- Type D relative action on GL blocks and residual axes: the GL blocks move by `B`; the
residual axes from `c.last` on are fixed, and only the last one changes sign, exactly when
`z ≠ 0`. A nonzero `z` requires a residual axis. -/
def Corresponds {k n : ℕ} {c d : Cuts k} (B : BlockMap c d) (z : ZMod 2) (a : Signed n) :
    Prop :=
  c.last = d.last ∧ (z ≠ 0 → c.last < n) ∧ B.Matches a ∧
    ∀ i : Fin n, c.last ≤ i.val → a.perm i = i ∧ (a.flip i = true ↔ i.val + 1 = n ∧ z ≠ 0)

/-- Exact correspondence between relative signed permutations and signed block maps for any
two standard flags, in the split coordinates of a root `r` of `d`. After removing the sign
changes `turn` of the last axis at turned wings, a relative signed permutation corresponds to
a unique signed block map between `chartCuts` and a unique residual sign. The number of its
sign changes is even exactly when the block parity, the residual sign and the two turns add
up to zero. -/
def RangeStatement : Prop :=
  ∀ (F : Type u) [Field F] [NeZero (2 : F)] (K : Type v) [Field K] [NeZero (2 : K)]
    [Algebra F K] (m : ℕ) (d : Fˣ) (r : K), r ^ 2 = algebraMap F K d →
    ∀ s t : StandardFlag m d,
      (∀ a : Signed (m + 1), (level s r).Relative (level t r) a →
        ∃! Bz : BlockMap (chartCuts s) (chartCuts t) × ZMod 2,
          Corresponds Bz.1 Bz.2 ((turn t r).comp (a.comp (turn s r)))) ∧
      (∀ (B : BlockMap (chartCuts s) (chartCuts t)) (z : ZMod 2),
        (chartCuts s).last = (chartCuts t).last → (z ≠ 0 → (chartCuts s).last < m + 1) →
        ∃! a : Signed (m + 1), Corresponds B z ((turn t r).comp (a.comp (turn s r)))) ∧
      ∀ (B : BlockMap (chartCuts s) (chartCuts t)) (z : ZMod 2) (a : Signed (m + 1)),
        Corresponds B z ((turn t r).comp (a.comp (turn s r))) →
        (level s r).Relative (level t r) a ∧
          (Even a.flips.card ↔ B.parity + z + turnParity s r + turnParity t r = 0)

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ} {d : F.Carrierˣ}

/-- Conjugation by `g` in `GL_{2m+2}(F)` carries the element of the block chart `es` with
coordinates `(x, h)` to the element of the block chart `et` with coordinates `B.act x` and the
conjugate of `h` by `ε ^ z`. -/
def BlockConjugates {s t : StandardFlag m d}
    (es : (s.cuts.Blocks F.Carrier × points (m - s.cuts.last) d) ≃ₜ* (standardParabolic F s).M)
    (et : (t.cuts.Blocks F.Carrier × points (m - t.cuts.last) d) ≃ₜ* (standardParabolic F t).M)
    (B : BlockMap s.cuts t.cuts) (z : ZMod 2) (e : s.cuts.last = t.cuts.last)
    (g : GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier) : Prop :=
  ∀ (x : s.cuts.Blocks F.Carrier) (h : EvenOrthogonal.special (m - s.cuts.last) d),
    g * (es (x, specialEquiv _ d h)).val.val * g⁻¹ =
      (et (B.act (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) (one_mul 1) x,
        specialEquiv _ d (cast (congrArg (fun j => ↥(EvenOrthogonal.special (m - j) d)) e)
          (evenResidualAction z h)))).val.val

/-- Conjugation by `g` in `GL_{2m+2}(F)` carries the element of the wing chart `es` with
coordinates `x` to the element of the wing chart `et` with coordinates `B.act x`. -/
def WingConjugates {c c' : Cuts m} {w w' : {w : F.Carrier // w ^ 2 = d.val}}
    (es : c.finish.Blocks F.Carrier ≃ₜ*
      (standardParabolic F (⟨c, some w⟩ : StandardFlag m d)).M)
    (et : c'.finish.Blocks F.Carrier ≃ₜ*
      (standardParabolic F (⟨c', some w'⟩ : StandardFlag m d)).M)
    (B : BlockMap c.finish c'.finish) (g : GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier) :
    Prop :=
  ∀ x, g * (es x).val.val * g⁻¹ =
    (et (B.act (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) (one_mul 1) x)).val.val

/-- The prescribed matrices of signed permutations corresponding to signed block maps lie in
`O_{2m+2}`, in `SO_{2m+2}` exactly at even total parity, and act on the Levi charts by the
signed block action: the pinned GL inverse transpose on flipped blocks and the residual
reflection `ε ^ z`. Between wing charts of opposite wings the last axis also changes sign. On
one flag this gives the connected lifts required by `IsEvenBlockLift` and, at even parity,
by `IsEvenWingLift`. -/
def ActionStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
    (K : Type v) [Field K] [CharZero K] [Algebra F.Carrier K] (r : K)
    (hr : r ^ 2 = algebraMap F.Carrier K d),
    (∀ s t : StandardFlag m d, s.wing = none ∨ s.cuts.last = m →
      t.wing = none ∨ t.cuts.last = m →
      ∀ es, IsEvenBlockChart F s es → ∀ et, IsEvenBlockChart F t et →
      ∀ (B : BlockMap s.cuts t.cuts) (z : ZMod 2) (a : Signed (m + 1))
        (ha : Corresponds B z a),
        ∃ g : fullPoints m d, (fullFrame m d r hr).read g = matrix .even K a ∧
          (g ∈ special m d ↔ B.parity + z = 0) ∧ BlockConjugates F es et B z ha.1 g.val) ∧
    (∀ (c c' : Cuts m) (w w' : {w : F.Carrier // w ^ 2 = d.val}) (o : ZMod 2),
      algebraMap F.Carrier K w.val = r → w'.val = (if o = 0 then w.val else -w.val) →
      ∀ es, IsEvenWingChart F c w es → ∀ et, IsEvenWingChart F c' w' et →
      ∀ (B : BlockMap c.finish c'.finish) (a : Signed (m + 1)), Corresponds B 0 a →
        ∃ g : fullPoints m d,
          (fullFrame m d r hr).read g =
            matrix .even K (if o = 0 then a else (swapLast (m + 1)).comp a) ∧
          (g ∈ special m d ↔ B.parity + o = 0) ∧ WingConjugates F es et B g.val) ∧
    (∀ s : StandardFlag m d, s.wing = none ∨ s.cuts.last = m →
      ∀ e, IsEvenBlockChart F s e → ∀ D : SignedBlocks s.cuts.width,
        ∃ (a : Signed (m + 1)) (g : Lift (standardParabolic F s) (standardParabolic F s)),
          Corresponds (BlockMap.ofSelf D) D.parity a ∧ (level s r).Relative (level s r) a ∧
          Even a.flips.card ∧ (frame m d r hr).read g.rep = matrix .even K a ∧
          IsEvenBlockLift F s e D g) ∧
    ∀ (c : Cuts m) (w : {w : F.Carrier // w ^ 2 = d.val}),
      algebraMap F.Carrier K w.val = r →
      ∀ e, IsEvenWingChart F c w e → ∀ D : SignedBlocks c.finish.width, D.parity = 0 →
        ∃ (a : Signed (m + 1)) (g : Lift (standardParabolic F (⟨c, some w⟩ : StandardFlag m d))
            (standardParabolic F (⟨c, some w⟩ : StandardFlag m d))),
          Corresponds (BlockMap.ofSelf D) 0 a ∧
          (level (⟨c, some w⟩ : StandardFlag m d) r).Relative (level ⟨c, some w⟩ r) a ∧
          Even a.flips.card ∧ (frame m d r hr).read g.rep = matrix .even K a ∧
          IsEvenWingLift F c w e D g

end Langlands.Endoscopy.ClassicalTits.Even
