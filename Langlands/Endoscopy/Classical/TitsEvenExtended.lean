import Langlands.Endoscopy.Classical.TitsEvenAction

/-! # The pinned Levi action on the disconnected Levis of `O_{2m+2}` -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Even

open GenericIntertwining Tempered
open EvenOrthogonal (Cuts StandardFlag)
open EvenOrthogonal.MatrixModel (points standardParabolic)
open EvenOrthogonal.MatrixModel.Comparison (specialEquiv)
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ} {d : F.Carrierˣ}

/-- Conjugation by `g` in `GL_{2m+2}(F)` carries the element `y · ε ^ b` of the extended Levi
of `s`, where `y` has coordinates `(x, h)` in the block chart `es`, to the element of the
extended Levi of `t` whose connected factor has coordinates `B.act x` and the conjugate of
`h` by `ε ^ z` in the block chart `et`, followed by the same factor `ε ^ b`. -/
def ExtendedBlockConjugates {s t : StandardFlag m d}
    (es : (s.cuts.Blocks F.Carrier × points (m - s.cuts.last) d) ≃ₜ* (standardParabolic F s).M)
    (et : (t.cuts.Blocks F.Carrier × points (m - t.cuts.last) d) ≃ₜ* (standardParabolic F t).M)
    (B : BlockMap s.cuts t.cuts) (z : ZMod 2) (e : s.cuts.last = t.cuts.last)
    (ε g : GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier) : Prop :=
  ∀ (x : s.cuts.Blocks F.Carrier) (h : EvenOrthogonal.special (m - s.cuts.last) d) (b : Bool),
    g * ((es (x, specialEquiv _ d h)).val.val * (if b then ε else 1)) * g⁻¹ =
      (et (B.act (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) (one_mul 1) x,
        specialEquiv _ d (cast (congrArg (fun j => ↥(EvenOrthogonal.special (m - j) d)) e)
          (evenResidualAction z h)))).val.val * (if b then ε else 1)

/-- Conjugation by `g` in `GL_{2m+2}(F)` carries the element `y · ε ^ b`, where `y` has
coordinates `x` in the wing chart `es`, to the element whose connected factor has coordinates
`B.act x` in the wing chart `et`, followed by the same factor `ε ^ b`. -/
def ExtendedWingConjugates {c c' : Cuts m} {w w' : {w : F.Carrier // w ^ 2 = d.val}}
    (es : c.finish.Blocks F.Carrier ≃ₜ*
      (standardParabolic F (⟨c, some w⟩ : StandardFlag m d)).M)
    (et : c'.finish.Blocks F.Carrier ≃ₜ*
      (standardParabolic F (⟨c', some w'⟩ : StandardFlag m d)).M)
    (B : BlockMap c.finish c'.finish) (ε g : GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier) :
    Prop :=
  ∀ x (b : Bool), g * ((es x).val.val * (if b then ε else 1)) * g⁻¹ =
    (et (B.act (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) (one_mul 1) x)).val.val *
      (if b then ε else 1)

/-- The Levi `fullM s` of `O_{2m+2}` is the Levi of `SO_{2m+2}` of `s`, adjoined with the
reflection `ε` exactly when there is no wing or the last cut is `m`. Every element of
`O_{2m+2}` whose matrix in the split coordinates of a root of `d` is the pinned matrix of a
signed permutation fixing the last axis commutes with `ε`. Consequently the prescribed lifts
between flags with extended Levis act on the extended Levis, on block charts and on wing
charts after the last cut `m`, by the signed block action on the connected factor and fix the
factor `ε ^ b`; at the last cut `m` this is the action on the residual `O_2`. -/
def ExtendedActionStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ),
    ∃ ε : fullPoints m d, (ε : GeneralLinear _ F.Carrier).val = epsilonMatrix m ∧
      (∀ (s : StandardFlag m d) (h : fullPoints m d), h ∈ fullM s ↔
        ∃ x : points m d, x ∈ (standardParabolic F s).M ∧ ∃ b : Bool,
          (b = true → s.wing = none ∨ s.cuts.last = m) ∧
          (h : GeneralLinear _ F.Carrier) = x.val * (if b then ε.val else 1)) ∧
      ∀ (K : Type v) [Field K] [CharZero K] [Algebra F.Carrier K] (r : K)
        (hr : r ^ 2 = algebraMap F.Carrier K d),
        (∀ a : Signed (m + 1), (∀ i : Fin (m + 1), i.val + 1 = m + 1 → a.perm i = i) →
          ∀ g : fullPoints m d, (fullFrame m d r hr).read g = matrix .even K a →
            g * ε = ε * g) ∧
        (∀ s t : StandardFlag m d, s.wing = none ∨ s.cuts.last = m →
          t.wing = none ∨ t.cuts.last = m →
          ∀ es, IsEvenBlockChart F s es → ∀ et, IsEvenBlockChart F t et →
          ∀ (B : BlockMap s.cuts t.cuts) (z : ZMod 2) (a : Signed (m + 1))
            (ha : Corresponds B z a) (g : fullPoints m d),
            (fullFrame m d r hr).read g = matrix .even K a →
            ExtendedBlockConjugates F es et B z ha.1 ε.val g.val) ∧
        ∀ (c c' : Cuts m) (w w' : {w : F.Carrier // w ^ 2 = d.val}) (o : ZMod 2),
          c.last = m → algebraMap F.Carrier K w.val = r →
          w'.val = (if o = 0 then w.val else -w.val) →
          ∀ es, IsEvenWingChart F c w es → ∀ et, IsEvenWingChart F c' w' et →
          ∀ (B : BlockMap c.finish c'.finish) (a : Signed (m + 1)), Corresponds B 0 a →
            (∀ i : Fin (m + 1), i.val + 1 = m + 1 → a.perm i = i) →
            ∀ g : fullPoints m d, (fullFrame m d r hr).read g =
                matrix .even K (if o = 0 then a else (swapLast (m + 1)).comp a) →
              ExtendedWingConjugates F es et B ε.val g.val

end Langlands.Endoscopy.ClassicalTits.Even
