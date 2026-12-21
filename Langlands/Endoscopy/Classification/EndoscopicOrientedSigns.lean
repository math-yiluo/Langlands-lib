import Langlands.Endoscopy.Classification.EndoscopicWeylSigns

/-! # Oriented split block rows for even orthogonal factors -/

namespace Langlands.Endoscopy.Classification.EndoscopicWeyl.Oriented
open Finset

/-- Lists run from the terminal block backwards. The flag `d` selects split type D.
Residual rank one is encoded by including a terminal singleton. At residual rank
zero the two orientations are distinguished only for terminal size at least two. -/
def parabolics (d : Bool) (r : ℕ) : Finset (List ℕ × Bool) :=
  (levis r ×ˢ univ).filter fun p =>
    (d = true → p.1.sum + 1 ≠ r) ∧
    (p.2 = true → d = true ∧ p.1.sum = r ∧ 1 < p.1.headD 0)

abbrev Parabolic (d : Bool) (r : ℕ) := ↥(parabolics d r)

/-- A terminal singleton in split type D can either be used with either
orientation or be left in the residual factor. -/
def lifts (d : Bool) (r : ℕ) (p : List ℕ × Bool) : Finset (Option Bool) :=
  if d = true ∧ p.1.sum = r ∧ p.1.headD 0 = 1 then univ else {some p.2}

/-- `none` leaves the singleton unused. -/
def used (a : List ℕ) (u : Option Bool) : List ℕ :=
  if u = none then a.tail else a

/-- When the ambient group has even sign parity and no residual coordinates,
its orientation records the sum of the two factor parities modulo two. -/
def orientation (d : Bool) (r : ℕ) (a : List ℕ) (u v : Option Bool) : Bool :=
  if d = true ∧ a.sum = r then u.getD false ^^ v.getD false else false

variable {d dp dn : Bool} {r rp rn : ℕ}

/-- One entry specifies an ordered target, one lift on each side, and a
split of the ambient blocks which induces those lifted target lists. -/
def Entry (a : Parabolic d r) (dp dn : Bool) (rp rn : ℕ) :=
  {z : (Parabolic dp rp × Parabolic dn rn) × (Option Bool × Option Bool) ×
        ↥(splits a.val.1) //
    z.2.1.1 ∈ lifts dp rp z.1.1.val ∧ z.2.1.2 ∈ lifts dn rn z.1.2.val ∧
    target z.2.2.val = (used z.1.1.val.1 z.2.1.1, used z.1.2.val.1 z.2.1.2) ∧
    orientation d r a.val.1 z.2.1.1 z.2.1.2 = a.val.2}

instance (a : Parabolic d r) : Fintype (Entry a dp dn rp rn) := by
  unfold Entry
  infer_instance

/-- Rows with orientation data. All three dimensions count blocks, including
each terminal singleton in the canonical parabolic coordinates. -/
def rows (d dp dn : Bool) (r rp rn : ℕ) :
    LeviSubdivision.Rows.{0,0,0} (Parabolic d r) (Parabolic dp rp × Parabolic dn rn) where
  Weyl a := Entry a dp dn rp rn
  target _ z := z.val.1
  ambient a := a.val.1.length
  endoscopic j := j.1.val.1.length + j.2.val.1.length

/-- Split dimension signs in the oriented block model. A type D ambient
system may have two split factors of full total rank or a rank gap of at
least two. In other ambient types any pair of flags is allowed. -/
def SignStatement : Prop :=
  ∀ (d dp dn : Bool) (r rp rn : ℕ), rp + rn ≤ r →
    (d = true → (rp + rn = r ∧ dp = true ∧ dn = true) ∨ rp + rn + 2 ≤ r) →
    (rows d dp dn r rp rn).Signs

end Langlands.Endoscopy.Classification.EndoscopicWeyl.Oriented
