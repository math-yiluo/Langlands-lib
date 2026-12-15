import Langlands.Endoscopy.Classical.EvenOrthogonal
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Standard partial flags and block actions for the even orthogonal group

Rational point model of AGIKMS §1.2 in the coordinates of §A.3.
All the subgroups below sit in the full isometry group.
-/

noncomputable section
namespace Langlands.Endoscopy.EvenOrthogonal

/-- Positive dimensions of the selected common flag spaces. -/
structure Cuts (m : ℕ) where
  ends : Finset ℕ
  bounds : ∀ k ∈ ends, 0 < k ∧ k ≤ m

/-- The optional last step is one of the two rational split completions. -/
structure StandardFlag (m : ℕ) {F : Type*} [Field F] (d : Fˣ) where
  cuts : Cuts m
  wing : Option {r : F // r ^ 2 = d.val}

variable {m : ℕ} {F : Type*} [Field F] {d : Fˣ}

namespace Cuts
variable (c : Cuts m)

def last : ℕ := c.ends.sup id

def finish : Cuts (m + 1) where
  ends := insert (m + 1) c.ends
  bounds k hk := by
    rcases Finset.mem_insert.mp hk with rfl | h
    · exact ⟨Nat.succ_pos _, le_rfl⟩
    · exact ⟨(c.bounds k h).1, Nat.le_succ_of_le (c.bounds k h).2⟩

def start (b : c.ends) : ℕ := (c.ends.filter (· < b.val)).sup id

def width (b : c.ends) : ℕ := b.val - c.start b

abbrev Blocks (F : Type*) [Field F] :=
  (b : c.ends) → Matrix.GeneralLinearGroup (Fin (c.width b)) F

end Cuts

/-- Opposite common flag spaces on the right hyperbolic axes. -/
def oppositeFlag (m : ℕ) (F : Type*) [Field F] (k : ℕ) : Submodule F (Space m F) :=
  Submodule.span F {v | ∃ i : Fin m, i.val < k ∧ v = Pi.single (.inr (some i)) 1}

def oppositeCompletion (m : ℕ) (r : F) : Submodule F (Space m F) :=
  oppositeFlag m F m ⊔ Submodule.span F {Pi.single (.inl none) (-r) + Pi.single (.inr none) 1}

variable (m d)

def standardBorel : Subgroup (full m d) := (borel m d).map (special m d).subtype

/-- Intersection of the two opposite Borels in SO. -/
def standardTorus : Subgroup (full m d) :=
  standardBorel m d ⊓ ⨅ k : Fin (m + 1), (form m d).siegelParabolic (oppositeFlag m F k.val)

/-- The group `T` in §1.2. -/
def pairNormalizer : Subgroup (full m d) :=
  Subgroup.normalizer (standardTorus m d : Set (full m d)) ⊓
    Subgroup.normalizer (standardBorel m d : Set (full m d))

variable {m d}
namespace StandardFlag
variable (s : StandardFlag m d)

def eraseWing : StandardFlag m d := { s with wing := none }

def flip : StandardFlag m d :=
  { s with wing := s.wing.map fun r => ⟨-r.val, by rw [neg_sq, r.property]⟩ }

/-- The selected spaces, in their inclusion order. -/
def spaces : Set (Submodule F (Space m F)) :=
  (flag m F '' (s.cuts.ends : Set ℕ)) ∪ {V | ∃ r ∈ s.wing, V = completion m r.val}

def oppositeSpaces : Set (Submodule F (Space m F)) :=
  (oppositeFlag m F '' (s.cuts.ends : Set ℕ)) ∪
    {V | ∃ r ∈ s.wing, V = oppositeCompletion m r.val}

def connectedP : Subgroup (full m d) :=
  special m d ⊓ ⨅ V ∈ s.spaces, (form m d).siegelParabolic V

def connectedM : Subgroup (full m d) :=
  s.connectedP ⊓ ⨅ V ∈ s.oppositeSpaces, (form m d).siegelParabolic V

def Stable : Prop :=
  pairNormalizer m d ≤ Subgroup.normalizer (s.connectedP : Set (full m d))

/-- Test only `P°`, also when forming the extension of `M°`. -/
def extend (H : Subgroup (full m d)) : Subgroup (full m d) := by
  classical
  exact if s.Stable then H ⊔ pairNormalizer m d else H

def parabolic := s.extend s.connectedP

def levi := s.extend s.connectedM

end StandardFlag

namespace Cuts

/-- Simultaneous `A` and inverse-transpose action on dual hyperbolic frames.
The input vector is projected onto these frames by pairing. -/
def pairedAction {n : ℕ} (c : Cuts n) (d : Fˣ) (u v : ℕ → Space m F)
    (a : c.Blocks F) (x : Space m F) : Space m F :=
  ∑ b : c.ends, ∑ i : Fin (c.width b), ∑ j : Fin (c.width b),
    (((a b).val i j * pairing m d x (v (c.start b + j.val))) • u (c.start b + i.val) +
    (((a b)⁻¹).val j i * pairing m d x (u (c.start b + j.val))) • v (c.start b + i.val))

/-- At position `m`, use the preimages of the two middle axes of §A.3. -/
def leftAxis (m : ℕ) (r : F) (k : ℕ) : Space m F :=
  if h : k < m then Pi.single (.inl (some ⟨k,h⟩)) 1
  else Pi.single (.inl none) (1/2) + Pi.single (.inr none) (1/(2*r))

def rightAxis (m : ℕ) (r : F) (k : ℕ) : Space m F :=
  if h : k < m then Pi.single (.inr (some ⟨k,h⟩)) 1
  else Pi.single (.inl none) (1/2) + Pi.single (.inr none) (-1/(2*r))

variable (c : Cuts m)

/-- Put the smaller rational model after the last common cut. -/
def shift : Index (m - c.last) → Index m :=
  let f : Half (m - c.last) → Half m := Option.map fun i => ⟨c.last + i.val, by omega⟩
  Sum.map f f

def blockAction (a : c.Blocks F) (h : full (m - c.last) d) (x : Space m F) : Space m F :=
  c.pairedAction d (leftAxis m 0) (rightAxis m 0) a x +
    ∑ i : Index (m - c.last), Pi.single (c.shift i) (h.val (x ∘ c.shift) i)

/-- For the wing specified by `r`, all axes belong to paired GL blocks. -/
def wingAction (r : {r : F // r ^ 2 = d.val}) (a : c.finish.Blocks F)
    (x : Space m F) : Space m F :=
  c.finish.pairedAction d (leftAxis m r.val) (rightAxis m r.val) a x

end Cuts
end Langlands.Endoscopy.EvenOrthogonal
