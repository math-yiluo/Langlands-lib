import Langlands.Endoscopy.Classical.TitsRootAction
import Langlands.Endoscopy.GenericIntertwining.WeylProduct

/-! # From split coordinates to products of actual Weyl lifts -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits

open GenericIntertwining

universe u v w

/-- Matrix coordinates over a splitting field, with connected component and
permission to use the determinant minus one component of even orthogonal type. -/
structure Frame (k : Kind) (n : ℕ) (K : Type v) [Field K] (G : Type w) [Group G] where
  read : G → Square k n K
  connected : Subgroup G
  both : Bool

namespace Frame

variable {k : Kind} {n : ℕ} {K : Type v} [Field K] {G : Type w} [Group G]
  (A : Frame k n K G) (L M : Levi k n) [TopologicalSpace G] (D E : Parabolic G)

def Allows (a : Signed n) : Prop := k = .even → A.both = false → Even a.flips.card

def Faithful : Prop :=
  Function.Injective A.read ∧ A.read 1 = 1 ∧ ∀ g h, A.read (g * h) = A.read g * A.read h

def Carries (g : G) : Prop := ∀ h : G, h ∈ D.M ↔ g * h * g⁻¹ ∈ E.M

def CarriesConnected (g : G) : Prop :=
  ∀ h : G, h ∈ D.M ⊓ A.connected ↔ g * h * g⁻¹ ∈ E.M ⊓ A.connected

/-- Geometric transport for one ordered pair. -/
def Transport : Prop :=
  ∀ a : Signed n, A.Allows a → L.Relative M a →
    ∃ g : G, A.read g = matrix k K a ∧ A.CarriesConnected D E g ∧
      (g ∈ A.connected ↔ ¬ outside k a) ∧ (Carries D E g ↔ L.FullRelative M a)

variable {A L M D E}

/-- Choose the prescribed matrix in the rational group. -/
def lift (h : A.Transport L M D E) (a : Signed n) (ha : A.Allows a)
    (hf : L.FullRelative M a) : Lift D E :=
  ⟨(h a ha hf.1).choose, (h a ha hf.1).choose_spec.2.2.2.mpr hf⟩

theorem read_lift (h : A.Transport L M D E) (a : Signed n) (ha : A.Allows a)
    (hf : L.FullRelative M a) : A.read (lift h a ha hf).rep = matrix k K a :=
  (h a ha hf.1).choose_spec.1

variable (F : Type u) [Field F] [Algebra F K] (A L D)

/-- The indicated cocharacter is rational, lands in the connected center,
and takes `-1` into the center of the whole source Levi. -/
def Represents (x : Lattice n) (c : Fˣ →* D.M) : Prop :=
  (∀ t, A.read (c t : G) = torus k K x (Units.map (algebraMap F K).toMonoidHom t)) ∧
  (∀ t, (c t : G) ∈ A.connected ∧ ∀ m : D.M, (m : G) ∈ A.connected → Commute (c t) m) ∧
  c (-1) ∈ Subgroup.center D.M

def Realizes : Prop :=
  A.Faithful ∧ L.Standard ∧ ∀ x : L.splitCenter, ∃ c : Fˣ →* D.M, A.Represents D F x c

variable {F A L D}

def eval (h : A.Realizes L D F) (x : L.splitCenter) : Fˣ →* D.M :=
  (h.2.2 x).choose

theorem represents_eval (h : A.Realizes L D F) (x : L.splitCenter) :
    A.Represents D F x (eval h x) := (h.2.2 x).choose_spec

end Frame

/-- The cocharacter and its group value in the source convention of A.6,
with the inverse in the convention of `LiftProduct`. -/
structure Correction {k : Kind} {n : ℕ} {F : Type u} [Field F] {K : Type v} [Field K]
    [Algebra F K] {G : Type w} [Group G] [TopologicalSpace G] {A : Frame k n K G}
    {L : Levi k n} {D E H : Parabolic G} (h : A.Realizes L D F)
    (a b : Signed n) (u : Lift D E) (v : Lift E H) (w : Lift D H) where
  x : L.splitCenter
  sum_eq : x.val = defect k a b
  p : LiftProduct u v w
  inv_eq : p.z⁻¹ = Frame.eval h x (-1)
  square : p.z ^ 2 = 1

/-- The raw group identity applies even when only connected Levis transport.
For lifts of whole Levis it gives `LiftProduct` with the specified inverse. -/
def ProductStatement : Prop :=
  ∀ (k : Kind) (n : ℕ) (F : Type u) [Field F] (K : Type v) [Field K] [CharZero K]
    [Algebra F K] (G : Type w) [Group G] [TopologicalSpace G] (A : Frame k n K G)
    (L M N : Levi k n) (D : Parabolic G) (h : A.Realizes L D F), M.Standard → N.Standard →
    ∀ (a b : Signed n), L.Relative M a → M.Relative N b →
      (A.Allows a → A.Allows b → L.FullRelative M a → M.FullRelative N b →
        A.Allows (b.comp a) ∧ L.FullRelative N (b.comp a)) ∧
      (∀ g f j : G, A.read g = matrix k K a → A.read f = matrix k K b →
        A.read j = matrix k K (b.comp a) →
        ∃ x : L.splitCenter, x.val = defect k a b ∧
          f * g = j * (Frame.eval h x (-1) : G) ∧
          Frame.eval h x (-1) ∈ Subgroup.center D.M ∧ Frame.eval h x (-1) ^ 2 = 1) ∧
      ∀ (E H : Parabolic G) (u : Lift D E) (v : Lift E H) (w : Lift D H),
        A.read u.rep = matrix k K a → A.read v.rep = matrix k K b →
        A.read w.rep = matrix k K (b.comp a) → Nonempty (Correction h a b u v w)

/-- The three prescribed lifts and their correction, for an admissible path
transporting the full Levis. -/
def product (hprod : ProductStatement.{u,v,w})
    {k : Kind} {n : ℕ} {F : Type u} [Field F] {K : Type v} [Field K] [CharZero K]
    [Algebra F K] {G : Type w} [Group G] [TopologicalSpace G] {A : Frame k n K G}
    {L M N : Levi k n} {D E H : Parabolic G} (h : A.Realizes L D F)
    (hm : M.Standard) (hn : N.Standard) (t : A.Transport L M D E)
    (s : A.Transport M N E H) (r : A.Transport L N D H) (a b : Signed n)
    (ha : A.Allows a) (hb : A.Allows b) (fa : L.FullRelative M a) (fb : M.FullRelative N b) :=
  let q := hprod k n F K G A L M N D h hm hn a b fa.1 fb.1
  let hc := q.1 ha hb fa fb
  Classical.choice (q.2.2 E H (Frame.lift t a ha fa) (Frame.lift s b hb fb)
    (Frame.lift r (b.comp a) hc.1 hc.2) (Frame.read_lift t a ha fa)
    (Frame.read_lift s b hb fb) (Frame.read_lift r (b.comp a) hc.1 hc.2))

end Langlands.Endoscopy.ClassicalTits
