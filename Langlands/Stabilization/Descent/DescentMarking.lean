import Langlands.Stabilization.Descent.ChamberFibre

/-! # Passing from stable classes to normalized pairs in MW VII.5.1 -/

noncomputable section
namespace Langlands.Stabilization.Descent

open StableParameters Field

universe u

namespace DescentMarking

variable {k : Type} [Field k] {B C : Coordinates k}

def ContinuousWeyl (C : Coordinates k) : Prop :=
  ∀ w : C.W, IsLocallyConstant (fun σ : absoluteGaloisGroup k => C.gal σ w)

/-- Positive-system adjustment of the raw image at its given torus point. -/
def Adjusts (H : Chambers C) (r p : Pair C) : Prop :=
  H.Normalized p ∧ p.mu = r.mu ∧ ∀ σ, p.omega σ * (r.omega σ)⁻¹ ∈ C.central r.mu

/-- Lift the parameter over each normalized target pair before the sum
over torus representatives. -/
def lifts (K : Chambers B) (H : Chambers C) (g : Pair B → Pair C) (p : Pair C) :
    Set (Pair B) := {q | K.Normalized q ∧ Adjusts H (g q) p}

/-- The two numerator factors contributed by the source parameter in (5). -/
def weight (K : Chambers B) (q : Pair B) : ℂ :=
  (Nat.card (B.central q.mu) : ℂ) * Nat.card (K.fix q)

variable {M : Type u} [AddCommGroup M] [Module ℂ M]

def marked (K : Chambers B) (H : Chambers C) (g : Pair B → Pair C)
    (d : Stab B → M) (p : Pair C) : M :=
  ∑ᶠ q ∈ lifts K H g p, weight K q • d q.classOf

end DescentMarking

open DescentMarking

/-- The fibre formula (4) applied to a single endoscopic term. The raw
map can depend on the torus representative of the endoscopic datum. -/
def DescentMarkingStatement : Prop :=
  ChamberParametersStatement → ChamberFibreStatement →
  ∀ {k : Type} [Field k] {B C : Coordinates k} (K : Chambers B) (H : Chambers C),
    ContinuousWeyl B → ContinuousWeyl C →
    (∀ r : Pair C, ∃! p, Adjusts H r p ∧ p.classOf = r.classOf) ∧
    ∀ (g : Pair B → Pair C) (φ : Stab B → Stab C),
      (∀ q, (g q).classOf = φ q.classOf) →
      ∀ (x : Stab C) {M : Type u} [AddCommGroup M] [Module ℂ M] (d : Stab B → M),
        ({y | φ y = x} ∩ Function.support d).Finite →
        (H.fibre x).Finite ∧ (H.fibre x).Nonempty ∧
        (∀ p ∈ H.fibre x, (lifts K H g p ∩ Function.support (fun q => d q.classOf)).Finite) ∧
        (∑ᶠ p ∈ H.fibre x, marked K H g d p) =
          (Nat.card B.W : ℂ) • ∑ᶠ y ∈ {y | φ y = x}, d y

end Langlands.Stabilization.Descent
