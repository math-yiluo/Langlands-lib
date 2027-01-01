import Langlands.Stabilization.Descent.ExceptionalParameters
import Langlands.Stabilization.Descent.ParameterLocalization

/-! # Restricting the global coefficients to one occurrence and the inner indices -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients

universe u

namespace DescentSubsystem

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  (S : System.{u} F V) (i : S.I)

/-- The distinguished index together with all quasi-split inner entries.
Every child of a retained entry is retained. -/
def keep : System.{u} F V where
  I := {k : S.I // k = i ∨ (S.input k).X.QuasiSplitInner}
  input k := S.input k.val
  family k := {
    J := (S.family k.val).J
    datum := (S.family k.val).datum
    included := (S.family k.val).included
    distinct := (S.family k.val).distinct
    exhaustive := (S.family k.val).exhaustive
    lower := fun j => ⟨_, Or.inr (S.child k.val j).property⟩
    term := (S.family k.val).term }

def root : (keep S i).I := ⟨i, Or.inl rfl⟩

def forget (k : (keep S i).Inner) : S.Inner := ⟨k.val.val, k.property⟩

/-- Preserve all global and local norm maps on retained entries. -/
def restrict (P : S.Parameters) : (keep S i).Parameters where
  data k := P.data k.val
  norm k := P.norm k.val
  endoscopic k := P.endoscopic k.val
  localNorm k := P.localNorm k.val
  localEndoscopic k := P.localEndoscopic k.val

end DescentSubsystem

open DescentSubsystem

/-- On this subsystem the exceptional comparison requires only the
exceptional classes at the distinguished index of the original system. -/
def DescentSubsystemStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (S : System.{u} F V) (i : S.I) (P : S.Parameters),
    (∀ k : (keep S i).Inner, (keep S i).SA k = S.SA (forget S i k) ∧
      (restrict S i P).SA k = P.SA (forget S i k)) ∧
    (∀ k : (keep S i).I, (keep S i).AE k = S.AE k.val ∧ (restrict S i P).AE k = P.AE k.val) ∧
    (P.EndoscopicLocalization → (restrict S i P).EndoscopicLocalization) ∧
    ((restrict S i P).ExceptionalVI54Statement ↔
      ∀ O, (P.data i).chiV O ∈ (P.data i).exceptionalV → S.AE i O = (S.input i).invariant O)

end Langlands.Stabilization.Descent
