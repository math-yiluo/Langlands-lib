import Langlands.Stabilization.Ordinary.Spectral.SourceFactor

/-! # Assembling the finite factors with a distinguished auxiliary place -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2800000

open scoped Classical
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

attribute [local instance] sourceSupportedGroup
universe v u w

/-- The finite places, with one auxiliary place and a set subject to the
single-zero condition. The field and the label set can vary with the place. -/
structure SourceProducts (V : Type) where
  atPlace : V → SourceFactor.{v,u}
  aux : V
  S : Set V
  double : (atPlace aux).Remainder ((atPlace aux).C.doubleZeroTests (atPlace aux).T)
  single : ∀ i ∈ S, i ≠ aux → (atPlace i).Remainder ((atPlace i).C.zeroTests (atPlace i).T)

namespace SourceProducts

variable {V : Type} [DecidableEq V] (A : SourceProducts.{v,u} V)
  (E : Type) [AddCommGroup E] [Module ℂ E]

/-- `none` accounts for the remaining factors, such as the archimedean tests. -/
def tests : Option V → Type
  | none => E
  | some i => (A.atPlace i).Test

instance testsAdd : ∀ i, AddCommGroup (A.tests E i)
  | none => inferInstanceAs (AddCommGroup E)
  | some i => inferInstanceAs (AddCommGroup (A.atPlace i).Test)

instance testsModule : ∀ i, Module ℂ (A.tests E i)
  | none => inferInstanceAs (Module ℂ E)
  | some i => inferInstanceAs (Module ℂ (A.atPlace i).Test)

def K : ∀ i, Submodule ℂ (A.tests E i)
  | none => ⊤
  | some i => (A.atPlace i).K

def D : ∀ i, Submodule ℂ (A.tests E i)
  | none => ⊤
  | some i => (A.atPlace i).D

def par : ∀ i, Set (Submodule ℂ (A.tests E i))
  | none => ∅
  | some i => (A.atPlace i).par

def index : Option V → Type
  | none => Empty
  | some i => (A.atPlace i).Height

def cut : ∀ i, A.index i → Module.End ℂ (A.tests E i)
  | none => fun _ => 0
  | some i => (A.atPlace i).cut

def window : ∀ i, A.index i → Submodule ℂ (A.tests E i)
  | none => fun _ => ⊥
  | some i => (A.atPlace i).window

/-- The target on ambient compact tests at a finite place. -/
def target (i : V) : Submodule ℂ ↥(A.atPlace i).C.compactTests :=
  if i = A.aux then (A.atPlace i).C.doubleZeroTests (A.atPlace i).T
  else if i ∈ A.S then (A.atPlace i).C.zeroTests (A.atPlace i).T else ⊤

theorem remainder (i : V) : (A.atPlace i).Remainder (A.target i) := by
  unfold target
  split_ifs with hi hs
  · subst i
    exact A.double
  · exact A.single i hs hi
  · exact fun _ => le_top

theorem localTarget_eq (i : V) :
    localTarget (some A.aux) (some '' A.S) (A.K E) (A.D E) (some i) =
      (A.target i).comap (A.atPlace i).space.subtype := by
  simp only [localTarget, Option.some.injEq, Set.mem_image, exists_eq_right, target]
  split_ifs <;> rfl

/-- Free height projections and both types of local target give the
minimal Levi product conditions before introducing any global rows. -/
def minimal : MinimalProducts (A.tests E) where
  a := some A.aux
  b := none
  ne := by simp
  S := some '' A.S
  F := Set.range some
  aux := ⟨A.aux, rfl⟩
  away := by simp
  K := A.K E
  D := A.D E
  sub := by
    rintro _ ⟨i, _, rfl⟩
    exact (A.atPlace i).sub
  par := A.par E
  B := A.index
  e := A.cut E
  X := A.window E
  image := by
    rintro (_ | i) hi a f
    · exact (hi rfl).elim
    · exact (A.atPlace i).tori.supportCut_mem _ _ a f
  finite := by
    rintro (_ | i) hi f
    · exact (hi rfl).elim
    · exact (A.atPlace i).tori.supportCut_finite _ _ f
  cover := by
    rintro (_ | i) hi a
    · exact (hi rfl).elim
    · rw [A.localTarget_eq E i]
      exact (A.remainder i).cover a

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
  {D₀ : DiscreteSystem.{w} G} {M : D₀.Level} {N : DiscreteDomain.Model M}

/-- It suffices to factor the global orbital fibres at finite places against
the ordinary rational orbital integrals of the specified free height. -/
theorem lifted (B : ∀ i, (A.atPlace i).Stable) (Q : N.basis.RegularNormalization)
    (p : MultilinearMap ℂ (A.tests E) M.Tests)
    (hf : ∀ i a, DiscreteDomain.Model.OrbitalFibres Q p (some i) ((B i).rows a)
      ((A.atPlace i).window a)) : (A.minimal E).Lifted Q p := by
  rintro (_ | i) hi a
  · exact (hi rfl).elim
  · refine ⟨SourceFibreIndex (A.atPlace i).C a, fun q => ↥((B i).R.classes q.val).reps,
      inferInstance, (B i).rows a, hf i a, (B i).fixed a, ?_⟩
    change ComponentCover (localTarget (some A.aux) (some '' A.S) (A.K E) (A.D E) (some i)) _ _
    rw [A.localTarget_eq E i]
    exact (B i).cover (A.remainder i) a

end SourceProducts
end Langlands.Stabilization.Ordinary.Spectral
