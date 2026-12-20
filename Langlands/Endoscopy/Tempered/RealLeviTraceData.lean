import Langlands.Endoscopy.Tempered.RealLeviTraces
import Langlands.Endoscopy.Tempered.WeakLeviTests

/-!
# Trace data at the real places from the real Levi traces

For a family of real places `v`, each carrying `RealLeviTraces.RealLeviData`
for the real packet `P v` together with its hypotheses, this module builds the
trace data `WeakGlobalization.Signs.TraceData P`: the allowed tests are the
`θ`-invariant tests with the chosen `K`-types, the traces are the Levi traces
and the scalars are the signs `ε(π_M)`. It proves that the traces of the
associated Levi tests are linearly independent at every real place and that the
normalized intertwining traces `tr (R_P(w_x) ∘ I_P(f))` expand through them.
-/

noncomputable section
open scoped Classical
set_option autoImplicit false

namespace Langlands.Endoscopy.Tempered.RealLeviTraces

open WeakGlobalization

universe i s v l j x

variable {I : Type i} [Fintype I] {B : Signs I} {M : B.Presentation.{i,s}}
  {V : Type v} [Fintype V] {P : V → Signs.RealPacket.{i,s,l,j} M} {X : Type x}

/-- The trace data at the real places: at `v`, the allowed tests of `D v`, the
Levi traces `m ↦ ∑_{π ↦ m} ⟨x₀, π⟩ tr π(f)` and the signs `ε(π_M)`. -/
def traceData (D : ∀ v, RealLeviData (P v) X) (e : X ↪ M.S)
    (H : ∀ v, (D v).Hypotheses e) : Signs.TraceData P where
  Y v := (D v).Tests
  trace v m t := (D v).trace m t
  scalar v m := (D v).scalar m
  nonzero v m := RealLeviData.scalar_ne_zero (H v) m

/-- The normalized intertwining traces `tr (R_P(w_{x_b}) ∘ I_P(f))` at the real
places, on the allowed tests. -/
def realExpansion (D : ∀ v, RealLeviData (P v) X) (v : V) (b : X) (t : (D v).Tests) : ℂ :=
  (D v).expansion b t

/-- Linear independence of the Levi traces at every real place. -/
theorem traceData_linearIndependent (D : ∀ v, RealLeviData (P v) X) (e : X ↪ M.S)
    (H : ∀ v, (D v).Hypotheses e) :
    ∀ v, LinearIndependent ℂ (((traceData D e H).tests e).trace v) :=
  fun v => RealLeviData.linearIndependent_trace (H v)

omit [Fintype V] in
/-- The local expansion of the normalized intertwining traces. -/
theorem traceData_expands (D : ∀ v, RealLeviData (P v) X) (e : X ↪ M.S)
    (H : ∀ v, (D v).Hypotheses e) :
    (traceData D e H).Expands e (realExpansion D) :=
  fun v b t => RealLeviData.expansion_eq (H v) b (t : (D v).Tests).1

end Langlands.Endoscopy.Tempered.RealLeviTraces
