import Langlands.Endoscopy.Weighted.EllipticParameters
import Langlands.Endoscopy.Weighted.RealDualTorus

/-! # Centralizers and the two maps of Levi spaces -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

universe u v w
variable {D B : BasedDatum.{0,0,0}} {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Λ : Type v}

/-- Inside `R`, impose the coroot equations from `Φ` which vanish on `U`.
The coordinate map `a` may have a kernel coming from the ambient centre. -/
def centralizerSpace (B : BasedDatum.{0,0,0}) (a : E →ₗ[ℝ] DualDirections B)
    (R : Submodule ℝ E) (Φ : Set B.Y) (U : Submodule ℝ E) : Submodule ℝ E where
  carrier := {x | x ∈ R ∧ ∀ y ∈ Φ, (∀ u ∈ U, a u y = 0) → a x y = 0}
  zero_mem' := ⟨R.zero_mem, fun _ _ _ => by simp⟩
  add_mem' hx hz := ⟨R.add_mem hx.1 hz.1, fun y hy h => by simp [hx.2 y hy h, hz.2 y hy h]⟩
  smul_mem' r _ hx := ⟨R.smul_mem r hx.1, fun y hy h => by simp [hx.2 y hy h]⟩

/-- Coordinates for the barred Levis and the Levis in the induced endoscopic
subsystem. `aε` is expressed on the barred side via the nonstandard correspondence. -/
structure LeviCentralizerSpaces
    (X : EllipticDiagram.{0,0,u,v,w} (DualTorus D) (DualTorus B) E Λ)
    (a : E →ₗ[ℝ] DualDirections B) where
  roots : X.twisted.toLiftCoset.Lift → Set B.Y
  subsystem : ∀ q, roots q ⊆ Set.range B.datum.coroot
  uniqueBar : Function.Injective X.aL
  uniqueEps : ∀ q, Function.Injective (X.aε q)
  bar : ∀ L, centralizerSpace B a X.aR (Set.range B.datum.coroot) (X.aL L) = X.aL L
  eps : ∀ q L, centralizerSpace B a X.aR (roots q) (X.aε q L) = X.aε q L
  forward : ∀ q L, X.aε q (X.forward q L) = centralizerSpace B a X.aR (roots q) (X.aL L)
  backward : ∀ q L, X.aL (X.backward q L) =
    centralizerSpace B a X.aR (Set.range B.datum.coroot) (X.aε q L)
  ambient : ∀ L, (X.aL L).map a = torusDirections B (X.barred L).G
  induced : ∀ q L, (X.aε q (X.forward q L)).map a =
    torusDirections B ((X.barred L).induced ((X.proj L).project q))
  diagonal : ∀ L, IsTorusKernel B (X.barred L).G
  diagonalInduced : ∀ q L, IsTorusKernel B ((X.barred L).induced ((X.proj L).project q))

/-- From centralizers in nested coroot systems obtain the section of (5),
(6), (8), the ellipticity criterion (10), and finiteness of both Levi sets. -/
def LeviCentralizerSpacesStatement (D B : BasedDatum.{0,0,0}) (E : Type u) (Λ : Type v)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ (X : EllipticDiagram.{0,0,u,v,w} (DualTorus D) (DualTorus B) E Λ)
    (a : E →ₗ[ℝ] DualDirections B), LeviCentralizerSpaces X a →
    Finite Λ ∧ (∀ q, Finite (X.Epsilon q)) ∧
    (∀ L, X.aL L ≤ X.aR) ∧ (∀ q L, X.aε q L ≤ X.aR) ∧
    (∀ q L, X.aL L ≤ X.aε q (X.forward q L)) ∧
    (∀ q L, X.aε q L = X.aL (X.backward q L)) ∧
    (∀ q L, X.forward q (X.backward q L) = L) ∧
    ∀ q L, centerIndex (X.barred L).G ((X.barred L).induced ((X.proj L).project q)) ≠ 0 ↔
      X.aL L = X.aε q (X.forward q L)

end Langlands.Endoscopy.Weighted
