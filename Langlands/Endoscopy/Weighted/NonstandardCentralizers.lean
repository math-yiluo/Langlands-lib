import Langlands.Endoscopy.Weighted.EllipticCenterGeometry
import Langlands.Endoscopy.Weighted.DiagramLeviTransfer

/-! # The two operations on Levi subgroups in nonstandard coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

universe u v w
variable {D K B : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]
  {E : Type u} {Λ : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : EllipticDiagram.{0,0,u,v,w} (DualTorus D) (DualTorus B) E Λ}

/-- The part of a real space killed by the indicated characters. -/
def cutByCoroots {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BasedDatum.{0,0,0}) (a : V →ₗ[ℝ] DualDirections B)
    (R : Submodule ℝ V) (Φ : Set B.Y) : Submodule ℝ V where
  carrier := {x | x ∈ R ∧ ∀ y ∈ Φ, a x y = 0}
  zero_mem' := ⟨R.zero_mem, fun _ _ => by simp⟩
  add_mem' hx hy := ⟨R.add_mem hx.1 hy.1, fun y h => by simp [hx.2 y h, hy.2 y h]⟩
  smul_mem' c _ hx := ⟨R.smul_mem c hx.1, fun y h => by simp [hx.2 y h]⟩

/-- The ambient nonstandard diagram at a lift, before choosing a Levi. -/
structure AmbientRootDiagram (C : EllipticCenterGeometry D K B Γ X) where
  A : BasedDatum.{0,0,0}
  F : BasedDatum.{0,0,0}
  T : DiagramTorusMaps D C.Mε.datum B A F
  table : DiagramRootTable T
  quotient : T.π = C.Mε.placement.characters
  projection : T.f = C.f
  twist : T.θ = C.twisted.θ.val
  subsystem : T.e₂ '' Set.range F.datum.coroot ⊆ Set.range B.datum.coroot

namespace AmbientRootDiagram
variable {C : EllipticCenterGeometry D K B Γ X} (P : AmbientRootDiagram C)

def first (I : Set P.A.I) := P.T.e₁ '' (P.A.datum.coroot '' I)

def second (J : Set P.F.I) := P.T.e₂ '' (P.F.datum.coroot '' J)

/-- Roots of the barred endoscopic centralizer of the image of the Levi space. -/
def kept (L : Λ) : Set P.F.I :=
  {i | ∀ x ∈ X.aL L, C.a x (P.T.e₂ (P.F.datum.coroot i)) = 0}

end AmbientRootDiagram

/-- Real Levi spaces by their own coroot equations. The two maps on Levis
are specified on root subsets, using the nonstandard matching for (5). -/
structure NonstandardCentralizers (C : EllipticCenterGeometry D K B Γ X) where
  diagram : X.twisted.toLiftCoset.Lift → AmbientRootDiagram C
  r : E →ₗ[ℝ] DualDirections C.Mε.datum
  coordinates : ∀ x ∈ X.aR, (r x).comp C.Mε.placement.characters = C.h x
  barRoots : Λ → Set B.Y
  roots : ∀ q, X.Epsilon q → Set (diagram q).A.I
  barSubset : ∀ L, barRoots L ⊆ Set.range B.datum.coroot
  uniqueBar : Function.Injective X.aL
  uniqueEps : ∀ q, Function.Injective (X.aε q)
  barSpace : ∀ L, X.aL L = cutByCoroots B C.a X.aR (barRoots L)
  epsSpace : ∀ q l, X.aε q l = cutByCoroots C.Mε.datum r X.aR ((diagram q).first (roots q l))
  forward : ∀ q L, (diagram q).table.matchRoot '' roots q (X.forward q L) = (diagram q).kept L
  backward : ∀ q l, barRoots (X.backward q l) =
    {y ∈ Set.range B.datum.coroot | ∀ x ∈ X.aε q l, C.a x y = 0}
  induced : ∀ q L, (X.barred L).induced ((X.proj L).project q) = (X.barred L).M' ⊓
    latticeAnnihilator (AddSubgroup.closure ((diagram q).second ((diagram q).kept L)))

/-- The nonstandard root descriptions imply all the linear centralizer and
fixed centre identifications needed for the comparison of ellipticity. -/
def NonstandardCentralizersStatement (D K B : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ]
    (E : Type u) (Λ : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  (∀ (S : Subgroup (DualTorus B)) (Φ : Set B.Y), IsTorusKernel B S →
    torusDirections B (S ⊓ latticeAnnihilator (AddSubgroup.closure Φ)) =
      cutByCoroots B (LinearMap.id) (torusDirections B S) Φ) ∧
  ∀ (X : EllipticDiagram.{0,0,u,v,w} (DualTorus D) (DualTorus B) E Λ)
    (C : EllipticCenterGeometry D K B Γ X) (N : NonstandardCentralizers C),
    ∃ S : LeviCentralizerSpaces X C.a,
      ∀ q, S.roots q = (N.diagram q).second Set.univ

end Langlands.Endoscopy.Weighted
