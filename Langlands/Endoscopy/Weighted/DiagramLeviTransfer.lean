import Langlands.Endoscopy.Weighted.DiagramIsogeny
import Langlands.Endoscopy.Weighted.StandardCorootFace
import Langlands.Endoscopy.Weighted.RealDualTorus

/-! # The nonstandard Levi pair selected by common real directions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

variable {D E F A B : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] [Finite Γ]

namespace DiagramTorusMaps
variable (T : DiagramTorusMaps D E F A B) (R : Submodule ℝ (DualDirections E))

/-- Coroots of the first system trivial on the given real directions. -/
def firstLevi : Set A.I :=
  {i | ∀ r ∈ R, r (T.e₁ (A.datum.coroot i)) = 0}

/-- Coroots of the second system trivial on the projected real directions. -/
def secondLevi : Set B.I :=
  {i | ∀ r ∈ R, r (T.π (T.f (T.e₂ (B.datum.coroot i)))) = 0}

end DiagramTorusMaps

/-- Root data, compatible actions and a choice of positive chamber adapted
to the first Levi. -/
structure DiagramLeviData (T : DiagramTorusMaps D E F A B) (Γ : Type) [Group Γ]
    (R : Submodule ℝ (DualDirections E)) where
  table : DiagramRootTable T
  semisimple₁ : DiagramSemisimple A
  semisimple₂ : DiagramSemisimple B
  first : Γ →* A.datum.Aut
  second : Γ →* B.datum.Aut
  actions : DiagramBasedActions table first second
  levi : IsLevi A first (T.firstLevi R)
  chamber : LeviCorootFace A (T.firstLevi R)

/-- Nonstandard isogeny with its common action and corresponding Levis in
the original two systems of torus coordinates. -/
structure DiagramLeviTransfer {T : DiagramTorusMaps D E F A B}
    {R : Submodule ℝ (DualDirections E)} (C : DiagramLeviData T Γ R) where
  ψ : Isogeny A B
  compatible : IsDiagramIsogeny C.table ψ
  ρ : CommonAction ψ Γ
  firstAction : ρ.first = C.first
  secondAction : ρ.second = C.second
  M : LeviPair ρ
  firstLevi : M.first = T.firstLevi R
  secondLevi : M.second = T.secondLevi R
  standard : StandardCorootPair M

/-- The two coroot tests agree. In a compatible chamber they determine a
standard pair of Levis with the prescribed common action. -/
def DiagramLeviTransferStatement (D E F A B : BasedDatum.{0,0,0})
    (Γ : Type) [Group Γ] [Finite Γ] : Prop :=
  ∀ T : DiagramTorusMaps D E F A B,
    (∀ (P : DiagramRootTable T) (r : DualDirections E) (i : A.I),
      r (T.e₁ (A.datum.coroot i)) = 0 ↔
        r (T.π (T.f (T.e₂ (B.datum.coroot (P.matchRoot i))))) = 0) ∧
    ∀ (R : Submodule ℝ (DualDirections E)) (C : DiagramLeviData T Γ R),
      C.table.matchRoot '' T.firstLevi R = T.secondLevi R ∧ Nonempty (DiagramLeviTransfer C)

end Langlands.Endoscopy.Weighted
