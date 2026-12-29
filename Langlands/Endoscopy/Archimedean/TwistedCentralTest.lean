import Langlands.Endoscopy.Archimedean.OmegaRepresentation
import Langlands.Endoscopy.Archimedean.UnitaryCentralAction

/-! # Central differential operators on twisted test functions -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe d u v

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {X : Type v}
  (R : RealReductiveGroup 𝔸 G) (B : TwistedSpace G X)

/-- Pull a test back along the orbit map at `p`. -/
def chartTest (p : X) : OmegaRepresentation.tests R B →ₗ[ℂ] GlobalTestFunction R where
  toFun f := ⟨fun g => f.val (B.left g p), f.property p⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The left regular action in every orbit chart. -/
def IsTwistedCentralTest
    (D : R.envelopingCenter →ₐ[ℂ] Module.End ℂ (OmegaRepresentation.tests R B)) : Prop :=
  ∀ z p f, chartTest R B p (D z f) = centralTest R z (chartTest R B p f)

/-- The chart formulas define a unique action of the enveloping center on
smooth compactly supported functions on the bitorsor. -/
def TwistedCentralTestStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {X : Type v}
    (R : RealReductiveGroup 𝔸 G) (B : TwistedSpace G X),
    ∃! D, IsTwistedCentralTest R B D

end Langlands.Endoscopy.Archimedean
