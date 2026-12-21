import Langlands.Stabilization.Coefficient.Global
import Langlands.Endoscopy.Weighted.LeviCenterProduct

/-! # The Levi coefficient in the fixed connected centre -/

noncomputable section

namespace Langlands.Stabilization.Local.WeightedCharacters

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter Langlands.Stabilization.Coefficient

universe u

/-- In a common pinning, the Levi and ambient fixed centres are images of the
corresponding root-datum groups. The map `ι` places the Levi matrices in the
ambient realization. -/
def HasFixedCentreCoordinates {K G : Type} [Group K] [TopologicalSpace K] [Group G]
    (ι : K →* G) (M : Subgroup K) (Z : Subgroup G) : Prop :=
  ∃ (H : BasedDatum.{0,0,0}) (U V : Subgroup (DualTorus H)) (f : DualTorus H →* K),
    IsLeviCenterPair H U V ∧ @Continuous _ _ (evaluationTopology H.Y) _ f ∧
    U.map f = M ∧ (V.map f).map ι = Z

/-- Simultaneous fixed points of Galois and the twist on the dual centre. -/
def twistFixed {W : Type u} [Group W] (L : TwistedMatrixLGroup W) :
    Subgroup (ComplexGL L.n) :=
  fixedG L ⊓ Subgroup.centralizer {L.twist}

/-- Mœglin–Waldspurger X.4.1, corollary on p. 1175. For compatible elliptic data
on the group and the Levi, the Levi coefficient is the reciprocal of an index
inside the identity component of the simultaneous fixed Levi centre. -/
def LeviCoefficientStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W]
    {L R : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {b : W → ComplexGL R.n}
    (D : EndoscopicDatum L a) (E : EndoscopicDatum R b)
    (ι : ComplexGL R.n →* ComplexGL L.n), Function.Injective ι → Continuous ι →
    D.IsElliptic → E.IsElliptic →
    (∀ x ∈ E.group, (ι x.1, x.2) ∈ D.group) →
    HasFixedCentreCoordinates ι (twistFixed R) (twistFixed L) →
    HasFixedCentreCoordinates ι (fixedH E) (fixedH D) →
    let T := (neutral (twistFixed R)).map ι
    let A := center L.toMatrixLGroup ⊓ T
    let B := centreH D ⊓ T
    A ≤ centreH D ∧ A.relIndex B ≠ 0 ∧
      barredCentreOrder D = A.relIndex B * barredCentreOrder E ∧
      iLevi D E = (A.relIndex B : ℚ)⁻¹

end Langlands.Stabilization.Local.WeightedCharacters
