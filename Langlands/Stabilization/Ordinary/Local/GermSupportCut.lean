import Langlands.Endoscopy.GeometricTransfer.Localization
import Langlands.Stabilization.Local.Weighted.Germs

/-! # Restriction of finite geometric supports by clopen cutoffs -/

open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- The intersection of two sums of local duals is the sum over the intersection.
One clopen cut can retain the given distribution while excluding any prescribed
finite set of parameters outside its finite support. -/
def GermSupportCutStatement : Prop :=
  ∀ (A : Tests.{0,0}) (X T : Type) [TopologicalSpace T] [ZeroDimensionalSpace T] [T2Space T]
    (P : ClopenTests A X T) (U V : Set T),
    supportedOn A P.index U ⊓ supportedOn A P.index V = supportedOn A P.index (U ∩ V) ∧
    (∀ δ ∈ supportedOn A P.index U, ∃ S : Set T, S.Finite ∧ S ⊆ U ∧ δ ∈ P.supported S ∧
      ∀ B : Set T, B.Finite → ∃ W : Set T, ∃ hw : IsClopen W,
        S ⊆ W ∧ B ∩ W ⊆ S ∧ (P.project hw).dualMap δ = δ) ∧
    ∀ W : Set T, ∀ hw : IsClopen W, ∀ δ ∈ P.supported U,
      (P.project hw).dualMap δ ∈ P.supported (U ∩ W)

end Langlands.Stabilization.Ordinary.Local
