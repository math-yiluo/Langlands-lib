import Langlands.Stabilization.Descent.StableCorrespondence

/-! # The finite index set of the endoscopic union in MW VI.5.1 -/

noncomputable section

namespace Langlands.Stabilization.Descent.StableCorrespondence

open Global Endoscopy.SimultaneousTransfer

universe u

/-- For a source twist of finite geometric outer order, only finitely many
endoscopic stable classes correspond to a fixed stable class over `F_V`. -/
def EndoscopicClassesStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (A B : Space F),
    FiniteGeometricOuterOrder A.twist → ∀ (V : Finset (Place F))
      (D : Charts A B V) (O : Classes A V), (endoscopicClasses D O).Finite

end Langlands.Stabilization.Descent.StableCorrespondence
