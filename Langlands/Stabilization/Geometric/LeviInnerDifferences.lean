import Langlands.Stabilization.Geometric.RegularConjugation
import Langlands.Stabilization.Geometric.HeckeCompactType
import Langlands.Stabilization.Geometric.LeviConstantInvariant
import Langlands.Stabilization.Geometric.LeviConstantHecke

/-! # Descent of conjugation differences under the Levi integral -/

noncomputable section
open Langlands.Global
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric
open GeometricTests LeviInduction

/-- For two Hecke tests conjugate on the target component, the difference
of normalized constant terms is a sum of smooth inner differences on the
source component. This survives extension by zero and implies invariance
of the pullback of a form respecting these relations. -/
def LeviInnerDifferencesStatement : Prop :=
  ParabolicDistributionStatement.{u,u} → LeviConstantSupportStatement.{u,v,w,r} →
  HeckeCompactTypeStatement.{u} → LeviConstantInvariantStatement.{u,v,w,r} →
  LeviSliceRegularStatement.{u,v,w,r} → RegularConjugationStatement.{u} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.Integration) (i : I.M.G.Index)
    (h : UnipotentRadicalCellsStatement.{u}) (H : ArchCompact A.Z A.V),
    let j := I.M.G.indices I.M.V i
    let l := A.G.indices A.V (I.embedding.index i)
    H.ContainsProjection l (D.K i) → A.T.space ≤ (hecke A.ζ A.V A.T.arch A.T.center_mem H).space →
    ∀ (f f' : A.T.space) (g : I.targetAt i),
      (∀ x, f'.val ⟨l,x⟩ = f.val ⟨l,g⁻¹ * x * g⟩) →
      D.value i h f' - D.value i h f ∈ I.M.T.innerDifferences j ∧
      ∀ (s : Set I.M.G.Index) (C : A.T.space →ₗ[ℂ] I.M.T.space), D.RepresentsOn h s C →
        (fun x => (C f').val ⟨j,x⟩) - (fun x => (C f).val ⟨j,x⟩) ∈ I.M.T.innerDifferences j ∧
        ∀ d : I.M.T.space →ₗ[ℂ] ℂ, I.M.T.RespectsInner j d → d (C f') = d (C f)

end Langlands.Stabilization.Geometric
