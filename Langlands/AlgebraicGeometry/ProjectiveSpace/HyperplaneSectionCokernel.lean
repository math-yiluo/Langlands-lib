import Langlands.AlgebraicGeometry.ProjectiveSpace.HyperplaneZeroScheme
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequence
import StacksFrontier.AlgebraicGeometry.ProjTwistQuotient.Basic

/-! # The sheaf cokernel of a projective hyperplane section -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.ProjTwistSection

namespace Langlands.AlgebraicGeometry.ProjectiveSpace

universe u

/-- The morphism from the structure module to `𝒪(1)` associated to a linear form. -/
def hyperplaneSectionHom {K : Type u} [Field K] {n : ℕ} (c : Fin (n + 2) → K) :
    SheafOfModules.unit (Langlands.AlgebraicGeometry.ProjectiveSpace K (n + 1)).ringCatSheaf ⟶
      twistingModule (projectiveSpaceGrading K (n + 1)) 1 :=
  (twistingModule (projectiveSpaceGrading K (n + 1)) 1).unitHomEquiv.symm (hyperplaneSection c)

/-- The cokernel of the section of `𝒪(1)` is a direct image from its hyperplane. -/
def ProjectiveHyperplaneSectionCokernelStatement : Prop :=
  ∀ (K : Type u) [Field K] (n : ℕ) (c : Fin (n + 2) → K) (k : Fin (n + 2)),
    c k ≠ 0 →
    (Scheme.Modules.pushforward (hyperplaneEmbedding c k)).essImage
      (cokernel (hyperplaneSectionHom c))

set_option backward.isDefEq.respectTransparency false in
theorem projectiveHyperplaneSectionCokernel : ProjectiveHyperplaneSectionCokernelStatement.{u} := by
  intro K _ n c k hk
  let X := Langlands.AlgebraicGeometry.ProjectiveSpace K (n + 1)
  let A := projectiveSpaceGrading K (n + 1)
  let L : X.Modules := twistingModule A 1
  have : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K) :=
    MvPolynomial.gradedAlgebra
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    Stacks.AlgebraicGeometry.Tag0B5QAmpleRoute.isInvertibleModule_twistingSheaf_of_adjoin_degree_one
      A (Stacks.AlgebraicGeometry.TwistFlatness.adjoin_degree_one_homogeneousSubmodule
        (Fin (n + 2)) K) 1
  let i := hyperplaneEmbedding c k
  let Z := zeroScheme X L ((hyperplaneSection c).eval (op ⊤))
  let j := Z.subschemeι
  have hker : i.ker ≤ j.ker := le_of_eq
    ((projectiveHyperplaneZeroScheme K n c k hk).trans Z.ker_subschemeι.symm)
  let f := IsClosedImmersion.lift i j hker
  have hf : f ≫ i = j := IsClosedImmersion.lift_fac i j hker
  let N := (Scheme.Modules.pullback j).obj L
  obtain ⟨e, _⟩ := AlgebraicGeometry.exists_cokernelIso_unit_zeroScheme X L (hyperplaneSection c)
  let C := cokernel (hyperplaneSectionHom c)
  let e' : C ≅ (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pushforward f).obj N) :=
    e ≪≫ (Scheme.Modules.pushforwardCongr hf.symm).app N ≪≫
      (Scheme.Modules.pushforwardComp f i).symm.app N
  exact ⟨(Scheme.Modules.pushforward f).obj N, ⟨e'.symm⟩⟩

end Langlands.AlgebraicGeometry.ProjectiveSpace
