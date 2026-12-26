import Langlands.Endoscopy.TwistedTransferFactor.FixedCocycle
import Langlands.GroupScheme.Torus.KernelCocharacters

/-! # Fixed subgroups of tori with a permuted geometric character basis -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme

universe u

namespace FixedTorus

variable {F : Type u} [Field F] {T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- A permutation basis for pullback on characters over `K`. -/
def Permuted (K : Type u) [Field K] [Algebra F K] (θ : T ≅ T) : Prop :=
  let bc := CommGroupScheme.baseChange (algebraBaseMap F K)
  ∃ (I : Type u) (_ : Finite I) (b : Module.Basis I ℤ (characterLattice (bc.obj T)))
    (p : Equiv.Perm I), ∀ i, bc.map θ.hom ≫ b i = b (p i)

/-- The scheme of fixed points, including all components. -/
abbrev subgroup (θ : T ≅ T) := CommGroupScheme.kernel (θ.hom - 𝟙 T)

/-- Inclusion of the scheme of fixed points. -/
def inclusion (θ : T ≅ T) : subgroup θ ⟶ T := CommGroupScheme.kernelι (θ.hom - 𝟙 T)

end FixedTorus

open FixedTorus

/-- The full kernel of `θ - 1` represents fixed maps. It is a torus if pullback
by `θ` permutes a basis of characters over a splitting field. -/
def FixedKernelStatement : Prop :=
  ∀ {F : Type u} [Field F] {T : CommGroupScheme (Spec (CommRingCat.of F))} (θ : T ≅ T),
    (∀ {U : CommGroupScheme (Spec (CommRingCat.of F))} (f : U ⟶ T),
      f ≫ θ.hom = f ↔ ∃! g : U ⟶ subgroup θ, g ≫ inclusion θ = f) ∧
    ∀ (K : Type u) [Field K] [Algebra F K],
      IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp →
      Permuted K θ → Model K θ (inclusion θ)

end Langlands.Endoscopy.TwistedTransferFactor
