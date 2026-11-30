import Langlands.Algebra.InvolutionSummands
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.HomologicalComplex

/-! # The eigensummand of a cochain involution -/

noncomputable section

universe u

open CategoryTheory HomologicalComplex Langlands.Algebra

namespace Langlands.Cohomology.ModuleComplex

variable {R : Type u} [CommRing R] {K : CochainComplex (ModuleCat.{u} R) ℕ}
  (σ : K ⟶ K) (s : R)

private lemma involution_comm (m n : ℕ) (x : K.X m) :
    (σ.f n).hom ((K.d m n).hom x) = (K.d m n).hom ((σ.f m).hom x) :=
  (ConcreteCategory.congr_hom (σ.comm m n) x).symm

/-- The subcomplex whose terms have eigenvalue `s` for the cochain map. -/
def involutionCochain : CochainComplex (ModuleCat.{u} R) ℕ where
  X n := ModuleCat.of R (involutionPart (σ.f n).hom s)
  d m n := ModuleCat.ofHom (involutionPartMap (σ.f m).hom (σ.f n).hom s
    (K.d m n).hom (involution_comm σ m n))
  shape m n h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext (ConcreteCategory.congr_hom (K.shape m n h) x.val)
  d_comp_d' m n p _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext (ConcreteCategory.congr_hom (K.d_comp_d m n p) x.val)

/-- Include the eigensummand degree by degree. -/
def involutionCochainInclusion : involutionCochain σ s ⟶ K where
  f n := ModuleCat.ofHom (involutionPart (σ.f n).hom s).subtype
  comm' _ _ _ := rfl

variable (hσ : σ ≫ σ = 𝟙 K) (c : R) (hs : s * s = 1)

include hσ in
private lemma involutive_f (n : ℕ) : Function.Involutive (σ.f n).hom :=
  fun x => ConcreteCategory.congr_hom (congrArg (fun f : K ⟶ K => f.f n) hσ) x

/-- Project degree by degree with the polynomial `c(1 + sσ)`. -/
def involutionCochainProjection : K ⟶ involutionCochain σ s where
  f n := ModuleCat.ofHom (involutionProjector (σ.f n).hom (involutive_f σ hσ n) s c hs)
  comm' m n _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (K.d m n).hom (c • (x + s • (σ.f m).hom x)) =
      c • ((K.d m n).hom x + s • (σ.f n).hom ((K.d m n).hom x))
    rw [map_smul, map_add, map_smul, involution_comm σ]

theorem involutionCochainInclusion_projection (hc : c + c = 1) :
    involutionCochainInclusion σ s ≫ involutionCochainProjection σ s hσ c hs =
      𝟙 (involutionCochain σ s) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  exact involutionProjector_subtype (σ.f n).hom (involutive_f σ hσ n) s c hs hc

theorem involutionCochainProjection_inclusion :
    involutionCochainProjection σ s hσ c hs ≫ involutionCochainInclusion σ s =
      c • (𝟙 K + s • σ) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

end Langlands.Cohomology.ModuleComplex
