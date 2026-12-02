import Langlands.Representation.Archimedean.RelativeCohomologyMaps

/-! # Occurrence in relative cohomology from split coefficient maps -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V W : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (P : HarishChandraPair K L)
  {ρV : Representation ℂ K V} {πV : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  {ρW : Representation ℂ K W} {πW : L →ₗ⁅ℂ⁆ Module.End ℂ W}

variable {T : Type*} [Ring T] [Algebra ℂ T] [Module T W] [IsScalarTower ℂ T W]
  (hT : ∀ t : T, Algebra.lsmul ℂ ℂ W t ∈ coefficientIntertwiners ρW πW ρW πW)

private def coefficientAction (t : T) : coefficientIntertwiners ρW πW ρW πW :=
  ⟨Algebra.lsmul ℂ ℂ W t, hT t⟩

/-- An algebra of coefficient endomorphisms acts on relative cohomology. -/
def cohomologyAlgebraAction (q : ℕ) : T →ₐ[ℂ] Module.End ℂ (P.cohomology ρW πW q) :=
  AlgHom.ofLinearMap
    ((P.cohomologyMapLinear q).comp
      ((Algebra.lsmul ℂ ℂ W).toLinearMap.codRestrict _ hT))
    (by
      change P.cohomologyMap (coefficientAction hT 1) q = 1
      rw [show coefficientAction hT 1 = coefficientIntertwinersId ρW πW from
        Subtype.ext ((Algebra.lsmul ℂ ℂ W : T →ₐ[ℂ] Module.End ℂ W).map_one),
        cohomologyMap_id]
      rfl)
    (by
      intro a b
      change P.cohomologyMap (coefficientAction hT (a * b)) q =
        P.cohomologyMap (coefficientAction hT a) q * P.cohomologyMap (coefficientAction hT b) q
      rw [show coefficientAction hT (a * b) =
        coefficientIntertwinersComp (coefficientAction hT b) (coefficientAction hT a) from
        Subtype.ext ((Algebra.lsmul ℂ ℂ W : T →ₐ[ℂ] Module.End ℂ W).map_mul a b)]
      exact P.cohomologyMap_comp _ _ _)

/-- Relative cohomology with the module action induced by the coefficient endomorphisms. -/
@[instance_reducible]
def cohomologyModule (q : ℕ) : Module T (P.cohomology ρW πW q) :=
  Module.compHom _ (P.cohomologyAlgebraAction hT q).toRingHom

variable {Z : Type*} [AddCommGroup Z] [Module ℂ Z] [Module T Z]
  (a : Z →ₗ[ℂ] coefficientIntertwiners ρV πV ρW πW)
  (ha : ∀ (t : T) (z : Z) (v : V), (a (t • z)).1 v = t • (a z).1 v)

/-- Evaluating a family of coefficient maps on one cohomology class gives an equivariant map
from the parameters of the family to the target cohomology. -/
def cohomologyEvaluation (q : ℕ) (c : P.cohomology ρV πV q) :
    letI := P.cohomologyModule hT q
    Z →ₗ[T] P.cohomology ρW πW q := by
  letI := P.cohomologyModule hT q
  let e := (LinearMap.applyₗ (R := ℂ) (M₂ := P.cohomology ρW πW q) c).comp
    ((P.cohomologyMapLinear q).comp a)
  refine { toFun := e, map_add' := e.map_add, map_smul' := fun t z => ?_ }
  change P.cohomologyMap (a (t • z)) q c =
    P.cohomologyMap (coefficientAction hT t) q (P.cohomologyMap (a z) q c)
  have he : a (t • z) = coefficientIntertwinersComp (a z) (coefficientAction hT t) :=
    Subtype.ext (LinearMap.ext (ha t z))
  rw [he, cohomologyMap_comp, LinearMap.comp_apply]

include ha in
/-- If one coefficient map has an intertwining retraction, a nonzero source cohomology class
gives a nonzero equivariant map into target cohomology. -/
theorem nontrivial_cohomologyHom_of_split_eval (q : ℕ) [Nontrivial (P.cohomology ρV πV q)]
    (z : Z) (b : coefficientIntertwiners ρW πW ρV πV)
    (hb : b.1.comp (a z).1 = LinearMap.id) :
    letI := P.cohomologyModule hT q
    Nontrivial (Z →ₗ[T] P.cohomology ρW πW q) := by
  let := P.cohomologyModule hT q
  obtain ⟨c, hc⟩ := exists_ne (0 : P.cohomology ρV πV q)
  let m := P.cohomologyEvaluation hT a ha q c
  refine nontrivial_of_ne m 0 (fun he => hc ?_)
  apply P.cohomologyMap_injective_of_retraction (a z) b hb q
  rw [map_zero]
  exact LinearMap.congr_fun he z

end Langlands.Archimedean.HarishChandraPair
