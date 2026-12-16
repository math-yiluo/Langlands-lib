import Langlands.GroupScheme.ComponentGaloisContinuityProof
import Langlands.GroupScheme.Rational.TorusConjugatorGaloisCocycle
import Langlands.GroupScheme.Rational.RelativeRoots

/-! # Projection of transporter differences to the Weyl quotient -/

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.GroupScheme

/-- A common finite field of definition for a finite family of geometric points
of an affine group locally of finite type over a field. -/
theorem GaloisPointComparison.exists_finite_fixing_rationalPoints
    (k K : Type u) [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {J : Type u} [Finite J]
    (g : J → rationalPoints (baseChanged k K G)) :
    ∃ E : IntermediateField k K, FiniteDimensional k E ∧
      ∀ σ ∈ E.fixingSubgroup, ∀ i, rationalConjugate k K G σ (g i) = g i := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨E, hE, hfix⟩ := IdentityComponent.exists_finite_fixing_algHoms k K
    (fun i => GaloisPoint.coordinates k G K (baseChangeCoeffEquiv k K G (g i)))
  refine ⟨E, hE, fun σ hσ i => ?_⟩
  apply (baseChangeCoeffEquiv k K G).injective
  rw [baseChangeCoeffEquiv_rationalConjugate]
  apply (GaloisPoint.coordinates k G K).injective
  ext a
  rw [GaloisPoint.coordinates_conjugate]
  exact DFunLike.congr_fun (hfix σ hσ i) a

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
  {T S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "b" => algebraBaseMap F K
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "S_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) S
local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange b) G
local notation "bc" => CategoryTheory.Functor.map (GroupScheme.baseChange b)

/-- The class of the Galois difference of a transporter in the quotient of
normalizer points by centralizer points of the source over `K`. -/
def torusTransporterWeylCocycle
    (i : T.toGrp ⟶ G) (j : S.toGrp ⟶ G)
    {g : rationalPoints G_K} {e : T_K ≅ S_K}
    (hg : bc i ≫ ((G_K).innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ bc j)
    (σ : K ≃ₐ[F] K) : relativeWeylGroup (T := T_K) (bc i) :=
  QuotientGroup.mk (⟨g⁻¹ * rationalConjugate F K G σ g,
    inv_mul_rationalConjugate_mem_normalizerPoints_of_transporters F K i j σ hg⟩ :
      normalizerPoints (T := T_K) (bc i))

/-- The projected transporter difference is trivial on the fixing subgroup
of a finite intermediate field. -/
theorem torusTransporterWeylCocycle_finite_fixing [Algebra.IsAlgebraic F K]
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (i : T.toGrp ⟶ G) (j : S.toGrp ⟶ G)
    {g : rationalPoints G_K} {e : T_K ≅ S_K}
    (hg : bc i ≫ ((G_K).innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ bc j) :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∀ σ ∈ E.fixingSubgroup, torusTransporterWeylCocycle F K i j hg σ = 1 := by
  obtain ⟨E, hE, hfix⟩ := exists_finite_fixing_rationalPoints F K (G := G) (fun _ : PUnit.{u+1} => g)
  refine ⟨E, hE, fun σ hσ => ?_⟩
  have hn : (⟨g⁻¹ * rationalConjugate F K G σ g,
      inv_mul_rationalConjugate_mem_normalizerPoints_of_transporters F K i j σ hg⟩ :
        normalizerPoints (T := T_K) (bc i)) = 1 :=
    Subtype.ext ((congrArg (g⁻¹ * ·) (hfix σ hσ PUnit.unit)).trans (inv_mul_cancel g))
  rw [torusTransporterWeylCocycle, hn]
  rfl

end Langlands.GroupScheme
