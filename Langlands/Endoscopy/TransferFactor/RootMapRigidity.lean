import Langlands.Endoscopy.TransferFactor.TitsSection
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.Lie.DimensionInduction
import Langlands.GroupScheme.Lie.SubgroupTangent
import Langlands.GroupScheme.Rational.MonicRootParametrization
import Langlands.GroupScheme.Reductive.SplitIsogenySimpleRootRigidityProof

/-! # Rigidity of normalized root homomorphisms in characteristic zero -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.SplitIsogenySimpleRootRigidity
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

variable {k : Type u} [Field k]

local instance : IsAffineHom (AdditiveGroup k).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of k) 1

private theorem line_spans {M : Type*} [AddCommGroup M] [Module k M]
    (E : M ≃ₗ[k] (Fin 1 → k)) (z v : M) (hne : v ≠ 0) : ∃ c : k, c • v = z := by
  have hv : E v 0 ≠ 0 := by
    intro h
    apply hne
    apply E.injective
    rw [map_zero]
    funext j
    rw [Subsingleton.elim j 0]
    exact h
  refine ⟨E z 0 / E v 0, E.injective ?_⟩
  rw [map_smul]
  funext j
  rw [Subsingleton.elim j 0, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hv]

private theorem tangent_spans (z : Additive ((AdditiveGroup k).lieKernel k)) :
    ∃ c : k, c • Additive.ofMul (PolynomialPoint.vectorTangent (k := k) (A := k)
      (n := 1) (fun _ => 1)) = z := by
  apply line_spans (k := k) (M := Additive ((AdditiveGroup k).lieKernel k))
    (RelativeRoot.vectorLieCoordinates (VectorGroup.coordinates (CommRingCat.of k) 1)
      VectorGroup.isNaturalVectorCoordinates (CommAlgCat.of k k))
  exact PolynomialPoint.vectorTangent_ne_one (k := k) (A := k) (n := 1)
    (fun _ => 1) 0 one_ne_zero

/-- A homomorphism from the additive line to a separated group in characteristic
zero is determined by its value on the unit tangent vector. -/
theorem additiveGroup_hom_ext [CharZero k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsSeparated G.X.hom] {x y : AdditiveGroup k ⟶ G}
    (h : (PolynomialPoint.vectorTangent (k := k) (A := k) (fun _ => 1)).val ≫ x.hom.hom =
      (PolynomialPoint.vectorTangent (k := k) (A := k) (fun _ => 1)).val ≫ y.hom.hom) :
    x = y := by
  let hV : RelativeRoot.IsVectorGroupOfDimension (AdditiveGroup k) 1 :=
    ⟨VectorGroup.coordinates (CommRingCat.of k) 1, VectorGroup.isNaturalVectorCoordinates⟩
  let := hV.smooth
  let := hV.connectedSpace
  obtain ⟨C, i, hrep, hi⟩ := homEqualizerSubgroup_isClosedRepresentable x y
  have : IsClosedImmersion i.hom.hom.left := hi
  have : IsAffineHom C.X.hom := by
    rw [← Over.w i.hom.hom]
    infer_instance
  have : LocallyOfFiniteType C.X.hom := by
    rw [← Over.w i.hom.hom]
    infer_instance
  have : Smooth C.X.hom := affineCartierSmooth k C inferInstance inferInstance
  have : IsIso i := by
    apply Lie.isIso_of_surjective_targetMapLinear i hi
    intro z
    change z ∈ LinearMap.range (Lie.targetMapLinear i k)
    rw [← (homEqualizerSubgroup x y).lie_eq_range k i hrep]
    obtain ⟨c, rfl⟩ := tangent_spans z
    exact Submodule.smul_mem _ c h
  apply (cancel_epi i).mp
  exact (range_le_homEqualizerSubgroup_iff x y i).mp (le_of_eq hrep.2)

/-- The prescribed root vector determines the normalized root homomorphism. -/
theorem IsNormalizedRootHom.unique [CharZero k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {i : T.toGrp ⟶ G} {α : characterLattice T} {X : G.lieKernel k}
    {x y : AdditiveGroup k ⟶ G} (hx : IsNormalizedRootHom i α X x)
    (hy : IsNormalizedRootHom i α X y) : x = y :=
  additiveGroup_hom_ext (hx.2.trans hy.2.symm)

/-- The space of root parametrizations with a specified tangent vector. -/
def NormalizedRootHom {G : GroupScheme (Spec (CommRingCat.of k))}
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ G)
    (α : characterLattice T) (X : G.lieKernel k) :=
  {x : AdditiveGroup k ⟶ G // IsNormalizedRootHom i α X x}

instance [CharZero k] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ G)
    (α : characterLattice T) (X : G.lieKernel k) :
    Subsingleton (NormalizedRootHom i α X) where
  allEq x y := Subtype.ext (x.property.unique y.property)

end Langlands.Endoscopy.TransferFactor
