import Langlands.Geometry.FormalGroup.DieudonneCovectorReconstructionHom
import Langlands.Geometry.FormalGroup.DieudonneCovectorEtaleFrobenius
import Mathlib.RingTheory.Smooth.Fiber

/-! # The étale criterion for the primitive Dieudonné module -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace Langlands.FiniteDieudonneModule

open DieudonneCovectors WittCovector GroupScheme.AffineCoordinates GroupScheme.Cartier.FiniteDual

universe u

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  (T : FinitePGroupScheme p k)

attribute [local instance] coordinateCharP

local notation "A" => hopfAlgebra (CommGroupScheme.toGrp (FinitePGroupScheme.G T))
local notation "D" => finiteModule p k T

local notation "σ" => WittVector.frobeniusEquiv p k
local instance sigmaPair : RingHomInvPair (σ).toRingHom (σ).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ
local instance sigmaPairInv : RingHomInvPair (σ).symm.toRingHom (σ).toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

/-- The arithmetic Frobenius equivalence for a finite étale group. -/
def etaleFrobenius [Etale T.G.X.hom] : (D).X ≃ₛₗ[(WittVector.frobeniusEquiv p k).toRingHom] (D).X :=
  LinearEquiv.ofBijective (D).F (frobenius_bijective_of_finiteEtale p k T.G)

theorem unramified_of_surjective (h : HasAffinePointReconstruction p k T)
    (hf : Function.Surjective (D).F) : Algebra.FormallyUnramified k A := by
  apply Algebra.FormallyUnramified.iff_comp_injective.mpr
  intro B _ _ I hI a b hab
  rcases subsingleton_or_nontrivial B with hB|hB
  · exact AlgHom.ext fun _ => Subsingleton.elim _ _
  have : CharP B p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have he (z : A) : a (z ^ p) = b (z ^ p) := by
    have hz : a z - b z ∈ I := Ideal.Quotient.eq.mp (DFunLike.congr_fun hab z)
    have hp : I ^ p ≤ I ^ 2 := Ideal.pow_le_pow_right (Fact.out : p.Prime).two_le
    rw [hI] at hp
    rw [map_pow, map_pow, ← sub_eq_zero, ← sub_pow_char]
    exact hp (Ideal.pow_mem_pow hz _)
  apply pointEvaluation_ext p k T h
  intro x
  obtain ⟨y,rfl⟩ := hf x
  apply Full.ext
  intro i
  exact he ((show ofGroupScheme p k T.G from y).val.coeff i)

theorem etale_iff (h : HasAffinePointReconstruction p k T) :
    Etale T.G.X.hom ↔ Function.Bijective (D).F := by
  constructor
  · intro ht
    exact (etaleFrobenius T).bijective
  intro hf
  have : Algebra.FormallyUnramified k A := unramified_of_surjective T h hf.2
  have : Module.Finite k A := hopfAlgebra_finite T.G.toGrp
  have : Algebra.FinitePresentation k A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hA : Algebra.Etale k A := Algebra.Etale.of_formallyUnramified_of_flat
  let U := (hopfSpec (CommRingCat.of k)).obj (op A)
  have : Etale U.X.hom := by
    change Etale ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of (CommRingCat.of k) A))).hom
    rw [algSpec_obj_hom]
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr hA)
  let e := hopfSpecIso T.G.toGrp
  have he : T.G.X.hom = e.inv.hom.hom.left ≫ U.X.hom := (Over.w e.inv.hom.hom).symm
  rw [he]
  have : IsIso e.inv.hom.hom.left := by
    change IsIso ((Over.forget _).mapIso ((Grp.forget _).mapIso e)).inv
    infer_instance
  infer_instance

end Langlands.FiniteDieudonneModule
