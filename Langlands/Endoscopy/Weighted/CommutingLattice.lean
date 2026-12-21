import Langlands.Endoscopy.Weighted.CommutingPerturbation
import Langlands.Endoscopy.Weighted.CommutingToral
import Langlands.Endoscopy.Weighted.SemisimpleLieOrbit
import Langlands.Endoscopy.Weighted.UnipotentHaarProof
import Langlands.BaseChange.WeylDiscriminantTopology

/-! # A uniform neighborhood for the integral adjoint orbit test -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped ValuativeRel

namespace Langlands.Endoscopy.Weighted.RationalLie
open GroupScheme CommutingPerturbation
open scoped GroupScheme.Lie.FieldLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 10000

attribute [local instance] actualDescentLieTop actualDescentLieContinuousAdd
attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {n : ℕ} (ρ : MatrixRepresentation G (Fin n))

/-- Coefficients of the characteristic polynomial of the representation
differential, with the topology of pointwise convergence. -/
def tangentCoefficients (x : Space G) : ℕ → F :=
  (ρ.kernelDifferential F x).charpoly.coeff

theorem tangentCoefficients_smul (g : rationalPoints G) (x : Space G) :
    tangentCoefficients ρ (g • x) = tangentCoefficients ρ x := by
  funext i
  exact congrArg (fun p : Polynomial F => p.coeff i)
    (Ngo.RegularSemisimple.charpoly_conj ρ (AffineWeil.sectionsCoeffEquiv F G g) x)

theorem continuous_tangentCoefficients [TopologicalSpace F] [IsTopologicalRing F] :
    Continuous (tangentCoefficients ρ) := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have hd : Continuous (ρ.kernelDifferential F) :=
    IsModuleTopology.continuous_of_linearMap (ρ.kernelDifferential F)
  exact continuous_pi fun i => (BaseChange.continuous_matrix_charpoly_coeff i).comp hd

variable [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom]
  [ConnectedSpace G.X.left] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Around a regular vector with full torus centralizer, all nearby commuting
vectors have exactly the same integral locus under rational conjugation. -/
theorem eventually_conjugate_mem_lattice_iff (M : IntegralModel ↥𝒪[F] F G)
    (hm : M.IsSmooth) (x : Space G) (hx : ToralCentralizer G x.toMul) :
    ∀ᶠ y in 𝓝 x, ⁅x, y⁆ = 0 → ∀ g : rationalPoints G, (g • x ∈ lattice M ↔ g • y ∈ lattice M) := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : ContinuousSMul F (Space G) := IsModuleTopology.toContinuousSMul F _
  have : IsTopologicalAddGroup (Space G) := IsModuleTopology.isTopologicalAddGroup F _
  obtain ⟨d, b, _⟩ := UnipotentHaar.exists_basis_lattice M hm
  let e : Space G ≃ₜ (Fin d → F) :=
    { b.equivFun.toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap b.equivFun.symm.toLinearMap }
  have : T2Space (Space G) := e.isEmbedding.t2Space
  have hb : Continuous (fun p : Space G × Space G => ⁅p.1,p.2⁆) :=
    IsModuleTopology.continuous_bilinear_of_finite_left (LieAlgebra.ad F (Space G)).toLinearMap
  let P : AddSubgroup (Space G) := M.lieLattice.toAddSubgroup.comap
    (GenericLie.equiv ↥𝒪[F] G).symm.toLinearMap.toAddMonoidHom
  obtain ⟨hc, ho⟩ := UnipotentHaar.isCompact_isOpen_lattice M hm
  obtain ⟨n, σ, hi⟩ := Lie.exists_injective_kernelDifferential (G := G)
  let c := Lie.finiteCoordinates G
  let τ := Lie.adjointRepresentation c
  let f := fun y => (tangentCoefficients τ y, tangentCoefficients σ y)
  have hf : Continuous f :=
    (continuous_tangentCoefficients τ).prodMk (continuous_tangentCoefficients σ)
  have hr : ∀ y z, f y = f x → f z = f 0 → ⁅y, z⁆ = 0 → z = 0 := by
    intro y z hy hz h
    exact commuting_zero (AlgebraicClosure F) c σ hi (hx.baseChange _)
      (Polynomial.ext (congrFun (congrArg Prod.fst hy)))
      (Polynomial.ext (congrFun (congrArg Prod.snd hz))) h
  filter_upwards [eventually_mem_iff (F := F) P hc ho hb f hf x hr] with y hy h g
  exact hy h (conjugation G g) fun v =>
    Prod.ext (tangentCoefficients_smul τ g v) (tangentCoefficients_smul σ g v)

end Langlands.Endoscopy.Weighted.RationalLie
