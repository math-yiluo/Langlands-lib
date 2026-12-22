import Langlands.Endoscopy.Weighted.CommutingBasis
import Langlands.Galois.Local.AbsoluteDefinitions

/-! # A uniform jet bound for integral Lie conjugates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalModel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.Lie
open ValuativeRel CommutingPerturbation
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (B : IntegralModel ↥𝒪[F] F G) (x : RationalLie.Space G)
  (K : Type u) [Field K] [Algebra F K] [ValuativeRel K]
  [Algebra ↥𝒪[F] ↥𝒪[K]] [Algebra ↥𝒪[F] K]
  [IsScalarTower ↥𝒪[F] ↥𝒪[K] K] [IsScalarTower ↥𝒪[F] F K]

local notation "GK" => CategoryTheory.Functor.obj (GroupScheme.baseChange (Spec.algebraMap F K)) G
local notation "κ" => kernelBaseChangeLinearEquiv F K G K
local notation "xK" => rationalExtension K G x

attribute [local instance] modelAffine

/-- On the extended model, all commuting perturbations by `s` times a
lattice vector have exactly the same integral conjugates. -/
def StableLatticeAt (s : F) : Prop :=
  ∀ w : RationalLie.Space (GK), w ∈ RationalLie.lattice (B.baseChange ↥𝒪[K] K) →
    ⁅xK,w⁆ = 0 → ∀ g : rationalPoints (GK),
    (g • xK ∈ RationalLie.lattice (B.baseChange ↥𝒪[K] K) ↔
      g • (xK + algebraMap F K s • w) ∈ RationalLie.lattice (B.baseChange ↥𝒪[K] K))

variable [LocallyOfFiniteType G.X.hom]

omit [ValuativeRel F] [ValuativeRel K] [Algebra ↥𝒪[F] ↥𝒪[K]] [Algebra ↥𝒪[F] K]
  [IsScalarTower ↥𝒪[F] ↥𝒪[K] K] [IsScalarTower ↥𝒪[F] F K] [LocallyOfFiniteType G.X.hom] in
private theorem conjugate_coefficients (g : rationalPoints (GK)) (y : RationalLie.Space (GK)) :
    (κ) (g • y) = adjoint G K (affineBaseChangeEquiv F K G K
      (AffineWeil.sectionsCoeffEquiv K (GK) g)) ((κ) y) :=
  kernelBaseChangeLinearEquiv_adjoint F K G (AffineWeil.sectionsCoeffEquiv K (GK) g) y

variable [ValuativeExtension F K]

private theorem stableLatticeAt_of_coordinates {d : ℕ}
    (b : Module.Basis (Fin d) F (RationalLie.Space G)) (hB : B.IsSmooth)
    (hb : ∀ y, y ∈ RationalLie.lattice B ↔ ∀ i, b.equivFun y i ∈ 𝒪[F])
    {s r : F} (hs : s <ᵥ r)
    (h : ∀ w : Additive (lieKernel G K),
      SmallCoordinates (finiteCoordinatesOfBasis G b) (algebraMap F K r) w →
      ⁅lieKernelMapLinear G (Algebra.ofId F K) x,w⁆ = 0 → ∀ g : AffinePoints G K,
      (IntegralCoordinates (finiteCoordinatesOfBasis G b)
          (adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K) x)) ↔
        IntegralCoordinates (finiteCoordinatesOfBasis G b)
          (adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K) x + w)))) :
    StableLatticeAt B x K s := by
  intro w hw hc g
  have e : (κ) (xK) = lieKernelMapLinear G (Algebra.ofId F K) x :=
    (κ).apply_symm_apply _
  have hc' : ⁅lieKernelMapLinear G (Algebra.ofId F K) x,(κ) w⁆ = 0 := by
    rw [← e, ← kernelBaseChangeLinearEquiv_lie, hc, map_zero]
  have hw' := (lattice_baseChange_iff K b B hB hb w).mp hw
  have hsmall : SmallCoordinates (finiteCoordinatesOfBasis G b) (algebraMap F K r)
      (algebraMap F K s • (κ) w) := by
    intro i
    let E := (finiteCoordinatesOfBasis G b).equiv (.of (CommRingCat.of F) K)
    change E _ i <ᵥ _
    rw [E.map_smul, Pi.smul_apply, smul_eq_mul]
    have he := mul_vle_mul_right (hw' i) (algebraMap F K s)
    rw [mul_one] at he
    exact he.trans_vlt (ValuativeExtension.vlt_iff_vlt.mpr hs)
  rw [lattice_baseChange_iff K b B hB hb, lattice_baseChange_iff K b B hB hb,
    conjugate_coefficients, conjugate_coefficients, (κ).map_add, (κ).map_smul, e]
  exact h _ hsmall (by rw [lie_smul, hc', smul_zero]) _

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Smooth G.X.hom]
  [ConnectedSpace G.X.left]

/-- A ground-field radius works uniformly over all compatible valued extensions. -/
theorem uniform_lattice_radius (hB : B.IsSmooth) (hx : ToralCentralizer G x.toMul) :
    ∃ r : F, r ≠ 0 ∧ ∀ s : F, s <ᵥ r →
      ∀ (L : Type u) [Field L] [Algebra F L] [ValuativeRel L] [ValuativeExtension F L]
        [Algebra ↥𝒪[F] ↥𝒪[L]] [Algebra ↥𝒪[F] L]
        [IsScalarTower ↥𝒪[F] ↥𝒪[L] L] [IsScalarTower ↥𝒪[F] F L],
        StableLatticeAt B x L s := by
  obtain ⟨d, b, hb⟩ := UnipotentHaar.exists_basis_lattice B hB
  obtain ⟨r, hr, _, h⟩ := uniform_integralCoordinates (finiteCoordinatesOfBasis G b) hx
  refine ⟨r, hr, ?_⟩
  intro s hs L _ _ _ _ _ _ _ _
  exact stableLatticeAt_of_coordinates B x L b hB hb hs (h L)

theorem eventually_pow_vlt {π r : F} (hπ : π <ᵥ 1) (hr : r ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N, π ^ n <ᵥ r := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  have hlt (u v : F) : u <ᵥ v ↔ ‖u‖ < ‖v‖ := by
    rw [← not_vle, ← not_le, LocalGalois.localNormedField_le, (valuation F).vle_iff_le]
  have hp : ‖π‖ < 1 := by simpa only [norm_one] using (hlt π 1).mp hπ
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hr) hp
  refine ⟨N, fun n hn => (pow_vle_pow_of_vle_one hπ.vle hn).trans_vlt ?_⟩
  rwa [hlt, norm_pow]

/-- Every exponent above one fixed bound works for every extension and
every rational conjugator, for any choice of topologically nilpotent `π`. -/
theorem uniform_lattice_pow (hB : B.IsSmooth) (hx : ToralCentralizer G x.toMul)
    {π : F} (hπ : π <ᵥ 1) :
    ∃ N : ℕ, ∀ n ≥ N,
      ∀ (L : Type u) [Field L] [Algebra F L] [ValuativeRel L] [ValuativeExtension F L]
        [Algebra ↥𝒪[F] ↥𝒪[L]] [Algebra ↥𝒪[F] L]
        [IsScalarTower ↥𝒪[F] ↥𝒪[L] L] [IsScalarTower ↥𝒪[F] F L],
        StableLatticeAt B x L (π ^ n) := by
  obtain ⟨r, hr, h⟩ := uniform_lattice_radius B x hB hx
  obtain ⟨N, hN⟩ := eventually_pow_vlt hπ hr
  exact ⟨N, fun n hn => h _ (hN n hn)⟩

end Langlands.Endoscopy.Weighted.LocalModel
