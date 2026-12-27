import Langlands.Endoscopy.Weighted.SplitLeviLattice
import Langlands.Endoscopy.Weighted.PinnedUnramifiedDescent
import Langlands.Endoscopy.Weighted.UnramifiedDiagonalization
import Langlands.Endoscopy.Weighted.FacetHyperspecialDescent
import Langlands.Endoscopy.Weighted.ScalarLattice

/-! # Integrality of the unramified toral target -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GeometricLie
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable LocalModel
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom]
private local instance affine {E : Type u} [Field E] [Algebra F E] :
    IsAffineHom (baseChanged F E G).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F E)))

namespace RationalLie

private theorem span_extension [LocallyOfFiniteType G.X.hom] (E : Type u) [Field E] [Algebra F E]
    {n : ℕ} (b : Fin n → Space G) (hb : ∀ y : Space G, ∃ c : Fin n → F, y = ∑ i, c i • b i)
    (x : Space (baseChanged F E G)) : ∃ z : Fin n → E, x = ∑ i, z i • extend E (b i) := by
  let κ := Lie.kernelBaseChangeLinearEquiv F E G E
  have hp : ∃ z : Fin n → E, κ x =
      ∑ i, z i • lieKernelMapLinear G (Algebra.ofId F E) (b i) := by
    obtain ⟨t, ht⟩ := (Lie.kernelScalarExtension G E).surjective (κ x)
    rw [← ht]
    clear ht
    induction t using TensorProduct.inductionOn with
    | tmul a y =>
      obtain ⟨c, rfl⟩ := hb y
      refine ⟨fun i => a * algebraMap F E (c i), ?_⟩
      rw [Lie.kernelScalarExtension_tmul, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smulₛₗ, mul_smul]
      rfl
    | add s t hs ht =>
      obtain ⟨z, hz⟩ := hs
      obtain ⟨w, hw⟩ := ht
      refine ⟨fun i => z i + w i, ?_⟩
      rw [map_add, hz, hw, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm
  obtain ⟨z, hz⟩ := hp
  refine ⟨z, κ.injective ?_⟩
  rw [hz, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  exact congrArg (z i • ·) (κ.apply_symm_apply _).symm

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
local notation "L" => inertiaFixedField F
local notation "K" => SeparableClosure F
local notation "G₀" => baseChanged F (L) G

/-- Realize a Lie vector over the maximal unramified extension in the
geometric Lie algebra of the original group. -/
def unramifiedImage (x : Space G₀) : Additive (lieKernel G K) :=
  Lie.kernelBaseChangeLinearEquiv F (L) G K (GeometricLie.extend K G₀ x).val

/-- The geometric lattice detects integrality over the inertia fixed field. -/
theorem mem_unramifiedLattice_of_image [LocallyOfFiniteType G.X.hom]
    (B : IntegralModel ↥𝒪[F] F G) (hB : B.IsSmooth) (x : Space G₀)
    (hx : unramifiedImage x ∈ geometricLattice B) : x ∈ unramifiedLattice B := by
  obtain ⟨n, b, e, hb, hsymm, hspan, hl⟩ := integralBasis B hB
  obtain ⟨z, rfl⟩ := span_extension (L) b hspan x
  have he : e (unramifiedImage (∑ i, z i • extend (L) (b i))) = fun i => (z i : K) := by
    apply e.symm.injective
    rw [e.symm_apply_apply, hsymm]
    change Lie.kernelBaseChangeLinearEquiv F (L) G K
      (lieKernelMapLinear G₀ (Algebra.ofId (L) K) (∑ i, z i • extend (L) (b i))) = _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smulₛₗ, map_smul]
    exact congrArg ((z i : K) • ·) (rationalExtension_coefficients (L) K (b i))
  have hz (i : Fin n) : z i ∈ fixedFieldIntegers F := by
    have hi := (hl _).mp hx i
    rwa [he, ← mem_fixedFieldIntegers_iff_addValuation] at hi
  let E := (GenericLie.equiv (fixedFieldIntegers F) G₀).symm
  have hsum : E (∑ i, z i • extend (L) (b i)) =
      ∑ i, (⟨z i, hz i⟩ : fixedFieldIntegers F) • E (extend (L) (b i)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, GenericLie.smul_def]
    rfl
  change E (∑ i, z i • extend (L) (b i)) ∈ B.baseChangeUnramified.lieLattice
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    ((extend_mem_unramifiedLattice_iff B (b i)).mpr (hb i))

end RationalLie

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {D : BasedDatum} {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}
    {b : RegularParameter π ρ S} {Z : ToralPoint D (SeparableClosure F)}
local notation "L" => inertiaFixedField F
local notation "K" => SeparableClosure F
local notation "O" => extensionIntegers F (SeparableClosure F)
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower

/-- An unramified diagonalizer with integral toral coordinates has integral target. -/
theorem LocalLevi.ToralModel.diagonal_mem (A : C.ToralModel)
    {x : RationalLie.Space C.M} {g : rationalPoints (baseChanged F (L) C.M)}
    (hg : C.Diagonalizes x Z (towerPoint K C.M g)) (hZ : ∀ χ, 0 ≤ ν (Z χ)) :
    g • RationalLie.extend (L) x ∈ RationalLie.unramifiedLattice A.levi := by
  obtain ⟨ξ, hξ, he⟩ := hg
  apply RationalLie.mem_unramifiedLattice_of_image A.levi A.reductive.smooth
  rw [RationalLie.unramifiedImage, towerPoint_smul]
  change adjoint C.M K (towerPoint K C.M g) (extend K C.M x).val ∈ _
  rw [he, ← Lie.kernelBaseChangeLinearEquiv_target F K K C.P.inclusion,
    mem_geometricLattice_iff_baseChange A.levi O A.reductive.smooth Facet.integers_iff,
    extendedLie, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact A.toral_mem hZ hξ

/-- Reduction of unramified diagonalization to integrality of simple transitions. -/
theorem LocalLieFamily.unramified_of_unitSteps
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
    (A : C.ToralModel) (p : ℕ) [Fact p.Prime] [CharP F p]
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup)
    (hr : ∀ i ∈ S, ∀ j ∈ S, D.datum.reflectionPerm i j ∈ S)
    (hz : toralOrbit S Z = b.val) (hb : b.Integral)
    (hu : ∀ i ∈ S, ν (Z (D.datum.root i)) = 0) (hs : U.unitSteps ≤ modelPoints A.levi) :
    A.UnramifiedDiagonalization (U.y b) Z := by
  obtain ⟨g, hg, hd⟩ := U.pinned_unramified A p hw hr hz hb hu hs
  exact ⟨g, hg, A.diagonal_mem hg ((b.integral_iff hz).mp hb), hd⟩

end Langlands.Endoscopy.Weighted
