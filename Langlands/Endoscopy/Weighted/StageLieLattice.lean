import Langlands.Endoscopy.Weighted.RootCoordinateDescent
import Langlands.Endoscopy.Weighted.UnramifiedToralLattice

/-! # Detecting the Lie lattice at finite unramified stages -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable LocalModel
open GeometricLie PrimeDescent
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom]
private local instance affine {E : Type u} [Field E] [Algebra F E] :
    IsAffineHom (baseChanged F E G).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F E)))
private local instance finiteType {E : Type u} [Field E] [Algebra F E] [LocallyOfFiniteType G.X.hom] :
    LocallyOfFiniteType (baseChanged F E G).X.hom :=
  inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd G.X.hom (baseMap F E)))

local notation "Ω" => SeparableClosure F
namespace RationalLie
variable (E : IntermediateField F (SeparableClosure F))

/-- The geometric image of a Lie vector defined over an intermediate field. -/
def towerImage (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] :
    Space (baseChanged F E G) →ₛₗ[E.val.toRingHom] Additive (lieKernel G Ω) where
  toFun x := Lie.kernelBaseChangeLinearEquiv F E G Ω
    (lieKernelMapLinear (baseChanged F E G) (Algebra.ofId E Ω) x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' a x := by rw [map_smulₛₗ, map_smul]; rfl

theorem towerImage_extend (x : Space G) :
    towerImage E G (extend E x) = (GeometricLie.extend Ω G x).val :=
  rationalExtension_coefficients E Ω x

theorem towerImage_injective [LocallyOfFiniteType G.X.hom] :
    Function.Injective (towerImage E G) :=
  (Lie.kernelBaseChangeLinearEquiv F E G Ω).injective.comp
    (Lie.lieKernelMapLinear_base_injective E Ω (baseChanged F E G))

theorem towerImage_smul (g : rationalPoints (baseChanged F E G)) (x : Space G) :
    towerImage E G (g • extend E x) = towerPoint Ω G g • (GeometricLie.extend Ω G x).val := by
  change Lie.kernelBaseChangeLinearEquiv F E G Ω
    (GeometricLie.extend Ω (baseChanged F E G) (g • extend E x)).val = _
  rw [towerPoint_smul]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [LocallyOfFiniteType G.X.hom] (B : IntegralModel ↥𝒪[F] F G)

open private RationalLie.span_extension from Langlands.Endoscopy.Weighted.UnramifiedToralLattice

/-- The geometric lattice detects and preserves stage integrality. -/
theorem towerImage_mem_iff (hB : B.IsSmooth) (Q : UnramifiedStage F)
    (x : Space (baseChanged F Q.K G)) :
    towerImage Q.K G x ∈ geometricLattice B ↔ x ∈ lattice (B.baseChangeValued Q.K) := by
  let : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation Q.K) :=
    { val_isEquiv_comap := by
        intro a b
        change ValuativeRel.valuation F a ≤ ValuativeRel.valuation F b ↔
          ValuativeRel.valuation Q.K (algebraMap F Q.K a) ≤
            ValuativeRel.valuation Q.K (algebraMap F Q.K b)
        simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle] }
  constructor
  · intro hx
    obtain ⟨n, b, e, hb, hsymm, hspan, hl⟩ := integralBasis B hB
    obtain ⟨z, rfl⟩ := RationalLie.span_extension Q.K b hspan x
    have he : e (towerImage Q.K G (∑ i, z i • extend Q.K (b i))) = fun i => (z i : Ω) := by
      apply e.symm.injective
      rw [e.symm_apply_apply, hsymm, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smulₛₗ, towerImage_extend]
      rfl
    have hz (i : Fin n) : z i ∈ 𝒪[Q.K] := by
      have hi := (hl _).mp hx i
      rwa [he, Q.integral_iff] at hi
    let κ := (GenericLie.equiv ↥𝒪[Q.K] (baseChanged F Q.K G)).symm
    have hsum : κ (∑ i, z i • extend Q.K (b i)) =
        ∑ i, (⟨z i, hz i⟩ : ↥𝒪[Q.K]) • κ (extend Q.K (b i)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, GenericLie.smul_def]
      rfl
    change κ (∑ i, z i • extend Q.K (b i)) ∈ (B.baseChangeValued Q.K).lieLattice
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (rationalExtension_mem B Q.K (hb i))
  · refine induction_baseChange B Q.K hB
      (fun y => towerImage Q.K G y ∈ geometricLattice B) ?_ ?_ x
    · intro y z hy hz
      rw [map_add]
      exact add_mem_geometricLattice B hy hz
    · intro a y hy
      change towerImage Q.K G ((a : Q.K) • extend Q.K y) ∈ _
      rw [map_smulₛₗ, towerImage_extend]
      exact smul_extend_mem_geometricLattice B ((Q.integral_iff a).mpr a.property) hy

end RationalLie

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {D : BasedDatum} {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}
    {Z : ToralPoint D (SeparableClosure F)}
local notation "O" => extensionIntegers F (SeparableClosure F)
attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower

theorem LocalLevi.ToralModel.stage_diagonal_mem (A : C.ToralModel) {Q : UnramifiedStage F}
    {x : RationalLie.Space C.M} {g : rationalPoints (baseChanged F Q.K C.M)}
    (hg : C.Diagonalizes x Z (towerPoint Ω C.M g))
    (hZ : ∀ χ, 0 ≤ LocalField.algebraicExtensionAddValuation F Ω (Z χ)) :
    g • RationalLie.extend Q.K x ∈ RationalLie.lattice (A.levi.baseChangeValued Q.K) := by
  obtain ⟨ξ, hξ, he⟩ := hg
  rw [← RationalLie.towerImage_mem_iff A.levi A.reductive.smooth, RationalLie.towerImage_smul]
  change adjoint C.M Ω (towerPoint Ω C.M g) (GeometricLie.extend Ω C.M x).val ∈ _
  rw [he, ← Lie.kernelBaseChangeLinearEquiv_target F Ω Ω C.P.inclusion,
    mem_geometricLattice_iff_baseChange A.levi O A.reductive.smooth Facet.integers_iff,
    extendedLie, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact A.toral_mem hZ hξ

end Langlands.Endoscopy.Weighted
