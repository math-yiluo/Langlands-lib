import Langlands.Endoscopy.Weighted.StageLieLattice
import Langlands.Endoscopy.Weighted.ToralPoleDecomposition

/-! # Integral displacement along a root coordinate at a finite unramified stage -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open GroupScheme.GaloisPointComparison GeometricLie LocalModel PrimeDescent LocalGalois
open Geometry.Building.SplitIntegralPinning GroupScheme.SplitExistence
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 70000
set_option maxRecDepth 14000

attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "Ω" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "O" => extensionIntegers F (SeparableClosure F)

namespace PrimeDescent.UnramifiedStage

theorem integral_div_uniformizer (Q : UnramifiedStage F) {d : Ω} (hd : 1 ≤ ν d) :
    0 ≤ ν (((LocalField.uniformizer Q.K : Q.K) : Ω)⁻¹ * d) := by
  have h : 0 ≤ ν (((LocalField.uniformizer Q.K)⁻¹ *
      algebraMap F Q.K (LocalField.uniformizer F) : Q.K) : Ω) := by
    rw [Q.integral_iff, ← FML.ord_nonneg_iff_mem_integer, FML.ord_mul,
      AddValuation.map_inv, Q.ord, LocalField.ord_uniformizer, LocalField.ord_uniformizer]
    norm_num
  have hπ : ν (algebraMap F Ω (LocalField.uniformizer F)) = 1 := by
    simpa using LocalField.algebraicExtensionAddValuation_base_of_ord_eq F Ω
      (n := 1) (LocalField.ord_uniformizer F)
  change 0 ≤ ν (((LocalField.uniformizer Q.K : Q.K) : Ω)⁻¹ *
    algebraMap F Ω (LocalField.uniformizer F)) at h
  rw [AddValuation.map_mul, hπ] at h
  rw [AddValuation.map_mul]
  exact h.trans (add_le_add_right hd _)

end PrimeDescent.UnramifiedStage

namespace RationalLie
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- The displacement condition for a root parameter in `ToralPoleLine`. -/
def PoleDisplacement (M : IntegralModel ↥𝒪[F] F G) (z : Space G)
    (u : F → rationalPoints G) : Prop :=
  ∃ X ∈ lattice M, ∀ s, (u s)⁻¹ • z = z + (s * LocalField.uniformizer F) • X

theorem poleDisplacement_of_image {K : Type u} [Field K] {σ : F →+* K}
    {V : Type u} [AddCommGroup V] [Module K V]
    {M : IntegralModel ↥𝒪[F] F G} {z : Space G} {u : F → rationalPoints G}
    (f : Space G →ₛₗ[σ] V) (hf : Function.Injective f) (d : K) (v : V)
    (hact : ∀ s, f ((u s)⁻¹ • z) = f z + (σ s * d) • v)
    (hmem : ∀ y, f y = ((σ (LocalField.uniformizer F))⁻¹ * d) • v → y ∈ lattice M) :
    PoleDisplacement M z u := by
  let Y := (u 1)⁻¹ • z - z
  have he : f Y = d • v := by
    unfold Y
    rw [map_sub, hact, map_one, one_mul, add_sub_cancel_left]
  refine ⟨(LocalField.uniformizer F)⁻¹ • Y, hmem _ ?_, fun s => hf ?_⟩
  · rw [map_smulₛₗ, map_inv₀, he, smul_smul]
  · rw [hact, map_add, ← mul_smul, mul_inv_cancel_right₀ (LocalField.uniformizer_ne_zero F),
      map_smulₛₗ, he, smul_smul]

end RationalLie

namespace LocalLevi.ToralModel
open scoped GeometricLie
private local instance (priority := high) stageAction
    {E : Type u} [Field E] {H : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom H.X.hom] :
    SMul (rationalPoints H) (RationalLie.Space H) :=
  (RationalLie.rationalAdjoint H).toSMul
private local instance (priority := high) stageScalar
    {E : Type u} [Field E] {H : GroupScheme (Spec (CommRingCat.of E))} :
    SMul E (RationalLie.Space H) := lieKernelSMul H

private local instance affine {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {E : Type u} [Field E] [Algebra F E] : IsAffineHom (baseChanged F E G).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F E)))

private theorem linear_action {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) {x y z : V} {a : K}
    (h : z = x + a • y) : e z = e x + a • e y := by
  rw [h, e.map_add, e.map_smul]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem transport_action {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {E : IntermediateField F (SeparableClosure F)}
    {x : RationalLie.Space G} {g u : rationalPoints (baseChanged F E G)}
    {h : rationalPoints (baseChanged F Ω G)} {a : Ω}
    {v w : RationalLie.Space (baseChanged F Ω G)}
    (hu : towerPoint Ω G u = overField Ω G h)
    (hg : towerPoint Ω G g • (GeometricLie.extend Ω G x).val =
      Lie.kernelBaseChangeLinearEquiv F Ω G Ω v)
    (ha : adjoint _ Ω (AffineWeil.sectionsCoeffEquiv Ω _ h⁻¹) v = v + a • w) :
    RationalLie.towerImage E G (u⁻¹ • g • RationalLie.extend E x) =
      RationalLie.towerImage E G (g • RationalLie.extend E x) +
        a • Lie.kernelBaseChangeLinearEquiv F Ω G Ω w := by
  rw [← mul_smul, RationalLie.towerImage_smul, RationalLie.towerImage_smul,
    map_mul, map_inv, hu, ← map_inv, mul_smul, hg]
  refine (Lie.kernelBaseChangeLinearEquiv_adjoint F Ω G (A := Ω)
    (AffineWeil.sectionsCoeffEquiv Ω _ h⁻¹) v).symm.trans ?_
  exact linear_action (Lie.kernelBaseChangeLinearEquiv F Ω G Ω) ha


variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} (A : C.ToralModel)
    (r : KostantRootMaps C.P.toSplitPinning (fun _ => 1))
    {i : C.P.toSplitPinning.rootIndex}
    (N : KostantRootMaps.RootLift C.P.toSplitPinning A.fixedIntegral i)
    {Q : UnramifiedStage F} (hQ : Q.Covers π)
    {x : RationalLie.Space C.M} {Z : ToralPoint D (SeparableClosure F)}
    {g : rationalPoints (baseChanged F Q.K C.M)}
local notation "τ" => RationalLie.towerImage Q.K C.M
local notation "u₊" => A.upperAt r N hQ.fixing_le
local notation "z₀" => g • RationalLie.extend Q.K x
local notation "κ" => Lie.kernelBaseChangeLinearEquiv F Ω C.M Ω

/-- The inverse root element adds the parameter times the root value in the
pinned root direction, after passage to the separable closure. -/
theorem upperAt_action (hg : C.Diagonalizes x Z (towerPoint Ω C.M g)) (s : Q.K) :
    τ ((u₊ s)⁻¹ • z₀) = τ z₀ + ((s : Ω) * Z (D.datum.root (C.L.index i).val)) •
      κ (N.upperVector r) := by
  obtain ⟨ξ, hξ, he⟩ := hg
  rw [← Lie.kernelBaseChangeLinearEquiv_target F Ω Ω C.P.inclusion] at he
  have hu := N.upper_action r hξ (s : Ω)
  rw [N.binary_upper, ← C.L.root, C.L.coordinates_apply] at hu
  exact transport_action (v := toralVector C.P.toSplitPinning ξ)
    (A.upperAt_spec r N hQ.fixing_le s) he hu

theorem upperAt_displacement (h : C.Integral)
    (hg : C.Diagonalizes x Z (towerPoint Ω C.M g))
    (hd : 1 ≤ ν (Z (D.datum.root (C.L.index i).val))) :
    RationalLie.PoleDisplacement (A.levi.baseChangeValued Q.K) z₀ u₊ := by
  refine RationalLie.poleDisplacement_of_image τ (RationalLie.towerImage_injective Q.K)
    (Z (D.datum.root (C.L.index i).val)) (κ (N.upperVector r))
    (A.upperAt_action r N hQ hg) ?_
  intro y hy
  rw [← RationalLie.towerImage_mem_iff A.levi A.reductive.smooth, hy, ← (κ).map_smul,
    mem_geometricLattice_iff_baseChange A.levi O A.reductive.smooth Facet.integers_iff,
    extendedLie, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact (A.upper_primitive N r h N.mem.1 _).mpr
    ((Facet.integers_iff _).mp (Q.integral_div_uniformizer hd))

end LocalLevi.ToralModel
end Langlands.Endoscopy.Weighted
