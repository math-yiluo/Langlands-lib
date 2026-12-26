import Langlands.Endoscopy.Weighted.IntegralToralBound
import Langlands.Endoscopy.Weighted.UnramifiedUnitLangProof
import Langlands.GroupScheme.UnramifiedSubgroupCosetProof
import Langlands.GroupScheme.IntegralModel.UnramifiedIntegralPointAction
import Langlands.GroupScheme.Lie.RegularTorusDescent

/-! # Descent of integral Lie orbits from the maximal unramified extension -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RationalLie
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open GroupScheme.GaloisPointComparison Langlands.LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj RationalLie
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (M : IntegralModel ↥𝒪[F] F G)
local notation "L" => inertiaFixedField F
local notation "G₀" => baseChanged F (L) G
local notation "U" => M.baseChangeUnramified.integralPoints
private local instance affine : IsAffineHom (G₀).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F (L))))

/-- The integral Lie lattice over the maximal unramified extension. -/
def unramifiedLattice : Set (Space G₀) :=
  {y | (GenericLie.equiv (fixedFieldIntegers F) G₀).symm y ∈ M.baseChangeUnramified.lieLattice}

theorem extend_mem_unramifiedLattice_iff (x : Space G) :
    extend (L) x ∈ unramifiedLattice M ↔ x ∈ lattice M :=
  M.baseChangeMap_mem_lieLattice_baseChangeUnramified_iff ((GenericLie.equiv ↥𝒪[F] G).symm x)

theorem smul_mem_unramifiedLattice {k : rationalPoints G₀} (hk : k ∈ U)
    {x : Space G₀} (hx : x ∈ unramifiedLattice M) : k • x ∈ unramifiedLattice M := by
  have h := M.baseChangeUnramified.adjoint_mem_lieLattice hk
    (show (GenericLie.equiv (fixedFieldIntegers F) G₀).symm x ∈
      M.baseChangeUnramified.lieLattice from hx)
  rw [GenericLie.adjoint_apply, LinearEquiv.apply_symm_apply] at h
  exact h

variable [LocallyOfFiniteType G.X.hom]

/-- A conjugate in the lattice descends to the rational orbit if the
transporter changes by left multiplication by units under Galois. -/
theorem exists_integral_of_defect (hM : IsReductive M.group) (x : Space G)
    (g : rationalPoints G₀) (hx : g • extend (L) x ∈ unramifiedLattice M)
    (hd : ∀ σ : (L) ≃ₐ[F] (L), g * (rationalConjugate F (L) G σ g)⁻¹ ∈ U) :
    ∃ a : rationalPoints G, a • x ∈ lattice M := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨h, hh, a, ha⟩ := M.exists_mem_baseChangeUnramified_integralPoints_mul_mem_range
    hM.smooth (UnramifiedUnitLangProof.connectedSpace_specialFibre M hM) g⁻¹
    (fun σ => by rw [inv_inv, map_inv]; exact hd σ)
  refine ⟨a⁻¹, (extend_mem_unramifiedLattice_iff M _).mp ?_⟩
  rw [extend_action, map_inv, ha, mul_inv_rev, inv_inv, mul_smul]
  exact smul_mem_unramifiedLattice M ((U).inv_mem hh) hx

/-- Descent of an integral transporter using a smooth connected model of
the stabilizer upstairs with the induced subgroup of integral points. -/
theorem descend_integral_transporter {x y : Space G}
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    (j : H ⟶ G) (hj : (Lie.elementCentralizer G x.toMul).IsRepresentedBy j)
    (N : IntegralModel (fixedFieldIntegers F) (L) (baseChanged F (L) H))
    (hn : N.IsSmooth) (hc : N.HasConnectedFibres)
    (hu : N.integralPoints = (U).comap (rationalPoints.map
      ((GroupScheme.baseChange (baseMap F (L))).map j)))
    (g : rationalPoints G₀) (hg : g ∈ U) (he : g • extend (L) x = extend (L) y) :
    ∃ a ∈ M.integralPoints, a • x = y := by
  let : Mono j.hom.hom := hj.1
  let i := (GroupScheme.baseChange (baseMap F (L))).map j
  have hs : stabilizer (rationalPoints G₀) (extend (L) x) = (rationalPoints.map i).range := by
    have hr := Lie.elementCentralizer_isRepresentedBy_baseChange (K := L) x.toMul j hj
    rw [stabilizer_eq_elementCentralizer]
    exact congrArg (fun S => SubgroupFunctor.carrier S (Over.mk (𝟙 _))) hr.2.symm
  have hstable : ∀ σ : (L) ≃ₐ[F] (L), ∀ a ∈ N.integralPoints,
      rationalConjugate F (L) H σ a ∈ N.integralPoints := by
    intro σ a ha
    rw [hu, Subgroup.mem_comap] at ha ⊢
    rw [rationalPoints.map_apply, ← rationalConjugate_naturality F (L) j σ a]
    exact (M.mem_baseChangeUnramified_integralPoints_rationalConjugate_iff σ _).mpr ha
  have himage : N.integralPoints.map (rationalPoints.map i) =
      (U) ⊓ stabilizer (rationalPoints G₀) (extend (L) x) := by
    rw [hu, Subgroup.map_comap_eq, hs, inf_comm]
  have hrep := unramifiedSubgroupCoset F G H j N hn hc hstable
  unfold HasRationalCosetRepresentatives at hrep
  rw [himage] at hrep
  have hdef (σ : (L) ≃ₐ[F] (L)) : g⁻¹ * rationalConjugate F (L) G σ g ∈
      (U) ⊓ stabilizer (rationalPoints G₀) (extend (L) x) := by
    rw [Subgroup.mem_inf]
    refine ⟨(U).mul_mem ((U).inv_mem hg)
      ((M.mem_baseChangeUnramified_integralPoints_rationalConjugate_iff σ g).mpr hg), ?_⟩
    have h := congrArg (Lie.baseChangeGaloisEquiv F (L) G σ) he
    rw [conjugate_smul, conjugate_extend, conjugate_extend] at h
    rw [mem_stabilizer_iff, mul_smul, h, ← he, inv_smul_smul]
  obtain ⟨k, hk, a, ha⟩ := hrep g hdef
  refine ⟨a, (M.mem_integralPoints_rationalExtend_iff_unramified a).mp ?_, ?_⟩
  · rw [ha]
    exact (U).mul_mem hg hk.1
  · have hy : extend (L) (a • x) = extend (L) y := by
      rw [extend_action, ha, mul_smul, mem_stabilizer_iff.mp hk.2, he]
    apply Additive.toMul.injective
    exact Lie.kernelFieldExtension_injective (K := L) G (congrArg Additive.toMul hy)

end Langlands.Endoscopy.Weighted.RationalLie
