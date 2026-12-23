import Langlands.Endoscopy.Weighted.LocalFaceCell
import Langlands.GroupScheme.Dynamic.CentralizerReductiveProof
import Langlands.GroupScheme.Reductive.SplitRootLieLineProof

/-! # The discriminant in the Levi of a rational face -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Langlands.Ngo
open Nonstandard GeometricLie RationalLie
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

/-- The toral determinant with a given enumeration of the roots. -/
theorem GeometricLie.discriminant_of_root_range
    {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffineHom T.toGrp.X.hom]
    (hG : IsConnectedReductive G) (hT : IsSplitTorus T.toGrp)
    (t : T.toGrp ⟶ G) (ht : IsMaximalTorus t)
    {I : Type*} [Fintype I] (r : I → characterLattice T)
    (hi : Function.Injective r) (he : roots t = Set.range r)
    {ξ : lieKernel T.toGrp k} {x : toralAlgebra k (characterLattice T) →ₐ[k] k}
    (hx : IsToralTangent ξ x) (hr : ∀ i, x (toralLinear k (r i)) ≠ 0) :
    lieDiscriminant k (Lie.targetMapLinear t k (Additive.ofMul ξ)) =
      ∏ i, x (toralLinear k (r i)) := by
  classical
  let := hG.smooth
  let W := weightSpace t
  let A := LieAlgebra.ad k _ (Lie.targetMapLinear t k (Additive.ofMul ξ))
  have ha (χ : characterLattice T) (v : Additive (lieKernel G k)) (hv : v ∈ W χ) :
      A v = x (toralLinear k χ) • v := by
    let c := Lie.finiteCoordinates G
    apply (c.equiv (.of _ k)).injective
    rw [hx, LieAlgebra.ad_apply, ← Lie.adjointDifferentialLieHom_apply_bracket c, map_smul]
    exact Lie.adjointDifferentialFamily_targetMap_of_mem_weightSpace c t hv ξ
  let R := fun i => W (r i)
  have hw := isInternal_weightSpace_of_isSplitTorus k G T hT t
  have h : A.range ≤ iSup R := by
    rw [LinearMap.range_eq_map, ← hw.submodule_iSup_eq_top, Submodule.map_iSup]
    apply iSup_le
    intro χ
    by_cases hbot : W χ = ⊥
    · rw [show weightSpace t χ = ⊥ from hbot, Submodule.map_bot]
      exact bot_le
    rintro _ ⟨v, hv, rfl⟩
    change A v ∈ _
    rw [ha χ v hv]
    by_cases hz : χ = 0
    · simp [hz, toralLinear]
    obtain ⟨i, rfl⟩ := he ▸ (show χ ∈ roots t from ⟨hz, hbot⟩)
    exact (iSup R).smul_mem _ ((le_iSup R i) hv)
  refine detModuloKernel_of_lines A R _ (hw.submodule_iSupIndep.comp hi) ?_ h hr
    (fun i => ha _)
  intro i
  have hm : r i ∈ roots t := he.symm ▸ Set.mem_range_self i
  obtain ⟨l⟩ := splitRootLieLine k G hG T hT t ht (r i) hm
  exact l.finrank_eq.symm.trans (Module.finrank_self k)

/-- Product restricted to a set of absolute roots, including both signs
when the set is closed under negation. -/
def ToralPoint.productOn {D : BasedDatum} {k : Type*} [Field k]
    (X : ToralPoint D k) (R : Set D.I) : k :=
  let := Fintype.ofFinite R
  ∏ i : R, X (D.datum.root i.val)

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
    {U : LocalLieFamily C e} {b : RegularParameter π ρ S}

local notation "K" => SeparableClosure F
local notation "b₀" => algebraBaseMap F K
local notation "BG" => GroupScheme.baseChange (b₀)
local notation "BC" => CommGroupScheme.baseChange (b₀)

attribute [local instance] affine_cell affine_cell_source finiteType_cell

attribute [local instance] affineExtension finiteExtension

namespace LocalLieFamily.OrdinaryChart

variable {Z : ToralPoint D (SeparableClosure F)}
    (A : U.OrdinaryChart b Z) (h : C.Integral) (ν : cocharacterLattice C.P.torus)
    (hs : S ⊆ (C.direction ν).zeros)
local notation "λ₀" => C.modelVector h ν
local notation "L₀" => C.B.cellLevi (λ₀)
local notation "j₀" => C.B.cellLeviHom (λ₀)

include A in
/-- The discriminant on every class in the face Levi is the product over
the roots vanishing on the cocharacter. -/
theorem face_discriminant (c : LeviClasses (U.y b)) :
    algebraMap F K (lieDiscriminant F (U.facePoint h ν hs b c)) =
      Z.productOn (C.direction ν).zeros := by
  classical
  let R := (C.direction ν).zeros
  let := Fintype.ofFinite R
  let m := C.P.inclusion ≫ C.faceMap h ν hs
  let t := (BG).map m
  let r := fun i : R => C.L.weight (D.datum.root i.val)
  have hj := (C.B.cellLeviHom_closed (λ₀)).baseChange (b₀)
  have ht : t ≫ (BG).map (j₀) = (BG).map (C.P.inclusion ≫ C.i) := by
    dsimp only [t, m]
    rw [← Functor.map_comp, Category.assoc, C.faceMap_comp]
  have hmax : IsMaximalTorus (T := (BC).obj C.P.torus) t :=
    IsMaximalTorus.of_comp hj (by rw [ht]; exact C.geometric_maximal)
  have hc := C.B.isRepresentedBy_cellLeviHom (λ₀)
  have hl := dynamicCentralizerReductive F C.G C.redG _ _ _ (C.B.cellLeviHom_closed (λ₀)) hc
  have hk := connectedReductiveFieldExtensionStatement F K (L₀) hl
  rw [C.generic_modelVector] at hc
  have hspl := hc.baseChange (b₀)
  rw [LocalLevi.torusMap, ← Dynamic.centralizer_baseChange, Dynamic.baseChangeCocharacter_comp,
    ← cocharacterLattice.groupHom_baseChange_dynamic] at hspl
  have he : roots (T := (BC).obj C.P.torus) t = Set.range r := by
    rw [dynamicCentralizerRoots K _ C.Q.isConnectedReductive _ C.P.isSplitTorus _
      C.geometric_maximal (cocharacterLattice.baseChange (b₀) C.P.torus ν)
      _ ((BG).map (j₀)) hj hspl hk t ht, C.ambient_roots]
    ext χ
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i.val, rfl⟩, i.property⟩
  obtain ⟨g, hg⟩ := conjugate_point K (C.faceMap h ν hs) (U.y b) (U.orbit b).A c 1 A.g
  rw [one_smul, A.hg, ← LinearMap.comp_apply, ← Lie.targetMapLinear_comp,
    ← Lie.kernelBaseChangeLinearEquiv_target F K K] at hg
  refine Eq.trans (discriminant_extend (L₀) K (U.facePoint h ν hs b c)).symm ?_
  refine Eq.trans (discriminant_adjoint (L₀) K g
    (extend K (L₀) (U.facePoint h ν hs b c)).val).symm ?_
  change adjoint (L₀) K g (extend K (L₀) (U.facePoint h ν hs b c)).val = _ at hg
  rw [hg]
  refine Eq.trans (LeviDiscriminant.lieDiscriminant_lieEquiv (Lie.kernelBaseChangeLieEquiv F K (L₀))
    (Lie.targetMapLinear t K (Additive.ofMul A.z.ξ))) ?_
  have hx : IsToralTangent A.z.ξ (C.L.coordinates Z) := A.hz ▸ A.z.tangent
  have hr (i : R) : C.L.coordinates Z (toralLinear K (r i)) ≠ 0 := by
    dsimp only [r]
    rw [C.L.coordinates_apply]
    exact toralRegular_of_toralOrbit b A.hx i.val
  refine Eq.trans (discriminant_of_root_range hk C.P.isSplitTorus t hmax r
    (C.L.weight.injective.comp (D.datum.root.injective.comp Subtype.val_injective)) he hx hr) ?_
  change _ = ∏ i : R, Z (D.datum.root i.val)
  exact Finset.prod_congr rfl fun i _ => C.L.coordinates_apply Z (D.datum.root i.val)

end LocalLieFamily.OrdinaryChart
end Langlands.Endoscopy.Weighted
