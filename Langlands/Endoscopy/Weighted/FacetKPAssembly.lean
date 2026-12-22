import Langlands.Endoscopy.Weighted.FacetKP
import Langlands.Endoscopy.Weighted.FacetFixerTopologyProof

/-! # Assembling the one-field comparison -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Geometry.Building
open Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData
open scoped CategoryTheory.MonObj RationalLie ValuativeRel

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

section General

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem genericAdjoint_inv_apply {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] (g : rationalPoints G) (X : GenericLie 𝒪[F] G) :
    GenericLie.adjoint 𝒪[F] g⁻¹ (GenericLie.adjoint 𝒪[F] g X) = X := by
  rw [← GenericLie.adjoint_mul, inv_mul_cancel, GenericLie.adjoint_one]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem genericAdjoint_apply_inv {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] (g : rationalPoints G) (X : GenericLie 𝒪[F] G) :
    GenericLie.adjoint 𝒪[F] g (GenericLie.adjoint 𝒪[F] g⁻¹ X) = X := by
  rw [← GenericLie.adjoint_mul, mul_inv_cancel, GenericLie.adjoint_one]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Membership in `Ad(g) M` is membership of the `Ad(g⁻¹)`-translate in `M`. -/
theorem mem_map_genericAdjoint {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] (g : rationalPoints G) (M : Submodule 𝒪[F] (GenericLie 𝒪[F] G))
    (X : GenericLie 𝒪[F] G) :
    X ∈ M.map (GenericLie.adjoint 𝒪[F] g) ↔ GenericLie.adjoint 𝒪[F] g⁻¹ X ∈ M := by
  constructor
  · rintro ⟨Y, hY, rfl⟩
    rw [genericAdjoint_inv_apply]
    exact hY
  · intro hX
    exact ⟨_, hX, genericAdjoint_apply_inv g X⟩

end General

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

/-- The rational adjoint action is the generic adjoint action. -/
theorem genericEquiv_symm_smul (C : Chart R P) (h : rationalPoints C.G)
    (X : RationalLie.Space C.G) :
    (GenericLie.equiv 𝒪[F] C.G).symm (h • X) =
      GenericLie.adjoint 𝒪[F] h ((GenericLie.equiv 𝒪[F] C.G).symm X) :=
  rfl

/-- The main statement from its four inputs. -/
theorem facetKPPoint_of_pieces (hA : FacetKPLatticeStatement.{i,x,y,r,u})
    (hB1 : KPAdjointCompatibleStatement.{u}) (hB2 : KPLatticePointStatement.{u})
    (hC : FixesRationalStatement.{i,x,y,r,u}) : FacetKPPointStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N 𝔅 hV hUR hN hrank hw ht hv hP
  obtain ⟨x, g, hlat⟩ := hA 𝔅 hV hUR hN hrank hw ht hv hP
  refine ⟨⟨x, g, hlat, fun h => ?_⟩⟩
  have hL := hB1 𝔅 hV hUR F C.G C.redG hP
  have key : ∀ (d : ℚ) (X : RationalLie.Space C.G),
      C.splitBound v d (GeometricLie.extend (SeparableClosure F) C.G X).val ↔
        (GenericLie.equiv 𝒪[F] C.G).symm X ∈
          (kpLieFiltration (𝔅.datum F C.G C.redG) hP).lieFiltrationOnBuilding hL
            (g • (𝔅.datum F C.G C.redG).base.apartmentMap x) d := by
    intro d X
    rw [hlat d X, lieFiltrationOnBuilding_smul_apartmentMap, mem_map_genericAdjoint]
  rw [hC hN hrank hw ht hv h, ValuationBuildingData.mem_compactStabilizer,
    ← FixerTopology.valuationHeight_eq_zero_iff]
  refine and_congr Iff.rfl ⟨fun H => ?_, fun H => ?_⟩
  · apply hB2 𝔅 hV hUR F C.G C.redG hP hL
    intro d
    rw [← map_adjoint_lieFiltrationOnBuilding]
    ext Y
    rw [mem_map_genericAdjoint]
    have hY := H d (GenericLie.equiv 𝒪[F] C.G (GenericLie.adjoint 𝒪[F] h⁻¹ Y))
    rw [key, key, genericEquiv_symm_smul, LinearEquiv.symm_apply_apply,
      genericAdjoint_apply_inv] at hY
    exact hY.symm
  · intro d X
    rw [key, key, genericEquiv_symm_smul]
    have hΛ := map_adjoint_lieFiltrationOnBuilding hL h
      (g • (𝔅.datum F C.G C.redG).base.apartmentMap x) d
    rw [H] at hΛ
    constructor
    · intro hm
      rw [← hΛ, mem_map_genericAdjoint, genericAdjoint_inv_apply] at hm
      exact hm
    · intro hm
      rw [← hΛ]
      exact Submodule.mem_map_of_mem hm

end Langlands.Endoscopy.Weighted.Facet
