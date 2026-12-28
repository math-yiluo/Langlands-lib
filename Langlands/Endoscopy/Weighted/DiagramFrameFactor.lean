import Langlands.Endoscopy.Weighted.DiagramFrameLogarithm
import Langlands.Endoscopy.Weighted.DiagramLeviRealizationProof
import Langlands.Endoscopy.Weighted.DiagramRegularWeylProof

/-! # Factoring a compact match in its own torus frame -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.DiagramFrame
open GroupScheme CharZeroLocalField GaloisPointComparison
open Langlands.Endoscopy.Weighted.Unramified
open DiagramGeometricClassProof DiagramRemovalProof
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
attribute [local instance] diagramTopology affineS affineU affineW affineH

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {P : DiagramFrame D}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {δ : X}
  {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {I : DiagramJordan D gamma}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "Γ" => SeparableClosure F ≃ₐ[F] SeparableClosure F
local notation "ι₀" => twistRationalMap F D.G
local notation "ι₁" => twistRationalMap F D.H
local notation "i₀" => affinePointsTarget P.W.toGrp (P.w ≫ P.s) 𝔸
local notation "k₀" => affinePointsTarget P.S.toGrp (CommGroupScheme.groupHom P.f.hom ≫ P.s₀) 𝔸

/-- The connected fixed torus in the frame centralizes the match. -/
theorem Joins.centralizes (h : P.Joins O gamma δ) (x : affinePoints P.W.toGrp 𝔸) :
    (i₀) x ∈ B.centralizer δ := by
  obtain ⟨-, -, a, rfl, -⟩ := h
  let b := affinePointsTarget P.W.toGrp P.w 𝔸 x
  let β := affinePointsTarget P.S.toGrp P.β.asIso.hom 𝔸
  have hb : β b = b := by
    unfold β b
    rw [← affinePointsTarget_comp, P.fixed.comp_eq]
  have hβ (t : affinePoints P.S.toGrp 𝔸) : (k₀) (β t) = B.ad O.δ ((k₀) t) := by
    rw [show B.ad O.δ ((k₀) t) = _ from DFunLike.congr_fun O.action ((k₀) t)]
    unfold β
    rw [← affinePointsTarget_comp, ← affinePointsTarget_comp, P.restrict]
  have hc := DiagramRegularWeylProof.i_mem_centralizer B O.δ (points_mul_comm P.S) hβ hb a
  let g := P.Gsc.affinePointsTarget (P.l ≫ P.j) 𝔸 P.g₁
  have ht := DiagramRegularWeylProof.conj_mem_centralizer_conj B g hc
  have hf := DiagramTorsionCoordinate.conjugatesTori_apply P.first b
  rw [first_points] at hf
  have hh : (k₀) b = g * (i₀) x * g⁻¹ := by
    rw [affinePointsTarget_comp, affinePointsTarget_comp P.w P.s, hf]
  rw [hh, mul_assoc g, inv_mul_cancel_left, inv_mul_cancel_right] at ht
  exact ht

namespace Logarithm
variable (L : P.Logarithm I)
local instance affineG : IsAffineHom D.G.X.hom := D.redG.isAffineHom

def vector := Lie.targetMapLinear (P.w ≫ P.s) F (L.norm.j L.Y)

def factor := rationalPoints.map (P.w ≫ P.s) L.a

def residual (B : TwistedSpace (D.G.affinePoints 𝔸) X) (δ : X) : X :=
  B.left ((ι₀) L.factor)⁻¹ δ

theorem exponential_factor :
    IsTopNilpotent D.G L.vector ∧ IsLieExponential D.G L.vector L.factor := by
  have h := (exponentialNaturality F D.G).1 P.W.toGrp (P.w ≫ P.s)
  exact ⟨h.1 _ L.lift_nilpotent, h.2.1 _ _ L.lift_exp⟩

theorem product (B : TwistedSpace (D.G.affinePoints 𝔸) X) (δ : X) :
    B.left ((ι₀) L.factor) (L.residual B δ) = δ := by
  rw [residual, ← B.mul_left, mul_inv_cancel, B.one_left]

/-- Removing the exponential of the actual inverse differential stays
in the same rational diagram, with the prime-to-`p` target. -/
theorem joins (h : P.Joins O gamma δ) : P.Joins O I.ε (L.residual B δ) := by
  obtain ⟨hγ, hδ, a, ha, he⟩ := h
  let x := twistRationalMap F P.W.toGrp L.a
  let b := affinePointsTarget P.W.toGrp P.w 𝔸 x
  have hε : I.ε = I.unipotent⁻¹ * gamma := eq_inv_mul_iff_mul_eq.mpr I.product.symm
  have hv : (ι₀) L.factor = (i₀) x := DiagramIsogenyExp.twistRationalMap_map _ _
  have hu : affinePointsTarget P.S.toGrp (P.π ≫ P.b) 𝔸 b = I.unipotent := by
    unfold b x
    rw [← affinePointsTarget_comp, ← Category.assoc, ← DiagramIsogenyExp.twistRationalMap_map,
      rationalPoints.map_comp_apply, L.projects, L.image]
  refine ⟨?_, ?_, b⁻¹ * a, ?_, ?_⟩
  · intro σ
    have hc := Subgroup.mem_center_iff.mp (Z.centerH σ) I.unipotent⁻¹
    rw [hε, smul_mul', smul_inv', I.rational σ, hγ σ, ← mul_assoc, ← mul_assoc, hc]
  · have hc : (B.chart O.δ).symm (L.residual B δ) =
        ((ι₀) L.factor)⁻¹ * (B.chart O.δ).symm δ := by
      rw [Equiv.symm_apply_eq]
      change B.left _ δ = B.left _ O.δ
      rw [B.mul_left]
      exact congrArg (B.left _) ((B.chart O.δ).apply_symm_apply δ).symm
    intro σ
    have hz := Subgroup.mem_center_iff.mp (Z.center σ) ((ι₀) L.factor)⁻¹
    rw [hc, smul_mul', smul_inv', LeviRealization.smul_twistRationalMap, hδ σ,
      ← mul_assoc, ← mul_assoc, hz]
  · have hf := DiagramTorsionCoordinate.conjugatesTori_apply P.first b
    rw [first_points] at hf
    rw [residual, hv, ha, left_conj, ← B.mul_left]
    congr 2
    rw [map_mul, map_inv, affinePointsTarget_comp (CommGroupScheme.groupHom P.f.hom) P.s₀,
      affinePointsTarget_comp (CommGroupScheme.groupHom P.f.hom) P.s₀, hf,
      affinePointsTarget_comp P.w P.s]
    unfold b
    group
  · rw [map_mul, map_inv, hu, ← he, hε]

theorem torsion (h : P.Joins O gamma δ) :
    DiagramTorsion (residueChar F) (diagramTwistedCoordinate B O.δ (L.residual B δ)) :=
  (diagramCompactness.{0,v,0,0} O _ _
    (geometricPair_of_joins P O _ _ (L.joins h))).2.1.mpr I.torsion

theorem commute (h : P.Joins O gamma δ) :
    (ι₀) L.factor ∈ B.centralizer (L.residual B δ) := by
  rw [factor, DiagramIsogenyExp.twistRationalMap_map]
  exact (L.joins h).centralizes _

end Logarithm
end Langlands.Endoscopy.Weighted.DiagramFrame
