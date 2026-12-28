import Langlands.Endoscopy.Weighted.DiagramFrameComponents
import Langlands.Endoscopy.Weighted.DiagramMatchingParameterProof
import Langlands.Endoscopy.Weighted.DiagramPinnedDirection
import Langlands.Endoscopy.Weighted.RegularDiagramFibre

/-! # The geometric Lie vector and matching class in an arbitrary compact frame -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.DiagramFrame
open GroupScheme CharZeroLocalField GaloisPointComparison DiagramMatchingParameterProof
open Langlands.Endoscopy.Weighted.Unramified
open scoped GeometricLie

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
attribute [local instance] diagramTopology affineS affineW Logarithm.affineG

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {P : DiagramFrame D}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {δ : X}
  {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {I : DiagramJordan D gamma}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F Ω
local notation "Γ" => Ω ≃ₐ[F] Ω
local notation "ι₀" => twistRationalMap F D.G
local notation "w₁" => affinePointsTarget P.W.toGrp (P.w ≫ P.s) 𝔸

/-- A single rational match identifies the whole diagram locus. -/
theorem Joins.locus (h : P.Joins O gamma δ) (hp : D.HasPinning) (T : RegularDiagramFibre O gamma) :
    letI := O.galois
    O.diagramLocus gamma = rationalGeometricClass B Γ ⊤ δ := by
  let _ := O.galois
  have hg := (diagramGeometricClass O gamma T.endoscopic).1 δ ((diagramRemoval O _).1 _ _ h)
  ext x
  constructor
  · rintro ⟨Q, hQ⟩
    exact ⟨(fixed_iff_rational O _).mpr hQ.2.1, (hg x).mp ((diagramRemoval O _).1 Q x hQ)⟩
  · rintro ⟨hx, hcx⟩
    exact T.joins diagramExistence diagramGeometricClass hp hp.fixedRegularDirection h.1
      ((fixed_iff_rational O x).mp hx) ((hg x).mpr hcx)

namespace Logarithm
variable (L : P.Logarithm I)

/-- The geometric scalar extension of the rational divided-norm logarithm. -/
def Z₀ := (GeometricLie.extend Ω D.G L.vector).val

/-- The parameter used to enumerate rational classes before any integral
position is imposed. The vector is fixed by the full Galois group. -/
structure Parameter (O : DiagramOrigin Z B) (δ : X) where
  residual : P.ResidualTwist O (L.residual B δ)
  torsion : DiagramTorsion (residueChar F) (diagramTwistedCoordinate B O.δ residual.twist.base)
  E : DiagramExponential D.G
  domain : L.Z₀ ∈ E.domain
  value : E.exp L.Z₀ = (ι₀) L.factor
  product : B.left (E.exp L.Z₀) residual.twist.base = δ
  neutral : E.exp L.Z₀ ∈ residual.twist.N
  fixed : ∀ σ : Γ, σ • L.Z₀ = L.Z₀
  centralizer : B.centralizer δ ≤ residual.twist.I
  stabilizer : MulAction.stabilizer (D.G.affinePoints 𝔸) L.Z₀ ⊓ residual.twist.N = (w₁).range
  torus : IsGeometricTorusPart B δ (w₁).range
  locus : letI := O.galois
          O.diagramLocus gamma = rationalGeometricClass B Γ ⊤ δ

/-- Construct the matching parameter in the chosen rational frame. -/
theorem exists_parameter (hb : WaldspurgerGroupBound F D.G) (hp : D.HasPinning)
    (T : RegularDiagramFibre O gamma) (h : P.Joins O gamma δ) : Nonempty (L.Parameter O δ) := by
  obtain ⟨R⟩ := L.exists_twist hb h
  have : Smooth D.G.X.hom := D.redG.smooth
  obtain ⟨⟨E⟩, -, hg⟩ := diagramGeometricExp D.G inferInstance
  have hv : L.Z₀ ∈ E.domain ∧ E.exp L.Z₀ = (ι₀) L.factor :=
    (E.graph _ _).mp (((hg D.redG hb).1 _ _).mpr L.exponential_factor)
  have hprod : B.left (E.exp L.Z₀) R.twist.base = δ := by
    rw [hv.2, R.base, L.product]
  have hw : E.exp L.Z₀ ∈ (w₁).range := by
    rw [hv.2, factor, DiagramIsogenyExp.twistRationalMap_map]
    exact ⟨_, rfl⟩
  have hs : E.exp L.Z₀ ∈ (affinePointsTarget P.S.toGrp P.s 𝔸).range := by
    obtain ⟨u, hu⟩ := hw
    rw [DiagramGeometricClassProof.affinePointsTarget_comp] at hu
    exact ⟨_, hu⟩
  have hc : IsMulCommutative (B.centralizer (B.left (E.exp L.Z₀) R.twist.base)) := by
    rw [hprod]
    exact T.twisted diagramGeometricClass ((diagramRemoval O _).1 _ _ h)
  obtain ⟨-, hI, -, ht, hstab⟩ := R.components.{v,0} hp _ hs hc
  have hst := (hstab E.exp E.domain L.Z₀ hv.1 rfl E.injective
    (fun a => E.stable a _ hv.1) (fun a => E.conjugate a _ hv.1)).1
  rw [hprod] at hI ht
  refine ⟨⟨R, by rw [R.base]; exact L.torsion h, E, hv.1, hv.2, hprod, R.fixed_le hw,
    ?_, hI, hst, ht, h.locus hp T⟩⟩
  intro σ
  apply E.injective (E.invariant σ _ hv.1) hv.1
  rw [← E.galois σ _ hv.1, hv.2]
  exact (mem_range_twistRationalMap (D := D) _).mp ⟨L.factor, rfl⟩ σ

end Logarithm
end Langlands.Endoscopy.Weighted.DiagramFrame
