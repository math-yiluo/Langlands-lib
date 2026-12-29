import Langlands.Endoscopy.Weighted.DiagramFrameDirection

/-! # The divided-norm logarithm in the smaller Levi -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme CharZeroLocalField TwistedConjugacy RationalLie
open Langlands.Endoscopy.Weighted.Unramified

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

namespace DiagramFrame.Logarithm.Parameter.TorusAt
attribute [local instance] diagramTopology affineG affineW affineS affineU
universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {P : DiagramFrame D} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {δ : X} {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {I : DiagramJordan D gamma} {L : P.Logarithm I} {A : L.Parameter O δ}
  {V : A.Family} {i : V.Y} {R : A.residual.twist.Rebase (V.t i)}
  {x : A.orbitAt R} (U : A.TorusAt R x)
open DiagramIsogenyExp DiagramGeometricClassProof DescentLeviTransportProof
open scoped GeometricLie
local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F Ω
local notation "D₁" => R.twist.D

/-- The rational embedding of the frame torus takes the divided-norm
logarithm to the chosen member of the stable class. -/
theorem parameter_eq : letI := R.red.isAffineHom
    Lie.targetMapLinear U.j F (L.norm.j L.Y) = x.val := by
  have := R.red.isAffineHom
  have : Smooth D.G.X.hom := D.redG.smooth
  have : Smooth P.W.toGrp.X.hom := P.torus.smooth
  have : Mono R.twist.i.hom.hom := R.closed.mono_overHom
  have : IsAlgClosed Ω := IsSepClosed.isAlgClosed_of_perfectField Ω
  have hc : GeometricLie.ConjugatesTori Ω (P.w ≫ P.s) (U.j ≫ R.twist.i) U.v
      (Iso.refl ((CommGroupScheme.baseChange (algebraBaseMap F Ω)).obj P.W)) := by
    apply DiagramExistence.conjugatesTori_of_points
    intro u
    change affinePointsTarget P.W.toGrp (U.j ≫ R.twist.i) 𝔸
      (diagramExtensionPoints (G := P.W.toGrp) (H := P.W.toGrp) (𝟙 _) u) = _
    rw [diagramExtensionPoints_id]
    exact U.torus u
  let z := (GeometricLie.extend Ω P.W.toGrp (L.norm.j L.Y)).val
  have ht := hc.tangent ((Lie.kernelBaseChangeEquiv F Ω P.W.toGrp Ω).symm z.toMul)
  change adjoint D.G Ω U.v (Additive.ofMul (Lie.targetMap _ Ω
    (Lie.kernelBaseChangeEquiv F Ω P.W.toGrp Ω _))) = Additive.ofMul (Lie.targetMap _ Ω
    (Lie.kernelBaseChangeEquiv F Ω P.W.toGrp Ω (Lie.targetMap (𝟙 _) Ω _))) at ht
  rw [DiagramUnramifiedSplittingProof.targetMap_id, MulEquiv.apply_symm_apply] at ht
  apply Lie.targetMapLinear_injective R.twist.i F
  apply Lie.lieKernelMapLinear_base_injective F Ω D.G
  change leviLieTransport Ω R.twist.i (Lie.targetMapLinear U.j F (L.norm.j L.Y)) =
    leviLieTransport Ω R.twist.i x.val
  rw [U.image]
  change (GeometricLie.extend Ω D.G (Lie.targetMapLinear R.twist.i F
      (Lie.targetMapLinear U.j F (L.norm.j L.Y)))).val = U.v •
    (GeometricLie.extend Ω D.G (Lie.targetMapLinear (P.w ≫ P.s) F (L.norm.j L.Y))).val
  rw [← targetMapLinear_comp_apply, extend_targetMapLinear, extend_targetMapLinear]
  exact ht.symm

namespace Placement
variable {U} {T : CommGroupScheme (Spec (CommRingCat.of F))} {a : T.toGrp ⟶ P.W.toGrp}
  (M : Placement (V := V) (i := i) U a)
local notation "H₁" => M.lower.H

theorem contains : SubgroupFunctor.range U.j ≤ torusCentralizer M.lower.a := by
  rw [M.identifies]
  exact range_le_torusCentralizer_of_factor _ U.j a rfl

/-- The frame torus in the smaller Levi. -/
def torus : P.W.toGrp ⟶ H₁ := M.lower.centralizer.factorHom U.j M.contains

theorem square : M.torus ≫ M.lower.f = U.j := M.lower.centralizer.factorHom_comp _ _

theorem closed : IsClosedSubgroup M.lower.f := by
  have := R.red.isAffineHom
  have := R.red.smooth
  exact M.lower.split.1.isClosedSubgroup_torusCentralizer _ M.lower.centralizer

theorem maximal : IsMaximalTorus M.torus :=
  IsMaximalTorus.of_comp M.closed (by rw [M.square]; exact U.maximal)

theorem parameter_eq : Lie.targetMapLinear M.torus F (L.norm.j L.Y) = M.lower.x := by
  have := R.red.isAffineHom
  have : Mono M.lower.f.hom.hom := M.lower.centralizer.1
  apply Lie.targetMapLinear_injective M.lower.f F
  rw [← targetMapLinear_comp_apply, M.square, U.parameter_eq, M.image]

/-- The smaller representative has the same torus as its full Lie centralizer. -/
theorem full : (Lie.elementCentralizer (H₁) M.lower.x.toMul).IsRepresentedBy M.torus := by
  have := R.red.isAffineHom
  have : IsAlgClosed Ω := IsSepClosed.isAlgClosed_of_perfectField Ω
  obtain ⟨C, c, hc, hcl⟩ := Lie.elementCentralizer_isClosedRepresentable (H₁) M.lower.x.toMul
  have : Smooth C.X.hom := affineCartierSmooth F C hcl.isAffineHom hcl.locallyOfFiniteType
  refine ⟨M.maximal.2.1.mono_overHom, le_antisymm ?_ ?_⟩
  · rw [← M.parameter_eq]
    exact Lie.range_le_elementCentralizer_target M.torus (L.norm.j L.Y).toMul
  rw [← hc.2]
  apply DiagramExistence.range_le_of_points (K := Ω) c M.torus M.maximal.2.1
  intro g
  let h := C.affinePointsTarget c 𝔸 g
  have hfix : h • lieKernelMapLinear (H₁) (Algebra.ofId F Ω) M.lower.x =
      lieKernelMapLinear (H₁) (Algebra.ofId F Ω) M.lower.x := by
    have hm : h ∈ (SubgroupFunctor.range c).carrier ((algSpec (CommRingCat.of F)).obj
        (Opposite.op (CommAlgCat.of F Ω))) := SubgroupFunctor.mem_range.mpr ⟨g, rfl⟩
    rw [hc.2, Lie.mem_elementCentralizer_adjoint_iff] at hm
    exact hm
  have hd : (H₁).affinePointsTarget M.lower.f 𝔸 h ∈ (affinePointsTarget P.W.toGrp U.j 𝔸).range := by
    change _ ∈ (SubgroupFunctor.range U.j).carrier ((algSpec (CommRingCat.of F)).obj
      (Opposite.op (CommAlgCat.of F Ω)))
    rw [U.full.2, Lie.mem_elementCentralizer_adjoint_iff]
    change (H₁).affinePointsTarget M.lower.f 𝔸 h • lieKernelMapLinear (D₁) (Algebra.ofId F Ω) x.val =
      lieKernelMapLinear (D₁) (Algebra.ofId F Ω) x.val
    rw [← M.image]
    change (H₁).affinePointsTarget M.lower.f 𝔸 h • leviLieTransport Ω M.lower.f M.lower.x =
      leviLieTransport Ω M.lower.f M.lower.x
    rw [transport_eq, ← target_adjoint, hfix]
  obtain ⟨u, hu⟩ := hd
  refine ⟨u, affinePointsTarget_injective M.lower.f M.closed ?_⟩
  rw [← affinePointsTarget_comp, M.square]
  exact hu

end Placement
end DiagramFrame.Logarithm.Parameter.TorusAt
end Langlands.Endoscopy.Weighted
