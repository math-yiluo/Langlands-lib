import Langlands.Endoscopy.Weighted.CommonShiftedExpansion
import Langlands.Endoscopy.Weighted.GeometricExponentialSum

/-! # Splitting the initial point by the covering exponential -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ShiftedClass
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Nonstandard CentralProjection GeometricLie RationalLie StableOrbit GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

variable {F K : Type} [Field F] [Field K] [Algebra F K] [CharZero F] [IsAlgClosure F K]
  {p : DiagramPinned F K} {X : p.lie} {B : ShiftedClass p X}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (i : B.n.group ⟶ G) (A : B.Projection)


omit [CharZero F] [IsAlgClosure F K] in
/-- Subtracting the transported covering vector leaves a central direction. -/
theorem shift_sub_fixed (g : Points K p.group) :
    (g ≫ (B.D.f ≫ i).hom.hom) • (leviLieTransport K i B.basePoint -
      Lie.targetMapLinear (B.D.f ≫ i) K (extend K p.group X).val) =
    leviLieTransport K i B.basePoint -
      Lie.targetMapLinear (B.D.f ≫ i) K (extend K p.group X).val := by
  obtain ⟨_, _, hz⟩ := B.transports
  have hd : leviLieTransport K i B.basePoint -
      Lie.targetMapLinear (B.D.f ≫ i) K (extend K p.group X).val =
      Lie.targetMapLinear i K (lieKernelMapLinear B.n.group (Algebra.ofId F K) B.Z) := by
    change lieKernelMapLinear G (Algebra.ofId F K) (Lie.targetMapLinear i F
      (Lie.targetMapLinear B.D.f F X + B.Z)) -
      Lie.targetMapLinear (B.D.f ≫ i) K (lieKernelMapLinear p.group (Algebra.ofId F K) X) = _
    rw [DiagramLeviCoverProof.targetMapLinear_comp, lieKernelMapLinear_targetMapLinear,
      map_add, lieKernelMapLinear_targetMapLinear, map_add, add_sub_cancel_left]
  rw [hd, Grp.comp_hom_hom, ← Category.assoc]
  change adjoint G K _ _ = _
  rw [DiagramLieCoverClass.adjoint_target, hz.2]

end Langlands.Endoscopy.Weighted.ShiftedClass

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular}  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s c h b₀ g p n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {A : DiagramUnramifiedAlignment Y S} {r : Differential W}
  {gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
set_option maxHeartbeats 2200000

namespace CommonTwists
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)

open Principal TorusAbelianization LocalDuality GeometricIntegralForms LatticeExponential
open scoped GroupScheme.Lie.FieldLie
set_option maxRecDepth 4096
open GeometricLie StableOrbit LeviCoverIndexProof

namespace Refined
variable {D₀} (J : D₀.Refined) (i : D₀.Twists)


/-- The covering exponential produces the stabilizer element. Its inverse
    removes the covering component from the initial exponential. -/
def initialSplit (E₀ : DiagramExponential D₀.upper.group)
    (hk : -(extend (SeparableClosure F) D₀.upper.group J.X₀).val ∈ E₀.domain) :
    J.InitialSplit i := by
  let x := (extend Ω D₀.upper.group J.X₀).val
  let v := E₀.exp (-x)
  let f := J.toShift.shifted.D.f ≫ J.schemeInclusion i
  let V := Lie.targetMapLinear f Ω x
  let E := B₀.parameter.E
  haveI := D.redG.smooth
  have hk' : -V ∈ E.domain ∧ E.exp (-V) = J.fromCover i v := by
    have h := (diagramGeometricExp D.G inferInstance).2.1 _ f _ _
      ((E₀.graph _ _).mpr ⟨hk, rfl⟩)
    rw [map_neg] at h
    exact (E.graph _ _).mp h
  have hc : ∀ g, J.fromCover i g • (J.initial i - V) = J.initial i - V :=
    fun g => ShiftedClass.shift_sub_fixed (B := J.toShift.shifted) (J.schemeInclusion i) g
  have hv : E.exp (-V) • (J.initial i - V) = J.initial i - V := by
    rw [hk'.2, hc]
  have h := J.initial_domain i
  refine ⟨⟨v⁻¹, ?_⟩, ?_, DiagramExp.residual E (J.initial i) V,
    fun g => DiagramExp.residual_commutes E _ _ h hk'.1 hv _ (hc g), ?_⟩
  · change v⁻¹ • x = x
    have he : v • x = x := DiagramExp.stabilizes_neg E₀ x hk
    exact (congrArg (fun y => v⁻¹ • y) he.symm).trans (inv_smul_smul v x)
  · intro σ
    change σ • (E₀.exp (-x))⁻¹ = (E₀.exp (-x))⁻¹
    rw [smul_inv', E₀.galois σ _ hk]
    have hx : lieKernelMapLinear D₀.upper.group σ.toAlgHom x = x :=
      (extend Ω D₀.upper.group J.X₀).property σ
    change (E₀.exp (lieKernelMapLinear D₀.upper.group σ.toAlgHom (-x)))⁻¹ = _
    rw [map_neg, hx]
  · change E.exp (J.initial i) = J.fromCover i v⁻¹ * _
    rw [map_inv, ← hk'.2]
    exact DiagramExp.factorization E _ _ h hk'.1 hv

end Refined
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
