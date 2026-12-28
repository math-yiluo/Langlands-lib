import Langlands.Endoscopy.Weighted.CommonLeviNormalization
import Langlands.Endoscopy.Weighted.ExponentialCoverCorrection

/-! # Unramified source values at the shifted initial pair -/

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

open CoveringLevi SimultaneousTransfer

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

/-- An integral coordinate of the chosen torsion point relative to the
    hyperspecial origin of the twisted Levi. -/
def torsionCoordinate (i : D₀.Twists) :
    {u : rationalPoints D.G // u ∈ D.M.integralPoints ∧
      P.L.P.left (B₀.levi.equiv u) M.origin = (D₀.torsionPoint i).val} := by
  apply Classical.indefiniteDescription
  obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := D₀.integral.unit i
  refine ⟨u, hu, P.L.injective ?_⟩
  have h₀ : Q.point.twist.origin ∈ twistedCoset B (twistRationalMap F D.G).range
      Q.point.twist.origin := ⟨1, Subgroup.one_mem _, B.one_left _⟩
  have hb : B.left (twistRationalMap F D.G u) Q.point.twist.origin =
      B.conj (D₀.integral.y i)⁻¹ Q.point.twist.base := he
  rw [(D₀.torsionPoint i).property, C.coordinates.incl, M.ambient, ← hb,
    B₀.levi.left _ _ h₀, B₀.levi.origin, B₀.levi.equiv_val]

variable {D₀} {i : D₀.Twists} {J : D₀.Refined}
  {P₀ : J.toShift.shifted.TorusPlacement (J.schemeInclusion i)}
  (hb : WaldspurgerGroupBound F D.G)
  (level : ∀ a ∈ D.M.integralPoints, B₀.levi.equiv a ∈ P.L.U.source.K)

namespace Refined.SourceParameter
variable (D₁ : J.SourceParameter i P₀)

include D₁ in
/-- Apply the given parameter on the original Levi to rational points of its
    own derived cover. -/
theorem trivial_cover (v : rationalPoints D₁.cover) :
    P.L.U.source.char (B₀.levi.equiv (rationalPoints.map (D₁.q ≫ D₁.δ) v)) = 1 := by
  apply (ambient Ω (P₀.choice D₁.sc)).trivial_on_sc D₁.parameter (IsLocallyConstant.const 1)
    (a := rationalPoints.map (D₁.q ≫ D₁.δ) v) (h := pointExtend F Ω D₁.cover v)
  · exact fun σ => conjugate_pointExtend D₁.cover σ v
  · exact pointExtend_map (D₁.q ≫ D₁.δ) v

include D₁ hb level in
theorem exponential {X₁ : Space D.G} {u : rationalPoints D.G}
    (hn : IsTopNilpotent D.G X₁) (he : IsLieExponential D.G X₁ u) :
    P.L.U.source.char (B₀.levi.equiv u) = 1 := by
  have := D₁.sc.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
  exact CoverDifferential.character_exponential D₁.sc D.M D.redM hb hn he
    (P.L.U.source.char.comp B₀.levi.equiv.toMonoidHom)
    (fun a ha => P.L.U.source.trivial _ (level a ha)) D₁.trivial_cover

include D₁ hb level in
theorem initial_trivial : P.L.U.source.char (B₀.levi.equiv (J.initialPoint i).val) = 1 := by
  have := D.redG.smooth
  have : IsAffine D.G.X.left := isAffine_of_isAffineHom D.G.X.hom
  obtain ⟨hn, he⟩ := ((diagramGeometricExp D.G inferInstance).2.2 D.redG hb).1
    (Lie.targetMapLinear (J.schemeInclusion i) F J.toShift.shifted.basePoint)
    (J.initialPoint i).val |>.mp ((B₀.parameter.E.graph _ _).mpr
      ⟨J.initial_domain i, (J.initialPoint i).property.symm⟩)
  exact D₁.exponential hb level hn he

include D₁ hb level in
/-- The two factors in the source argument contribute the value at the
    hyperspecial origin, even if the initial exponential is nonintegral. -/
theorem initial_lift :
    P.L.U.source.lift (P.L.P.left (B₀.levi.equiv (J.initialPoint i).val) (D₀.torsionPoint i).val) =
      P.L.U.source.lift M.origin := by
  let t := D₀.torsionCoordinate i
  rw [P.L.U.source.left, D₁.initial_trivial hb level, one_mul, ← t.property.2,
    P.L.U.source.left, P.L.U.source.trivial _ (level _ t.property.1), one_mul]

end Refined.SourceParameter

namespace Refined.LeviData
variable {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  {C₁ : J.toShift.shifted.PinnedChart T₀} {r₀ : C₁.RootConditions} (D₁ : J.LeviData C₁ r₀ i)

include hb level in
/-- The remaining extension comparison is independent of the twist. -/
theorem one_iff_origin (hr : (D₁.V.pinning r₀).relative = 1) :
    D₁.κ = 1 ↔ P.L.U.target.lift (P.L.q j.val) = P.L.U.source.lift M.origin := by
  rw [D₁.one_iff hr, EqualLifts, D₁.source.initial_lift hb level]

include hb level in
theorem one_of_conjugate (hr : (D₁.V.pinning r₀).relative = 1)
    (hbase : P.L.U.source.lift M.origin = 1)
    (g : P.L.M') (hg : P.L.U.target.char (P.L.Q.ad D₁.o' g) = P.L.U.target.char g)
    (hmem : P.L.Q.conj g (P.L.q j.val) ∈ (P.L.U.target.extension D₁.o').coset) :
    D₁.κ = 1 := by
  rw [D₁.one_iff_origin hb level hr, hbase, P.L.U.target.lift_eq D₁.ho']
  have he := (P.L.U.target.extension D₁.o').value_conj g (P.L.q j.val) D₁.o'
  rw [ExtensionData.value_of_mem _ hmem] at he
  simpa only [UnramifiedLift.extension, hg, inv_mul_cancel, one_mul] using he.symm

end Refined.LeviData
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
