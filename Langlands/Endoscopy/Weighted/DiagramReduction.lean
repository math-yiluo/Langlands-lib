import Langlands.Endoscopy.Weighted.DiagramDualCoordinates
import Langlands.Endoscopy.Weighted.DiagramRelative

/-! # Reduction of the relative constant to a single pairing -/
noncomputable section
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical ValuativeRel Topology
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}
open TwistedConjugacy LocalDuality StableOrbit

namespace DiagramTransferRoots

variable (q : DiagramTransferRoots R)
  {Ω : Type} [Field Ω] [Algebra F Ω] {U V : Type*} [CommGroup U] [CommGroup V]
  {W : Type*} [Group W] (p : W →* Gal(Ω/F))
  {U' V' : Type*} [CommGroup U'] [CommGroup V'] [TopologicalSpace U']
  (Y : TorusComplex W U' V')

variable {p Y} {X : TorusComplex Gal(Ω/F) U V}
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  [TopologicalSpace W]
  {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  (b : R.CorootSystem hp reg Q q.s z) (n : R.Index → ℤ)
  (r : q.RootMap X) (u : q.DualRoots p Y)
  [IsTopologicalGroup W] [IsTopologicalGroup U'] (hY : ∀ f, Y.regular f ↔ Continuous f)
  (d : q.WeilLift p (q.gauges b))

/-- Pairings on the two enlargements with the adjunctions for forgetting,
including and projecting to the product of induced tori. -/
structure ReductionPairing where
  middle : (q.coordinates b n r).enlarge.point.Pairing (q.dualCoordinates b n u).enlarge.cochain
  full : (q.coordinates b n r).enlarge.full.Pairing (q.dualCoordinates b n u).enlarge.full
  forget : TorusComplex.Natural (q.coordinates b n r).enlarge.forgetPoint
    (q.dualCoordinates b n u).enlarge.includeCochain middle Q
  extend : TorusComplex.Natural (q.coordinates b n r).enlarge.includeFull
    (q.dualCoordinates b n u).enlarge.dropPoint middle full
  induced : TorusComplex.Natural (q.coordinates b n r).projection
    ((q.dualCoordinates b n u).inclusion (q.regular_fromMiddle b n u hY)) middle d.pairing

variable [CharZero K] (ε : rationalPoints S.toGrp)
  {y : (Gal(Ω/F) → U) × V}

def reducedPoint (x : (Gal(Ω/F) → U) × V) : (Gal(Ω/F) → U × q.Unordered Ω) × (V × q.Unordered Ω) :=
  (fun σ => (x.1 σ * b.product (q.liftData n ε) σ, (q.coordinates b n r).enlarge.right σ x.2), x.2, 1)

omit [TopologicalSpace U'] [IsTopologicalGroup W] [IsTopologicalGroup U'] in
theorem reducedPoint_cycle (hz : Y.IsCycle z) (hs : q.Signs ε) (hy : X.IsCycle y)
    (hl : IsLocallyConstant y.1) (hv : q.HasValues ε (r.root y.2)) :
    (q.coordinates b n r).enlarge.full.IsCycle (q.reducedPoint b n r ε y) := by
  have he := Signs.proj (q.gauges b) b hz hs hv
  rw [show q.reducedPoint b n r ε y = _ from (q.reduce_eq b n r ε hy he).symm]
  exact (q.coordinates b n r).enlarge.reduce_cycle hy _
    (fixed_coordinate (q.gauges b) (q.coordinates b n r) he hy) (q.reduce_regular b n r y hl _)

omit [CharZero K] in
include hY in
theorem reducedParameter_cycle (hc : Continuous p) (hz : Y.IsCycle z) (hn : ∀ i ∈ q.support, Odd (n i)) :
    (q.dualCoordinates b n u).enlarge.full.IsCycle (q.reducedParameter b n u d.parameter) := by
  rw [← q.remove_eq b n u hz hn d]
  have hf := ((q.dualCoordinates b n u).inclusion (q.regular_fromMiddle b n u hY)).cycle (d.cycle hc)
  exact (q.dualCoordinates b n u).enlarge.remove_cycle hz
    ((q.dualCoordinates b n u).fromMiddle ∘ d.parameter) hf
    (q.parameter_defect b n hz hn d) (q.regular_remove b n u hY hz (f := d.parameter) (d.cycle hc).1)

namespace ReductionPairing
variable {q b n r u hY d} (J : q.ReductionPairing b n r u hY d)

theorem separate (hc : Continuous p) (hz : Y.IsCycle z) (hn : ∀ i ∈ q.support, Odd (n i))
    (hs : q.Signs ε) (hy : X.IsCycle y) (hl : IsLocallyConstant y.1)
    (hv : q.HasValues ε (r.root y.2)) :
    Q.pair y z = d.pairing.pair (1, q.diagonalLift ε Ω) (d.parameter, 1) *
      J.full.pair (q.reducedPoint b n r ε y) (q.reducedParameter b n u d.parameter) := by
  have he := Signs.proj (q.gauges b) b hz hs hv
  have hh := (q.coordinates b n r).separate (q.dualCoordinates b n u)
    (q.regular_fromMiddle b n u hY) Q J.middle J.full d.pairing J.forget J.extend J.induced
    hy hz he (fixed_coordinate (q.gauges b) (q.coordinates b n r) he hy)
    (q.reduce_regular b n r y hl _) (d.cycle hc) (q.parameter_defect b n hz hn d)
    (q.regular_remove b n u hY hz (d.cycle hc).1)
  exact hh.trans (congrArg (d.pairing.pair (1, q.diagonalLift ε Ω) (d.parameter, 1) * ·)
    (congrArg₂ J.full.pair (q.reduce_eq b n r ε hy he) (q.remove_eq b n u hz hn d)))

theorem inverse_pair (hc : Continuous p) (hz : Y.IsCycle z) (hn : ∀ i ∈ q.support, Odd (n i))
    (hs : q.Signs ε) (hy : X.IsCycle y) (hl : IsLocallyConstant y.1)
    (hv : q.HasValues ε (r.root y.2)) (ha : ∀ i, ¬R.Symmetric i → ∀ x, x ≠ 0 → q.χ i x = 1) :
    (q.leading ε : ℂ) * typeThreeCorrection q.factor * ((Q.pair y z)⁻¹ : ℂˣ) =
      ((J.full.pair (q.reducedPoint b n r ε y) (q.reducedParameter b n u d.parameter))⁻¹ : ℂˣ) := by
  rw [← d.pair_lift hc ε ha, J.separate ε hc hz hn hs hy hl hv, ← Units.val_mul,
    mul_inv, ← mul_assoc, mul_inv_cancel, one_mul]

variable {G₀ J' Y' L M : Type*} [Group G₀] [Group J'] [MulDistribMulAction Gal(Ω/F) G₀] [MulAction Gal(Ω/F) Y']
  [Group L] [Group M] [MulDistribMulAction W L] [MulDistribMulAction W M]
  {B₀ : TwistedSpace J' Y'} {π : G₀ →* J'} {ρ : L →* M}
  (t : PinnedTorus X B₀ π) (Z : WeilTorus Y ρ)
variable {S₀ Y₀ A₀ : Type*} [Group S₀] [MulDistribMulAction Gal(Ω/F) S₀] [MulAction Gal(Ω/F) Y₀]
  [MulAction S₀ Y₀] [SMulDistribClass Gal(Ω/F) S₀ Y₀] {x₀ : MulAction.fixedPoints Gal(Ω/F) Y₀}
  [CommGroup A₀] [MulDistribMulAction Gal(Ω/F) A₀] (l : LieSplitting S₀ x₀ A₀)
  (j : KernelTorusMap A₀ X)

theorem relativeConstant {b : R.CorootSystem hp reg Q q.s Z.representative}
    {d : q.WeilLift p (q.gauges b)} (I : q.ReductionPairing b n r u hY d)
    (hc : Continuous p) (hn : ∀ i ∈ q.support, Odd (n i)) (hs : q.Signs ε)
    (hl : IsLocallyConstant t.v) (hv : q.HasValues ε (r.root t.ν))
    (ha : ∀ i, ¬R.Symmetric i → ∀ x, x ≠ 0 → q.χ i x = 1) :
    q.relativeConstant Q t Z l ε j =
      ((I.full.pair (q.reducedPoint b n r ε (t.relative j l.inverse))
        (q.reducedParameter b n u d.parameter))⁻¹ : ℂˣ) := by
  have hlc := t.relative_lc j l.inverse l.inverse_lc hl
  refine I.inverse_pair ε hc Z.cycle hn hs (t.relative_cycle j l.inverse l.inverse_lc (reg _ hlc)) hlc ?_ ha
  change q.HasValues ε (r.root (t.ν * 1))
  rwa [mul_one]

end ReductionPairing
end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
