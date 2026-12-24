import Langlands.Endoscopy.Weighted.DiagramDualBoundary
import Langlands.Endoscopy.Weighted.DiagramGeometricBoundary

/-! # The comparison of relative constants by transport of pinnings -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits
open TwistedConjugacy LocalDuality StableOrbit Langlands.GroupTheory

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramTransferRoots
variable (q : DiagramTransferRoots R)

variable {Ω : Type} [Field Ω] [Algebra F Ω]
variable {U V : Type*} [CommGroup U] [CommGroup V]
  {X : TorusComplex Gal(Ω/F) U V}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {W : Type} {U' V' : Type*} [Group W] [TopologicalSpace W]
  [CommGroup U'] [CommGroup V'] {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p}
  {H₀ H₁ : Type*} [Group H₀] [Group H₁] [MulDistribMulAction W H₀] [MulDistribMulAction W H₁]
  {ρ : H₀ →* H₁} {Z₀ : WeilTorus Y ρ}
  (b : R.CorootSystem hp reg Q q.s Z₀.representative)

variable (r : NormRoots X R)

open WeylCup
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable [TopologicalSpace U'] (u : q.DualNormRoots p Y Z₀.representative) [Normal F K]
  {Λ : Type} [Group Λ] {a : DiagramRootSymmetry C Λ}
  {M N M' N' : Type*} [CommGroup M] [CommGroup N] [CommGroup M'] [CommGroup N']
  {Z : TorusComplex Λ M N} {Z' : TorusComplex Λ M' N'}
  {δ : Λ →* MulAut Ωˣ} {c : a.orientation.Evaluation δ Z}
  {c' : a.orientation.Evaluation (1 : Λ →* MulAut ℂˣ) Z'}
  {L : SignedAction W a.orientation.signs}
namespace Placement
variable {q b r u} (Dg : q.Placement b R.powers r u (L := L) (c := c) (c' := c'))
  [CharZero K] [CharZero Ω] [IsTopologicalGroup W] [IsTopologicalGroup U']
  (J₀ : SignedModel L c.coordinates c'.coordinates)
  (ε : rationalPoints S.toGrp) (d : q.WeilLift p (q.gauges b))
  {J J' Y' : Type*} [Group J] [Group J'] [MulDistribMulAction Gal(Ω/F) J]
  [MulAction Gal(Ω/F) Y'] {B₀ : TwistedSpace J' Y'} {π : J →* J'} (t : PinnedTorus X B₀ π)
  {S₀ Y₀ A₀ : Type*} [Group S₀] [MulDistribMulAction Gal(Ω/F) S₀]
  [MulAction Gal(Ω/F) Y₀] [MulAction S₀ Y₀] [SMulDistribClass Gal(Ω/F) S₀ Y₀]
  {x₀ : MulAction.fixedPoints Gal(Ω/F) Y₀} [CommGroup A₀] [MulDistribMulAction Gal(Ω/F) A₀]
  (l : LieSplitting S₀ x₀ A₀) (χ : LocallyConstantH1 Gal(Ω/F) A₀ →* ℂˣ) {L₀ : ℂˣ}
  (i : OrbitEmbedding (l.orbit χ L₀) t)
  {J₁ J₂ Y₁ : Type*} [Group J₁] [Group J₂] [MulDistribMulAction Λ J₁]
  {B₁ : TwistedSpace J₂ Y₁} {π₁ : J₁ →* J₂} {T₁ : TwistedCoordinates Z B₁ π₁}
  (A₁ : Normalizers T₁) {J₃ J₄ : Type*} [Group J₃] [Group J₄] [MulDistribMulAction Λ J₃]
  (π₂ : J₃ →* J₄)

/-- Pinning transports on both sides of the pairing and the root formulas
for their torus factors. The geometric torus uses the shifted coroot product. -/
structure PinnedData where
  geometric : GeometricInput A₁ J₀.geom
  dual : DualInput π₂ J₀.dual
  words : Z₀.Words
  forward : Dg.PinningTransport ε t l χ i A₁ J₀.geom geometric
  backward : Dg.WeilTransport ε dual words
  expansion : WeilExpansion (b := b) (u := u) words d
  adapted : q.AdaptedData ε
  values : r.HasValues ε t.ν
  groupProduct : t.r = b.special q.a
  lieProduct : ∀ σ, i.incl (l.r σ).val = t.sc (b.product (q.lieData b ε) σ)

namespace PinnedData
variable {Dg J₀ ε d t l χ i A₁ π₂} (P₀ : Dg.PinnedData J₀ ε d t l χ i A₁ π₂)

def boundaries : Logarithms.Boundaries ε (t.relative i.j l.inverse) d Dg J₀ where
  v := P₀.forward.v
  v' := P₀.backward.shift
  geom₀ := P₀.forward.geom₀ P₀.adapted P₀.values P₀.groupProduct P₀.lieProduct
  geom₁ := P₀.forward.geom₁
  dual₀ := P₀.backward.dual₀ P₀.expansion
  dual₁ := P₀.backward.dual₁

variable (B₂ : Dg.Logarithms J₀) (hY : ∀ f, Y.regular f ↔ Continuous f)
  (hc : Continuous p) (hs : q.AllSigns ε) (hl : IsLocallyConstant t.v)

include P₀ hY hc hs hl in
def represents : B₂.specialization.Represents (q.fullPoint b R.powers r ε (t.relative i.j l.inverse))
    (q.fullParameter b R.powers u d.parameter) := by
  have h := t.relative_lc i.j l.inverse l.inverse_lc hl
  refine B₂.represents hY hc Z₀.cycle (fun j _ => R.powers_odd j) hs
    (t.relative_cycle i.j l.inverse l.inverse_lc (reg _ h)) h ?_ P₀.boundaries
  change r.HasValues ε (t.ν * 1)
  rw [mul_one]
  exact P₀.values

end PinnedData

variable (B₂ : Dg.Logarithms J₀) (hY : ∀ f, Y.regular f ↔ Continuous f)

/-- Adjointness for the two enlargements, with the pairing of the common
model pulled back by logarithms at the final stage. -/
structure Pairings where
  inner : q.ReductionPairing b R.powers (q.onSupport r) (q.supportedDual u) hY d
  middle : (q.fullGeom b R.powers r).point.Pairing (q.fullDual b R.powers u).cochain
  forget : TorusComplex.Natural (q.fullGeom b R.powers r).forgetPoint
    (q.fullDual b R.powers u).includeCochain middle inner.full
  extend : TorusComplex.Natural (q.fullGeom b R.powers r).includeFull
    (q.fullDual b R.powers u).dropPoint middle B₂.specialization.pairing

namespace PinnedData
variable {Dg J₀ ε d t l χ i A₁ π₂ B₂ hY} (P₀ : Dg.PinnedData J₀ ε d t l χ i A₁ π₂)
  (E₀ : Dg.Pairings J₀ d B₂ hY) (hc : Continuous p) (hs : q.AllSigns ε) (hl : IsLocallyConstant t.v)
  (ha : ∀ j, ¬R.Symmetric j → ∀ x, x ≠ 0 → q.χ j x = 1)

include P₀ E₀ hc hs hl ha in
theorem relative : q.relativeConstant Q t Z₀ l ε i.j = ((J₀.model.reference)⁻¹ : ℂˣ) := by
  have hlc := t.relative_lc i.j l.inverse l.inverse_lc hl
  have hy := t.relative_cycle i.j l.inverse l.inverse_lc (reg _ hlc)
  have hv : r.HasValues ε (t.relative i.j l.inverse).2 := by
    change r.HasValues ε (t.ν * 1)
    rw [mul_one]
    exact P₀.values
  have hn : ∀ j ∈ q.support, Odd (R.powers j) := fun j _ => R.powers_odd j
  have hx := q.inner_cycle b R.powers r ε Z₀.cycle hs hy hlc hv
  have hz := q.reducedParameter_cycle b R.powers (q.supportedDual u) hY d hc Z₀.cycle hn
  have he := (q.geomLift b R.powers r ε Z₀.cycle hs hy hlc hv).pair
    (q.dualLift b R.powers u hY d hc Z₀.cycle hn) E₀.inner.full E₀.middle B₂.specialization.pairing
    E₀.forget E₀.extend hx hz
  rw [q.geomLift_eq, q.dualLift_eq] at he
  have hm := B₂.pair_eq hY hc Z₀.cycle hn hs hy hlc hv P₀.boundaries
  exact (E₀.inner.relativeConstant ε t Z₀ l i.j hc hn hs.restrict hl
    (q.onSupport_values r ε t.ν P₀.values) ha).trans
    (congrArg (fun a : ℂˣ => ((a⁻¹ : ℂˣ) : ℂ)) (he.trans hm))

end PinnedData
end Placement
end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
