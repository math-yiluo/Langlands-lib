import Langlands.Endoscopy.Tempered.KostantCoverFactorStatement
import Langlands.Endoscopy.LieTrace.ComparisonReduction

/-! # The incident representative of a projected rational Kostant point -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Weighted TransferFactor
open LieTrace LieTrace.OrdinaryContext
open scoped _root_.CategoryTheory.MonObj RationalLie GeometricLie
open Filter LieKernel
open scoped _root_.Topology LieKernel.Instances

universe u

private local instance affineBaseChange {F K : Type u} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000 in
/-- The projected Kostant point with a central shift belongs to the orbit
selected by incidence with the projected lowering vector. -/
def KostantCoverIncidentStatement : Prop :=
  ∀ {F K : Type u} [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {C : OrdinaryContext K G G H} {E : OrdinaryData G H} (r : OrdinaryRow K E)
    {x : RationalLie.Space G} (D : C.Diagram r.y x) (b : FactorChoice D),
    IsConnectedReductive G → D.z = x → E.image r.y x →
    let a := D.choice
    let d := C.pinSC
    let q := d.toSplitPinning
    let f := Lie.targetMapLinear (a.covering ≫ a.derivedInclusion) F
    ∀ (t : RootPinning q.inclusion q.rootDatum q.base) (c : q.base.support → ℤ),
      (∀ j, t.rootVector j = (c j : K) • q.pinning.rootVector j) →
      let p : SplitPinning _ := {q with pinning := t}
      IsPrincipalExpansion p c → ∀ (z : RegularCartan p) (Y : RationalLie.Space a.cover),
        IsKostantValue p z.vector (Additive.ofMul (Lie.kernelFieldExtension (K := K)
          a.cover Y.toMul)) → Lie.elementCentralizer G (x - f Y).toMul = ⊤ →
        b.I = 1 ∧ ∃ Y₀ : RationalLie.Space a.cover,
          Additive.ofMul (Lie.kernelFieldExtension (K := K) a.cover Y₀.toMul) = principalMinus p ∧
          ∀ (s : Fˣ), Tendsto (fun n : ℕ => ((s : F) ^ 2) ^ n) atTop (𝓝 0) →
          ∀ (N : RationalLie.Space G), (∃ g : rationalPoints G, g • f Y₀ = N) →
          ∀ (ℓ : Fin r.X.n), (∀ j, N ∈ closure (Set.range
            (fun p : ℕ × rationalPoints G => (s ^ 2) ^ p.1 • (p.2⁻¹ • r.X.point j))) → j = ℓ) →
            (∃ g : rationalPoints G, g • r.X.point ℓ = x) ∧
            ((∀ g : rationalPoints G, E.Δ r.y (g • x) = E.Δ r.y x) →
              E.Δ r.y (r.X.point ℓ) = E.Δ r.y x)

end Langlands.Endoscopy.Tempered
