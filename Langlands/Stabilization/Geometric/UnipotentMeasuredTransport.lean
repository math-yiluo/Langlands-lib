import Langlands.Stabilization.Geometric.UnipotentOrbitProjection
import Langlands.Stabilization.Geometric.UnipotentRationalTransport
import Langlands.Stabilization.Geometric.UnipotentComponentMeasures

/-! # Transport of the rational orbital kernels by pullback of tests -/

noncomputable section

open Langlands.Global Langlands.TraceFormula.Ordinary.RationalTest
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open _root_.Langlands.Stabilization.Geometric.Descent OrbitalLift

attribute [local instance] Component.pointTopology component_group component_hausdorff
  GeometricTests.partTopology GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_secondCountable GlobalCentralTorus.domain_locallyCompact
  LeviInduction.domainMeasurable LeviInduction.domainBorel

variable {F : Type} [Field F] [NumberField F] {G H : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {Y : GlobalCentralTorus H}
    {ζ : Z.Character} {ξ : Y.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {U : GeometricTests ξ S}
    {D : DistributionBasis ζ S T} {E : DistributionBasis ξ S U}
    {B C : Type}

/-- Obtain an orbital ratio at a specified rational diagonal tuple, including
one presented on a propositionally equal tuple of components. -/
theorem UnipotentSeries.ratioAt (A : UnipotentSeries D B)
    (i : G.Index) {x : (G.component i).points} (hx : (G.component i).Unipotent x)
    {k : G.Indices S} (a : Z.domain S k)
    (he : (⟨k, a.val⟩ : G.Points S) = ⟨G.indices S i, G.rationalAt S i x⟩) :
    ∃ (m : QuotientMeasure a) (r : ℂˣ), D.OrbitalRatio (pureClass T i hx) m r := by
  obtain rfl : k = G.indices S i := congrArg Sigma.fst he
  let b : ↥(UnipotentIndices G S i) := ⟨_, x, hx, rfl⟩
  obtain ⟨n, hn⟩ := A.componentMeasure i unipotentBounded b
  have ha : a.val = G.rationalAt S i x := eq_of_heq (Sigma.mk.inj he).2
  have hrep : Z.orbit (Z.domain S) (G.indices S i) a.val = (pureClass T i hx).val := by
    rw [ha]
    rfl
  have hclass : (⟨i, ConjClasses.mk (G.rationalAt S i (UnipotentIndices.rep b))⟩ :
      Σ l, ConjClasses (G.ComponentPoints S (G.indices S l))) = ⟨i, ConjClasses.mk a.val⟩ := by
    rw [ha, UnipotentIndices.mk_rep]
  obtain ⟨m, hm⟩ := hn.of_class_eq (i := i) (j := i) (y := a) hclass hrep
  exact ⟨m, _, hm⟩

namespace Descent.BasisTransport

variable (P : BasisTransport D E) (q : GlobalCentralExtension H G)

/-- Compatibility of the height domains and pointwise pullback of tests
for the specified central extension. -/
structure PullsTests : Prop where
  height : ∀ x : Y.Domain S, q.pointsAt S x.1 x.2.val ∈ Z.domain S (q.indicesAt S x.1)
  pullback : ∀ (f : T.space) (x : Y.Domain S), (P.test f).val x =
    f.val ⟨q.indicesAt S x.1, q.onHeight height x.1 x.2⟩

variable {P q}

theorem PullsTests.pureKernels (h : P.PullsTests q) (hc : ConjugacyMeasureStatement.{0})
    (A : UnipotentSeries D B) (A' : UnipotentSeries E C) : P.PureKernels q := by
  intro j y hy f hf
  let k := H.indices S j
  let a : Y.domain S k :=
    (RationalOrbit.pure (H := H) (i := j) ξ unipotentBounded U.arch hy).heightPoint
  let e := q.onHeight h.height k
  have hu (v : S) : ((H.localGroup v.val).component (k v)).Unipotent (a.val v) :=
    hy.localize ((H.localization v.val).component j)
  obtain ⟨m, r, hm⟩ := A'.ratioAt j hy a rfl
  obtain ⟨n, s, hn⟩ := A.ratioAt (q.index j) (hy.map (q.map j)) (e a) (q.quotientAt_eq S j y)
  obtain ⟨c, _, he⟩ := (q.orbitProjection h.height U.arch k a hu).eval hc m n
  let F₀ : Z.domain S (q.indicesAt S k) → ℂ := fun z => f.val ⟨_, z⟩
  have hp : (fun z : Y.domain S k => (P.test f).val ⟨k,z⟩) = F₀ ∘ e :=
    funext fun z => h.pullback f ⟨k,z⟩
  have hzero : n.eval F₀ = 0 := (hn.value_eq f).trans (by rw [hf, mul_zero])
  refine (mul_eq_zero.mp (show (r : ℂ) * E.invariant (E.orbital (pureClass U j hy)) (P.test f) = 0
    from (hm.value_eq _).symm.trans ?_)).resolve_left r.ne_zero
  change m.eval (fun z : Y.domain S k => (P.test f).val ⟨k,z⟩) = 0
  rw [hp, he, hzero, mul_zero]

end Descent.BasisTransport

namespace Descent.EllipticTransport

variable {M : CoefficientSystem.{0,0,0,0} F} (X : EllipticTransport M D E) (R : M.Resolved)
    (A : R.RawFamilies) (hl : UnipotentRawLiftsStatement.{0,0,0,0,0})
    (hc : ConjugacyMeasureStatement.{0}) {q : GlobalCentralExtension H G}
    (h : X.basis.PullsTests q)

include A hl hc h in
theorem measuredKernels : X.basis.PureKernels q :=
  h.pureKernels hc
    (A.series hl (A := M.problem X.sourceIndex (R.b X.sourceIndex)) ⟨X.sourceIndex,rfl⟩)
    (A.series hl (A := M.problem X.targetIndex (R.b X.targetIndex)) ⟨X.targetIndex,rfl⟩)

/-- Use the measures of the two cases in the resolved system to match
the stable elliptic indices of the identity part. -/
def measuredFibre (A : R.RawFamilies) (hl : UnipotentRawLiftsStatement.{0,0,0,0,0})
    (hc : ConjugacyMeasureStatement.{0}) {q : GlobalCentralExtension H G}
    (h : X.basis.PullsTests q) (p : ζ.Part S) (hp : ζ.IsUnipotentPart S p) :
    {j : D.delta p // (⟨p,j⟩ : D.ΔE) ∈ (X.left R.b).Δell} ≃
    {j : E.delta (X.basis.part p) //
      (⟨X.basis.part p,j⟩ : E.ΔE) ∈ (X.right R.b).Δell} :=
  X.identityFibre R (X.measuredKernels R A hl hc h) p hp

end Descent.EllipticTransport

end Langlands.Stabilization.Geometric
