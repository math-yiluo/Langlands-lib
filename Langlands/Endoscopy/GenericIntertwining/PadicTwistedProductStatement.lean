import Langlands.Endoscopy.GenericIntertwining.PadicArthurInversions
import Langlands.Endoscopy.GenericIntertwining.ClassicalProductStatement

/-! # Classical Weyl products with shifted epsilon factors

AGIKMS v3, §1.7 and §A.6, with the base parameter fixed and the Weyl
corrections evaluated at an arbitrary block twist.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.CommonClosureSpectral
open Langlands.LocalFactor.CommonClosureWeilDeligne
open ClassicalTits LiftScalar ClassicalWeight ClassicalFold ClassicalPinned Aubert.General
open ArthurNormalization PadicClassical
open scoped Classical

universe u v l g d t

/-- The product at an unramified twist, given the two same-Levi identities there.
The correction at the middle Levi uses the transported pairs and block characters.
Only the original representation is tested on the central elements `y(-1)`. -/
def PadicTwistedProductStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {ψ : AdditiveCharacter F E} (C : Constants.{u,v} F E ψ)
    {k : Kind} {n : ℕ} (L M N : Levi k n), L.Standard → M.Standard → Form L → Form M →
  ∀ (a b : Signed n), L.Relative M a →
  ∀ (P : Path (Weight n)) (x : L.splitCenter) (c : Weight n → L.splitCenter)
    (A R : Path (Lattice n)),
    ClassicalWeight.Realizes L M N a b P x c → ClassicalFold.Realizes L M N a b A R →
  ∀ (J : PadicClassical.Parameter.{u,v} ψ C.w L P)
    {K : Type l} [Field K] [Algebra E.field K]
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {U : Frame k n K G} {D D' D'' : Parabolic G} (h : U.Realizes L D E.field)
    {r : Lift D D'} {s : Lift D' D''} {t : Lift D D''} (q : Correction h a b r s t)
    {V : Type d} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ D.M V)
    {ι : Type t} [Fintype ι] (H : D.M →* Multiplicative (ι → ℤ)) (q₀ : ℝ)
    (wt : ι → Lattice n) (z : ι → ℂ),
    (∀ y : L.splitCenter, ∀ v : V,
      π (Frame.eval h y (-1)) v = ((J.torus y.val).toMul : ℂ) • v) →
    let σ := unramifiedTwist π H q₀ z
    ∀ (B : SameLeviFamily D.M σ) (B' : SameLeviFamily D'.M (r.act σ)),
      (B r.pullback t.pullback).comp (B D.toLevi r.pullback) = B D.toLevi t.pullback →
      (q.p.transports_pullback.left σ 1).comp (B r.pullback t.pullback) =
        (B' D'.toLevi s.pullback).comp (r.transports_pullback.left σ 1) →
      t.normalizedOperator σ B (arrowAt C L N J.splitting J.pair J.cont (b.comp a) wt z) =
        (D''.map (q.p.cast σ)).comp
          ((s.normalizedOperator (r.act σ) B'
            (arrowAt C M N J.splitting (J.pair ∘ (weightTransport a).symm)
              (fun β => J.cont ((weightTransport a).symm β)) b (fun i => a.act (wt i)) z)).comp
            (r.normalizedOperator σ B (arrowAt C L M J.splitting J.pair J.cont a wt z)))

end Langlands.Endoscopy.GenericIntertwining
