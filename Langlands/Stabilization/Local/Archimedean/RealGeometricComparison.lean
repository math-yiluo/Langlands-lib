import Langlands.Stabilization.Local.Archimedean.RealIntegralLink
import Langlands.Stabilization.Local.Archimedean.RealEndoscopicIntegral
import Langlands.Stabilization.Local.EndoscopicLink

/-! # The K-space links and the conditional orbital identity (MW IX.7.1, IX.7.4) -/

noncomputable section
open Classical Finset Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Archimedean
open Weighted

universe w r k l x u a z b y

variable {A C : Tests.{0,0}} {K : Type u} {L : Type a} [PartialOrder L] [OrderTop L]
  {V : L → Type z} [∀ l, AddCommGroup (V l)] [∀ l, Module ℂ (V l)]
  {W : Type k} [Group W] [TopologicalSpace W]

/-- Component coordinates for the ordinary Levi rows. Only `read p h (slot p h)`
is used. The top slot of a component is precisely its ambient group. -/
structure RealLeviSlots (O : K → RealComponent A C) (V : L → Type z)
    [∀ l, AddCommGroup (V l)] [∀ l, Module ℂ (V l)] where
  ord : ∀ p, RealInvariantRows (O p).N
  slot : ∀ p, (O p).N.L → L
  top : ∀ p h, slot p h = ⊤ ↔ h = (O p).N.top
  read : ∀ p h l, V l →ₗ[ℂ] ((O p).N.X h).Iac

namespace RealLeviSlots
variable {O : K → RealComponent A C} (S : RealLeviSlots O V)

/-- Recover the component compact maps, and the compact inclusion at the top. -/
def Coordinates (c : ∀ l, C.Q →ₗ[ℂ] V l) : Prop :=
  (∀ p h f, S.read p h (S.slot p h) (c (S.slot p h) f) =
    (S.ord p).theta h (O p).N.top ((O p).test f)) ∧
  ∀ p f, S.read p (O p).N.top ⊤ (c ⊤ f) = (S.ord p).j (O p).N.top ((O p).test f)

variable [Fintype K]

/-- The sum of ordinary invariant rows over component Levis at `l`. -/
def row (γ : Dist A) (l : L) : Module.Dual ℂ (V l) :=
  ∑ p, ∑ h ∈ univ.filter (fun h => S.slot p h = l),
    ((S.ord p).I h ((O p).dist γ)).comp (S.read p h l)

/-- The ordinary invariant weighted integral at the top on compact tests. -/
def ordinary (γ : Dist A) : Dist C :=
  ∑ p, ((S.ord p).ordinary (O p).N.top ((O p).dist γ)).comp (O p).test

end RealLeviSlots

/-- The first invariant endoscopic integral in the same coordinates as the
first compact integral, using the ordinary invariant rows before compact subtraction. -/
def RealIntegralDatum.invariant {B : Tests.{0,0}} (P : RealIntegralDatum.{w,r,k,l} B C W)
    (R : ∀ H, RealInvariantRows (P.N H)) (δ : Dist B) : Dist C :=
  P.F.theta P.S (fun H => (R H).ordinary (P.N H).top (P.dist δ))

/-- Stable links in the ambient family and assembly of the compact theta
values on projected fibres. The top identification is on compact inputs only. -/
def RealIntegralDatum.Fibres [Fintype L] {B : Tests.{0,0}}
    (P : RealIntegralDatum.{w,r,k,l} B C W) (R : ∀ H, RealInvariantRows (P.N H))
    (δ : Dist B) (f : C.Q) (v : ∀ l, V l) (X : LinkExpansion.{a,l,z,b,y} P.F.coeff V) : Prop :=
  X.Assembles v ∧
  (∀ s, P.S.stable (realIntegralRow P.N (P.dist δ)) (P.F.groupAt s) (P.F.transfer s f) =
    ∑ l, X.term s l) ∧ X.lower ⊤ (v ⊤) = P.invariant R δ f

/-- The two links, followed by (1) under (Hyp) and the proper induction
hypotheses. The endoscopic side is read on every transfer decomposition. -/
def RealGeometricComparisonStatement : Prop :=
  RealIntegralLinkStatement → LinkExpansion.RegroupStatement.{a,l,z,b,y} →
  ∀ {A C : Tests.{0,0}} {K : Type u} [Fintype K] (O : K → RealComponent A C)
    {L : Type a} [PartialOrder L] [OrderBot L] [OrderTop L] [Fintype L]
    {V : L → Type z} [∀ l, AddCommGroup (V l)] [∀ l, Module ℂ (V l)]
    (S : RealLeviSlots O V) (c c' : ∀ l, C.Q →ₗ[ℂ] V l), S.Coordinates c →
    ∀ {W : Type k} [Group W] [TopologicalSpace W] {J : Type x} [Fintype J]
      (E : J → WeightedTransfer A W) (U : ∀ i, Submodule ℂ (Dist (E i).target))
      (P : ∀ i, RealIntegralDatum.{w,r,k,l} (E i).target C W)
      (R : ∀ i H, RealInvariantRows ((P i).N H))
      (X : ∀ (_ : ∀ i, U i) (_ : C.Q) i, LinkExpansion.{a,l,z,b,y} (P i).F.coeff V),
      (∀ d f i, (P i).Fibres (R i) (d i) f (fun l => c' l f) (X d f i)) →
      let T := leviTransferSum E U
      (∀ γ f, realComponentSum O γ f = ∑ l, S.row γ l (c l f)) ∧
      (∀ d f, ∑ i, (P i).row (d i) f = ∑ l, ∑ i, (X d f i).lower l (c' l f)) ∧
      ((⊥ : L) ≠ ⊤ → (∀ l, l ≠ ⊥ → c' l = c l) →
        (∀ d f l, l ≠ ⊤ → ∀ v, ∑ i, (X d f i).lower l v = S.row (T d) l v) →
        (∀ d f, ∑ i, (P i).invariant (R i) (d i) f = S.ordinary (T d) f) →
        (∀ d f, (∑ i, (P i).row (d i) f) - realComponentSum O (T d) f =
          S.row (T d) ⊥ (c' ⊥ f - c ⊥ f)) ∧
        (c' ⊥ = c ⊥ → ∀ d, ∑ i, (P i).row (d i) = realComponentSum O (T d)))

end Langlands.Stabilization.Local.Archimedean
