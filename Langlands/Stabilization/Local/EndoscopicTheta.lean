import Langlands.Stabilization.Local.StableTheta

/-! # First endoscopic compact theta, MW VIII.3.1–2 -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local
open Endoscopy.SimultaneousTransfer CompactSystem

universe u v w r t k l p

/-- The elliptic summands for a fixed relevant elliptic Levi datum, with the
stable targets indexed by the nodes of a subtraction system. -/
structure EndoscopicFamily (C : Tests.{u,v}) {ι : Type w} (B : ι → Tests.{u,v})
    (W : Type k) [Group W] [TopologicalSpace W] where
  Param : Type l
  [finite : Fintype Param]
  groupAt : Param → ι
  pair : Param → EllipticPair W
  rows : ∀ s, Matching C (B (groupAt s))
  determines : ∀ s, (rows s).Determines
  transfer : ∀ s, C.Q →ₗ[ℂ] (B (groupAt s)).Q
  isTransfer : ∀ s, (rows s).IsTransfer (transfer s)

attribute [instance] EndoscopicFamily.finite

namespace EndoscopicFamily
variable {ι : Type w} {A B : ι → Tests.{u,v}} {C : Tests.{u,v}}
    {W : Type k} [Group W] [TopologicalSpace W]
    (F : EndoscopicFamily.{u,v,w,k,l} C B W) (S : StableSystem.{u,v,w,r,k} A B W)
    {V : Type t} [AddCommGroup V] [Module ℂ V] (base : Row A V)

def coeff (s : F.Param) : ℂ := (Coefficient.iLevi (F.pair s).D (F.pair s).E : ℚ)

/-- Formula (1) when all the summands are defined on stable classes. -/
def theta : C.Q →ₗ[ℂ] V := ∑ s, F.coeff s • (S.stable base (F.groupAt s)).comp (F.transfer s)

/-- Replace the identity summand by the subtraction on ordinary classes. -/
def principal (G : ι) : (A G).Q →ₗ[ℂ] V := S.subtract base G +
  ∑ s, S.coeff G s • (S.stable base (S.child G s)).comp (S.transfer G s)

/-- Action of a function of height on orbital classes in evaluation coordinates. -/
def Multiplier (T : Tests.{u,v}) (b : T.Index → ℂ) (q : Module.End ℂ T.Q) : Prop :=
  ∀ i x, T.eval i (q x) = b i * T.eval i x

/-- The ordinary input transformations cover the stable ones and respect
subtraction. The second condition is checked before taking stable quotients. -/
def Covers (G H : ι) (q : (B G).Q →ₗ[ℂ] (B H).Q) (p : Module.End ℂ V) : Prop :=
  ∃ a : (A G).Q →ₗ[ℂ] (A H).Q, ∀ x, S.proj H (a x) = q (S.proj G x) ∧
    S.subtract base H (a x) = p (S.subtract base G x)

/-- Automorphisms permute the parameters, preserve indices and transport the
matching rows and the ordinary systems of the corresponding groups. -/
def Symmetric (aut : Subgroup (V ≃ₗ[ℂ] V)) : Prop :=
  ∀ a ∈ aut, ∃ e : Equiv.Perm F.Param, ∀ s, F.coeff (e s) = F.coeff s ∧
    ∃ q : (B (F.groupAt s)).Q ≃ₗ[ℂ] (B (F.groupAt (e s))).Q,
      (F.rows (e s)).IsTransfer (q.toLinearMap.comp (F.transfer s)) ∧
      Covers S base (F.groupAt s) (F.groupAt (e s)) q.toLinearMap a.toLinearMap

/-- Independence of lifts, multiplication by functions constant on matching
pairs and invariance under the group acting on the stable target. -/
def FamilyStatement : Prop :=
  ∀ {ι : Type w} {A B : ι → Tests.{u,v}} {C : Tests.{u,v}}
    {W : Type k} [Group W] [TopologicalSpace W]
    (F : EndoscopicFamily.{u,v,w,k,l} C B W) (S : StableSystem.{u,v,w,r,k} A B W)
    {V : Type t} [AddCommGroup V] [Module ℂ V] (base : Row A V),
    (∀ s, S.Descends base (F.groupAt s)) →
    (∀ x (y : ∀ s, (A (F.groupAt s)).Q), (∀ s, S.proj (F.groupAt s) (y s) = F.transfer s x) →
      F.theta S base x = ∑ s, F.coeff s • S.subtract base (F.groupAt s) (y s)) ∧
    (∀ (b : C.Index → ℂ) (c : ∀ s, (B (F.groupAt s)).Index → ℂ)
      (d : Module.End ℂ C.Q) (q : ∀ s, Module.End ℂ (B (F.groupAt s)).Q) (p : Module.End ℂ V),
      Multiplier C b d → (∀ s, Multiplier _ (c s) (q s)) →
      (∀ s (j : (F.rows s).regular) i, i ∈ ((F.rows s).coeff j).support → b i = c s j.val) →
      (∀ s, Covers S base (F.groupAt s) (F.groupAt s) (q s) p) →
      ∀ x, F.theta S base (d x) = p (F.theta S base x)) ∧
    (∀ aut, F.Symmetric S base aut → ∀ x, ∀ a ∈ aut, a (F.theta S base x) = F.theta S base x)

/-- Formula (2) and its equivariance, without ambient stability. -/
def PrincipalStatement : Prop :=
  ∀ {ι : Type w} {A B : ι → Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{u,v,w,r,k} A B W) {V : Type t} [AddCommGroup V] [Module ℂ V]
    {U : Type p} [AddCommGroup U] [Module ℂ U] (pst : U →ₗ[ℂ] V) (θ : Row A U) (G : ι),
    let T := principal S (fun L => pst.comp (θ L)) G
    T = pst.comp (θ G) ∧
    (∀ (d : Module.End ℂ (A G).Q) (q : Module.End ℂ U) (p : Module.End ℂ V),
      (∀ x, θ G (d x) = q (θ G x)) → (∀ y, pst (q y) = p (pst y)) → ∀ x, T (d x) = p (T x)) ∧
    (∀ aut : Subgroup (V ≃ₗ[ℂ] V), (∀ a ∈ aut, ∀ y, a (pst y) = pst y) →
      ∀ x, ∀ a ∈ aut, a (T x) = T x)

def EndoscopicThetaStatement : Prop :=
  FamilyStatement.{u,v,w,r,t,k,l} ∧ PrincipalStatement.{u,v,w,r,t,k,p}

end EndoscopicFamily
end Langlands.Stabilization.Local
