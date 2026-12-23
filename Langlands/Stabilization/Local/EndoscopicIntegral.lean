import Langlands.Stabilization.Local.EndoscopicTheta
import Langlands.Stabilization.Local.StableSupport
import Langlands.Endoscopy.Weighted.OrbitalGerm

/-! # Compact endoscopic weighted integrals at a Levi datum, MW VIII.3.9 -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.EndoscopicFamily
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm CompactSystem

universe u v w r k l m s z
variable {ι : Type w} {A B : ι → Tests.{u,v}} {C D : Tests.{u,v}}
  {W : Type k} [Group W] [TopologicalSpace W]
  (F : EndoscopicFamily.{u,v,w,k,l} C B W) (S : StableSystem.{u,v,w,r,k} A B W)
  (cI : ∀ G, Dist D →ₗ[ℂ] Dist (A G))

/-- The compact weighted integral on one elliptic relevant Levi datum, when
all its ambient terms are evaluated on stable classes. -/
def compactIntegral : Dist D →ₗ[ℂ] Dist C :=
  (F.theta S (fun G => (cI G).flip)).flip

/-- The quasisplit inner convention with the identity summand evaluated on
ordinary test classes. -/
def principalIntegral (G : ι) : Dist D →ₗ[ℂ] Dist (A G) :=
  (principal S (fun H => (cI H).flip) G).flip

/-- Evaluation in terms of the stable compact integrals for a fixed
geometric input, including cancellation in the principal case. -/
def CompactIntegralStatement : Prop :=
  ∀ {ι : Type w} {A B : ι → Tests.{u,v}} {C D : Tests.{u,v}}
    {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{u,v,w,r,k} A B W) (cI : ∀ G, Dist D →ₗ[ℂ] Dist (A G)),
  (∀ (F : EndoscopicFamily.{u,v,w,k,l} C B W) (δ : Dist D) (x : C.Q),
    F.compactIntegral S cI δ x = ∑ s, F.coeff s *
      S.stable (fun G => cI G δ) (F.groupAt s) (F.transfer s x)) ∧
  ∀ G δ x, principalIntegral S cI G δ x = S.stableIntegral (fun H => cI H δ) G x +
    ∑ s, S.coeff G s * S.stable (fun H => cI H δ) (S.child G s) (S.transfer G s x) ∧
    principalIntegral S cI G δ x = cI G δ x

/-- In any fixed support coordinates on the geometric distributions, the
support assertion for the stable system passes to the endoscopic sum. -/
def CompactIntegralSupportStatement : Prop :=
  ∀ {ι : Type w} {A B : ι → Tests.{u,v}} {C D : Tests.{u,v}}
    {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{u,v,w,r,k} A B W) (cI : ∀ G, Dist D →ₗ[ℂ] Dist (A G))
    (M : Type m) {X : Type s} [Group M] [MulAction M X] [TopologicalSpace X]
    {Γ : Type z} (supp : Γ → Set X) (δ : Γ → Dist D),
    (∀ G, SupportedOnCompact M supp (fun γ x => cI G (δ γ) x)) →
    (∀ F : EndoscopicFamily.{u,v,w,k,l} C B W,
      SupportedOnCompact M supp (fun γ x => F.compactIntegral S cI (δ γ) x)) ∧
    ∀ G, SupportedOnCompact M supp (fun γ x => principalIntegral S cI G (δ γ) x)

def EndoscopicIntegralStatement : Prop :=
  CompactIntegralStatement.{u,v,w,r,k,l} ∧
    (StableSystem.StableSupportStatement.{u,v,w,r,k,m,s,z} →
      CompactIntegralSupportStatement.{u,v,w,r,k,l,m,s,z})

end Langlands.Stabilization.Local.EndoscopicFamily
