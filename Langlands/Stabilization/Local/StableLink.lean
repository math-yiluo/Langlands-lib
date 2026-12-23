import Langlands.Stabilization.Local.EndoscopicLink

/-! # The stable link by induction on the ambient group, MW VIII.4.1(ii) -/

noncomputable section
open Classical Finset

namespace Langlands.Stabilization.Local.StableSystem
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm CompactSystem
  EndoscopicFamily LinkExpansion

universe u v w r k x z p q t
variable {ι : Type w} {A B : ι → Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{u,v,w,r,k} A B W)

/-- Include the identity with coefficient one before performing the regrouping. -/
def fullWeight (G : ι) : Option (S.Proper G) → ℂ
  | none => 1
  | some s => S.coeff G s

/-- The terms of the stable link, before passage to the stable quotient of
ambient test classes. `θ G l` is the stable compact theta to the Levi `l`. -/
def LinkFormula (base : Row A ℂ) {L : ι → Type x} [∀ G, Fintype (L G)]
    {Y : ∀ G, L G → Type t} [∀ G l, AddCommGroup (Y G l)] [∀ G l, Module ℂ (Y G l)]
    (P : ∀ G l, Module.Dual ℂ (Y G l)) (θ : ∀ G l, (A G).Q →ₗ[ℂ] Y G l) : Prop :=
  ∀ G f, S.stableIntegral base G f = ∑ l, P G l (θ G l f)

/-- At every group and input, give the two descriptions of the principal datum.
For a proper parameter, identify the Levis of the smaller group with the elliptic
projections and identify the individual stable evaluations at the lifted input. -/
def LinkData {D : Tests.{u,v}} (cI : ∀ G, Dist D →ₗ[ℂ] Dist (A G)) (δ : Dist D)
    {L : ι → Type x} [∀ G, PartialOrder (L G)] [∀ G, OrderBot (L G)] [∀ G, OrderTop (L G)]
    [∀ G, Fintype (L G)] {Y : ∀ G, L G → Type t}
    [∀ G l, AddCommGroup (Y G l)] [∀ G l, Module ℂ (Y G l)]
    (P : ∀ G l, Module.Dual ℂ (Y G l)) (θ : ∀ G l, (A G).Q →ₗ[ℂ] Y G l) : Prop :=
  ∀ G f, ∃ (V : L G → Type z) (_ : ∀ l, AddCommGroup (V l)) (_ : ∀ l, Module ℂ (V l))
      (Q : ∀ l, Module.Dual ℂ (V l)) (θE : ∀ l, V l)
      (R : LinkExpansion.{x,r,z,p,q} (S.fullWeight G) V),
    Nonempty (Principal.{u,v,x,z,q} (principalIntegral S cI G δ f) Q θE) ∧
    R.Assembles θE ∧ (∀ l v, Q l v = R.lower l v) ∧
    (∀ l, R.term none l = P G l (θ G l f)) ∧
    ∀ s : S.Proper G, ∃ e : L (S.child G s) ≃
        {l // R.D.leviElliptic l (R.D.project l (some s))},
      ∀ i, P (S.child G s) i (θ (S.child G s) i (S.lift (S.child G s) (S.transfer G s f))) =
        R.term (some s) (e i).val

/-- MW VIII.4.1(ii), including the reduction to a single surviving Levi used in
VIII.4.2(1). No link formula is assumed at any ambient group. -/
def StableLinkStatement : Prop :=
  LinkStatement.{u,v,x,z} →
  ∀ {ι : Type w} {A B : ι → Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{u,v,w,r,k} A B W)
    {D : Tests.{u,v}} (cI : ∀ G, Dist D →ₗ[ℂ] Dist (A G)) (δ : Dist D)
    {L : ι → Type x} [∀ G, PartialOrder (L G)] [∀ G, OrderBot (L G)] [∀ G, OrderTop (L G)]
    [∀ G, Fintype (L G)] {Y : ∀ G, L G → Type t}
    [∀ G l, AddCommGroup (Y G l)] [∀ G l, Module ℂ (Y G l)]
    (P : ∀ G l, Module.Dual ℂ (Y G l)) (θ : ∀ G l, (A G).Q →ₗ[ℂ] Y G l),
    LinkData.{u,v,w,r,k,x,z,p,q,t} S cI δ P θ →
    S.LinkFormula (fun H => cI H δ) P θ ∧
    ∀ G f, (∀ l, l ≠ ⊥ → θ G l f = 0) →
      S.stableIntegral (fun H => cI H δ) G f = P G ⊥ (θ G ⊥ f)

end Langlands.Stabilization.Local.StableSystem
