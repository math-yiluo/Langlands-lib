import Langlands.Stabilization.Local.EndoscopicIntegral
import Langlands.Stabilization.Local.EndoscopicQuotient
import Langlands.Stabilization.Local.Weighted.LeviRegrouping

/-! # The endoscopic link with ordinary weighted integrals, MW VIII.4.1(i) -/

noncomputable section
open Classical Finset

namespace Langlands.Stabilization.Local
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm CompactSystem Weighted

universe u v w r k x y z p q j

/-- The two parameter sums for fixed stable distribution and test function.
`T` includes all contributing ambient parameters, `U l` the parameters at `l`.
`η l b t` is the stable compact theta at the transferred test function for
`t` over `b`. Its values outside this fibre are unused. -/
structure LinkExpansion {L : Type x} {T : Type y} (a : T → ℂ) (V : L → Type z)
    [∀ l, AddCommGroup (V l)] [∀ l, Module ℂ (V l)] where
  U : L → Type p
  [finite : ∀ l, Fintype (U l)]
  D : LeviProjection L T U
  m : ℕ
  index_ne : ∀ l b, D.leviElliptic l b → D.leviIndex l b ≠ 0
  weight : ∀ t, a t = endoscopicFactor (D.ambientElliptic t) m (D.ambientIndex t)
  Y : ∀ l, U l → Type q
  [add : ∀ l b, AddCommGroup (Y l b)]
  [modC : ∀ l b, Module ℂ (Y l b)]
  transfer : ∀ l b, V l →ₗ[ℂ] Y l b
  S : ∀ l b, Y l b →ₗ[ℂ] ℂ
  η : ∀ l b, T → Y l b

attribute [instance] LinkExpansion.finite LinkExpansion.add LinkExpansion.modC

namespace LinkExpansion
variable {L : Type x} {T : Type y} {a : T → ℂ} {V : L → Type z}
    [∀ l, AddCommGroup (V l)] [∀ l, Module ℂ (V l)] (R : LinkExpansion.{x,y,z,p,q} a V)

/-- The transfer of the assembled theta equals the first map at each elliptic datum. -/
def Assembles [Fintype T] (θ : ∀ l, V l) : Prop :=
  ∀ l b, R.D.leviElliptic l b → R.transfer l b (θ l) =
    ∑ t with R.D.project l t = b,
      endoscopicFactor (R.D.ambientElliptic t) (R.D.leviIndex l b) (R.D.ambientIndex t) • R.η l b t

/-- The ordinary endoscopic distribution at an intermediate Levi. -/
def lower (l : L) (v : V l) : ℂ :=
  R.D.lower R.m l fun b => R.S l b (R.transfer l b v)

/-- The contribution at `l` for a fixed ambient parameter, zero when the
projected datum is nonelliptic. -/
def term (t : T) (l : L) : ℂ :=
  let b := R.D.project l t
  if R.D.leviElliptic l b then R.S l b (R.η l b t) else 0

/-- Regrouping for all Levis, including the maximal one. -/
def RegroupStatement : Prop :=
  ∀ {L : Type x} [Fintype L] {T : Type y} [Fintype T] {a : T → ℂ} {V : L → Type z}
    [∀ l, AddCommGroup (V l)] [∀ l, Module ℂ (V l)] (R : LinkExpansion.{x,y,z,p,q} a V)
    (θ : ∀ l, V l), R.Assembles θ → ∑ t, a t * ∑ l, R.term t l = ∑ l, R.lower l (θ l)

/-- The principal case at one input. `P` is identified with the ordinary
weighted forms. At the bottom it factors through stable projection. -/
structure Principal {L : Type x} [PartialOrder L] [OrderBot L] [OrderTop L] [Fintype L]
    {V : L → Type z} [∀ l, AddCommGroup (V l)] [∀ l, Module ℂ (V l)]
    (c : ℂ) (P : ∀ l, Module.Dual ℂ (V l)) (θE : ∀ l, V l) where
  A : L → Tests.{u,v}
  C : CompactSystem A
  J : ∀ l, (A l).Test →ₗ[ℂ] ℂ
  cI : Row A ℂ
  compact : C.Recursion J cI
  φ : ∀ l G, (A G).Test →ₗ[ℂ] V l
  off : ∀ l G, ¬ l ≤ G → φ l G = 0
  θ : ∀ l, Row A (V l)
  theta : ∀ l, C.Recursion (φ l) (θ l)
  invariant : ∀ G f, J G f = ∑ l ∈ univ.filter (· ≤ G), P l (φ l G f)
  f : (A ⊤).Q
  identity : c = cI ⊤ f
  above : ∀ l, l ≠ ⊥ → θE l = θ l ⊤ f
  stable : ∃ (Y : Type q) (_ : AddCommGroup Y) (_ : Module ℂ Y)
    (π : V ⊥ →ₗ[ℂ] Y) (d : Module.Dual ℂ Y), P ⊥ = d.comp π ∧ π (θE ⊥) = π (θ ⊥ ⊤ f)

/-- The complementary case. The stable links at the smaller ambient groups
are given in the indexing by their split components. -/
def Transferred {L : Type x} [Fintype L] {V : L → Type z}
    [∀ l, AddCommGroup (V l)] [∀ l, Module ℂ (V l)] {B D : Tests.{u,v}}
    {W : Type k} [Group W] [TopologicalSpace W]
    (I : Dist D →ₗ[ℂ] Dist B) (δ : Dist D) (f : B.Q)
    (P : ∀ l, Module.Dual ℂ (V l)) (θE : ∀ l, V l) : Prop :=
  ∃ (ι : Type w) (A H : ι → Tests.{u,v}) (S : StableSystem.{u,v,w,r,k} A H W)
    (cI : ∀ G, Dist D →ₗ[ℂ] Dist (A G)) (F : EndoscopicFamily.{u,v,w,k,y} B H W)
    (R : LinkExpansion.{x,y,z,p,q} F.coeff V),
    I = F.compactIntegral S cI ∧ R.Assembles θE ∧ (∀ l v, P l v = R.lower l v) ∧
    ∀ t, S.stable (fun G => cI G δ) (F.groupAt t) (F.transfer t f) = ∑ l, R.term t l

/-- MW VIII.4.1(i) on the transfer span, from VIII.1.9(3), with separate
principal and nonprincipal data for each single transfer. -/
def TransferLinkStatement : Prop :=
  ∀ {L : Type x} [PartialOrder L] [OrderBot L] [OrderTop L] [Fintype L]
    {V : L → Type z} [∀ l, AddCommGroup (V l)] [∀ l, Module ℂ (V l)]
    {A B : Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
    {ι : Type j} [Fintype ι] (E : ι → WeightedTransfer A W)
    (U : ∀ i, Submodule ℂ (Dist (E i).target)) (I : ∀ i, Dist (E i).target →ₗ[ℂ] Dist B)
    (G : Dist A →ₗ[ℂ] Dist B), Computes E U I G →
  ∀ (f : B.Q) (P : ∀ l, Dist A →ₗ[ℂ] Module.Dual ℂ (V l)) (θE : ∀ l, V l),
    (∀ i, ∀ δ ∈ U i, let Q := fun l => P l ((E i).transfer.dualMap δ)
      Nonempty (Principal.{u,v,x,z,q} (I i δ f) Q θE) ∨
      Transferred.{u,v,w,r,k,x,y,z,p,q} (W := W) (I i) δ f Q θE) →
    ∀ γ ∈ LinearMap.range (leviTransferSum E U), G γ f = ∑ l, P l γ (θE l)

def EndoscopicLinkStatement : Prop :=
  RegroupStatement.{x,y,z,p,q} ∧
    (LinkStatement.{u,v,x,z} → TransferLinkStatement.{u,v,w,r,k,x,y,z,p,q,j})

end LinkExpansion
end Langlands.Stabilization.Local
