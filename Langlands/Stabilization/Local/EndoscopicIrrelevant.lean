import Langlands.Stabilization.Local.EndoscopicDescent

/-! # Auxiliary constant terms at nonrelevant Levis, MW VIII.3.3 (ii) -/

noncomputable section
open Classical Finset

namespace Langlands.Stabilization.Local.EndoscopicFamily
open Endoscopy.SimultaneousTransfer CompactSystem StableSystem

universe u v w r t k l p z m n h j

/-- A packet of equivalent data, lifted with equal multiplicities to pairs
of representatives as in II.1.14 (22). The ratios of the gluing functions
transform under translation by a nontrivial scalar near the support. -/
structure CharacterPacket {I : Type*} (A : Finset I) (f : I → ℂ) where
  Z : Type n
  [finite : Fintype Z]
  index : Z → I
  mem : ∀ z, index z ∈ A
  mult : ℕ
  pos : mult ≠ 0
  uniform : ∀ i ∈ A, (univ.filter fun z => index z = i).card = mult
  Ω : Type u
  region : Set Ω
  δ : (Ω → ℂ) →ₗ[ℂ] ℂ
  supported : ∀ x, (∀ r ∈ region, x r = 0) → δ x = 0
  value : Ω → ℂ
  ratio : Z → Ω → ℂ
  transition : ∀ z, f (index z) = δ (fun r => ratio z r * value r)
  translate : ∀ r ∈ region, ∃ (σ : Equiv.Perm Z) (a : ℂ), a ≠ 1 ∧
    ∀ z, ratio (σ z) r = a * ratio z r

attribute [instance] CharacterPacket.finite

/-- Group the descended terms into cosets with constant coefficient,
allowing also blocks where every contribution has a zero factor. -/
def Packets {I : Type l} [Fintype I] (a f : I → ℂ) : Prop :=
  ∃ π : I → I, ∀ i,
    let A := univ.filter fun j => π j = i
    (∀ j ∈ A, a j = 0 ∨ f j = 0) ∨
      (∃ c, ∀ j ∈ A, a j = c) ∧ Nonempty (CharacterPacket.{u,n,l} A f)

variable {ι : Type w} {A B : ι → Tests.{u,v}} {X : Tests.{u,v}}
    {W : Type k} [Group W] [TopologicalSpace W]
    (F : EndoscopicFamily.{u,v,w,k,l} X B W) (S : StableSystem.{u,v,w,r,k} A B W)
    {V : Type t} [AddCommGroup V] [Module ℂ V] (base : Row A V)
    (E : Type z) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type n) [Group H]

/-- Ordinary descent in the auxiliary systems and the character comparison
for a distribution with the obstruction of II.1.14 (7) or (8). -/
def Obstruction (δ : V →ₗ[ℂ] ℂ) : Prop :=
  ∃ (κ : Type m) (_ : Fintype κ) (C D : κ → Tests.{u,v})
    (T : StableSystem.{u,v,m,h,k} C D W) (P : Coordinates ι κ E H)
    (lower : Row C ℂ) (c : ∀ G K, (A G).Q →ₗ[ℂ] (C K).Q),
    P.Reindex S T c ∧ (∀ G s K, P.left S G (some s, K) ≠ 0 → T.Descends lower K) ∧
    (∀ G x, δ (base G x) = ∑ K, P.d G K • lower K (c G K x)) ∧
    ∀ x, Packets.{u,max l m,n} (fun a : F.Param × κ => F.coeff a.1 * P.e (F.groupAt a.1) a.2)
      (fun a => T.subtract lower a.2 (F.restricted S c a x))

/-- Nonrelevant descent tested by a separating family, with reduction of
induced distributions to smaller supporting Levis. -/
def EndoscopicIrrelevantStatement : Prop :=
  ∀ {ι : Type w} {A B : ι → Tests.{u,v}} {X : Tests.{u,v}}
    {W : Type k} [Group W] [TopologicalSpace W]
    (F : EndoscopicFamily.{u,v,w,k,l} X B W) (S : StableSystem.{u,v,w,r,k} A B W)
    {V : Type t} [AddCommGroup V] [Module ℂ V] (base : Row A V)
    (E : Type z) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type n) [Group H] {U : Type p} [AddCommGroup U] [Module ℂ U] (p : V →ₗ[ℂ] U)
    (Δ : Type j) (dim : Δ → ℕ) (δ : Δ → V →ₗ[ℂ] ℂ),
    (∀ y, (∀ i, δ i y = 0) → p y = 0) →
    (∀ i, Obstruction.{u,v,w,r,t,k,l,z,m,n,h} F S base E H (δ i) ∨
      δ i ∈ Submodule.span ℂ (δ '' {j | dim j < dim i})) →
    ∀ x, p (F.theta S base x) = 0

end Langlands.Stabilization.Local.EndoscopicFamily
