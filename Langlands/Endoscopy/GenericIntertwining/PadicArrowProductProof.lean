import Langlands.Endoscopy.GenericIntertwining.PadicArrowProduct
import Langlands.Endoscopy.GenericIntertwining.PadicMatrixPathsProof
import Langlands.Endoscopy.GenericIntertwining.RelativeInversionsProof

/-! # Applying the matrix product with the translated Weil–Deligne pairs -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.CommonClosureSpectral
open Langlands.LocalFactor.CommonClosureWeilDeligne
open ClassicalTits LiftScalar ClassicalWeight ClassicalFold ClassicalPinned PadicLift
open CoTempered.WeylInversions (move)
open PadicClassical (arrow)
open scoped Classical

universe u v a l g d

namespace ClassicalFold.Form

open EvenOrthogonal (Cuts StandardFlag)

theorem splitBC (b : SplitBC.Family) {n : ℕ} (c : Cuts n) : Form (BC.level b c) :=
  Or.inl Signed.act_identity

theorem unitary (b : SplitBC.Family) {n : ℕ} (c : Cuts n) : Form (Unitary.level b c) :=
  Or.inr (Or.inr ⟨rfl, fun _ _ => rfl⟩)

variable {B : Type l} [Field B] {K : Type g} [Field K]
    [Algebra B K] {m : ℕ} {δ : Bˣ}

theorem even (f : StandardFlag m δ) (r : K) : Form (Even.level f r) := by
  by_cases h : IsSquare δ.val
  · left
    simp only [Even.level, ite_eq_left h, Signed.act_identity, implies_true]
  · refine Or.inr (Or.inl ⟨rfl, fun x i => ?_⟩)
    simp [Even.level, h, Signed.act, swapLast]

theorem evenFull (f : StandardFlag m δ) (r : K) : Form (Even.fullLevel f r) :=
  even f r

end ClassicalFold.Form

/-- Compute the three multipliers without retaining the choice of paths. -/
theorem PadicClassical.Parameter.arrows {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {E : Extension F} {ψ : AdditiveCharacter F E} (C : PadicClassical.Constants.{u,v} F E ψ)
    {k : Kind} {n : ℕ} {L M N : Levi k n} {a b : Signed n} (ha : L.Relative M a)
    (hL : L.Standard) (hM : M.Standard) (hf : Form L) (hg : Form M)
    {P : Path (Weight n)} {x : L.splitCenter} {c : Weight n → L.splitCenter}
    {A R : Path (Lattice n)} (hP : ClassicalWeight.Realizes L M N a b P x c)
    (hR : ClassicalFold.Realizes L M N a b A R) (J : PadicClassical.Parameter.{u,v} ψ C.w L P)
    (S : PadicClassical.Splitting F E ψ) (pair : Weight n → Pair.{u,v} F E)
    (hc : ∀ β, (pair β).toFiniteRepresentation.IsContinuous) (he : J.splitting = S)
    (hp : J.pair = pair) :
    let B := J.factors R C.e C.ε C.system C.μ C.Φ
    B.first = arrow C L M S pair hc a ∧
    B.second = arrow C M N S (pair ∘ move a.inverse) (fun β => hc (move a.inverse β)) b ∧
    B.direct = arrow C L N S pair hc (b.comp a) := by
  subst S pair
  intro B
  obtain ⟨h₁,h₂,h₃,hs⟩ := relativeInversions L M N a b ha B x c A hP hR
  refine ⟨h₁, h₂.trans ?_, h₃⟩
  unfold arrow RelativeInversions.multiplier
  refine congrArg₂ (· * ·) (congrArg Inv.inv (Finset.prod_congr rfl ?_)) rfl
  intro z hz
  change ((J.splitting.root C.μ (shape L (a.inverse.act z))).toRank C.e C.ε C.system C.μ).factor = _
  rw [hs hL hM hf hg z (Finset.mem_filter.mp hz).1]

set_option maxHeartbeats 1000000 in
theorem padicArrowProduct : PadicArrowProductStatement.{u,v,a,l,g,d} := by
  intro p _ F E ψ C k n K _ _ G _ _ _ _ U L M N D D' D'' hprod hL hM hN hf hg
    a b ua ub ha hb S hS m φ hφ ρ ξ τ hY hs pair hc r s t hr hsr ht pr V _ _ π hir ho
    Rπ Rπ' hmul hconj
  obtain ⟨Q,hQ,⟨Y⟩⟩ := hY
  obtain ⟨_,_,paths⟩ := (padicMatrixPaths L hL).2 Q hQ C.w S hS φ hφ ρ ξ τ Y
  obtain ⟨P,x,c,A,R,Mo,J,hP,hR,_,_,_,hp,hd,he,htor⟩ := paths M N hM hN a b ha hb
  have hh := hprod hf a b ua ub ha hb P x c A R hP hR S hS φ hφ ρ ξ τ Mo hs J hp hd he htor
    r s t hr hsr ht pr π hir ho Rπ Rπ' hmul hconj
  obtain ⟨h₁,h₂,h₃⟩ := J.arrows C ha hL hM hf hg hP hR S pair hc he hp
  rw [← h₁, ← h₂, ← h₃]
  exact hh

end Langlands.Endoscopy.GenericIntertwining
