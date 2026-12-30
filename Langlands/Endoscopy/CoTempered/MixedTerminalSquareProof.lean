import Langlands.Endoscopy.TwistedGL.StandardEndomorphismProof
import Langlands.Representation.Classification.LanglandsDatumRealization
import Langlands.Representation.NormalizedIntertwining.SpehBlockImage
import Langlands.Endoscopy.CoTempered.MixedTerminalSquare

/-! # The square of a terminal sign between Arthur rows -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart

universe u l uc
set_option maxHeartbeats 1800000

namespace MixedOperators
open _root_.CategoryTheory

/-- Scalar endomorphisms pass along an equivalence of representations. -/
private theorem scalar_of_equiv {G : Type*} [Group G] {V W : Type*} [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V}
    {π : Representation ℂ G W} (e : ρ.Equiv π)
    (h : ∀ f : π.IntertwiningMap π, ∃! a : ℂ, ∀ x, f x = a • x)
    (f : ρ.IntertwiningMap ρ) : ∃ a : ℂ, ∀ x, f x = a • x := by
  obtain ⟨a, ha, -⟩ := h (e.toIntertwiningMap.comp (f.comp e.symm.toIntertwiningMap))
  refine ⟨a, fun x => ?_⟩
  apply e.injective
  have h' : e (f (e.symm (e x))) = a • e x := ha (e x)
  rw [Representation.Equiv.symm_apply_apply] at h'
  rw [map_smul]
  exact h'

section Normalized
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1} {ψ : AdditiveCharacter F E}
    {n : ℕ} {A : MixedSign.Space.{u,max u l} F E n} {act : A ≃ₗ[ℂ] A}

/-- Arthur's operator on the standard module fixes a nonzero Whittaker functional.
Its square is a scalar endomorphism, so it acts by the identity. -/
theorem ArthurNormalized.op_involutive (r : ArthurNormalized.{u,l} σ hσ ψ A act)
    (hn : 0 < n) : Function.Involutive r.op.op := by
  let := (fieldData F E).topology
  let M := standardModule r.shape r.blocks r.exponents
  let d₀ : (fieldData F E).TemperedLanglandsDatum.{l,u} n :=
    ⟨r.shape, r.blocks, r.irreducible, r.tempered, r.exponents, r.decreasing⟩
  let d := d₀.universeLift.{u,l,u}
  have h₀ : d₀.standardModule = M :=
    NormalizedIntertwining.twistedProductInduced_eq_induced_real (fieldData F E)
      r.shape r.blocks r.exponents
  let i : M ≅ d.standardModule :=
    eqToIso h₀.symm ≪≫ SmoothRep.mkIso (d₀.universeLiftStandardModuleEquiv.{u,l,u})
  let f : M.representation.IntertwiningMap M.representation :=
    ⟨r.op.op.toLinearMap.comp r.op.op.toLinearMap, fun g => by
      ext x
      change r.op.op (r.op.op (M.representation g x)) =
        M.representation g (r.op.op (r.op.op x))
      rw [r.op.intertwine, r.op.intertwine]
      rw [show (glTwist σ n hσ) ((glTwist σ n hσ) g) = g from glTwist_involutive σ n hσ g]⟩
  obtain ⟨a, hf⟩ := scalar_of_equiv (SmoothRep.equivOfIso i)
    (TwistedGL.StandardEndomorphism.scalar_standardModule.{u,l} (fieldData F E) hn d) f
  replace hf : ∀ x, r.op.op (r.op.op x) = a • x := hf
  obtain ⟨x, hx⟩ : ∃ x, r.functional.val x ≠ 0 := by
    by_contra! he
    exact r.op.nonzero (Subtype.ext (LinearMap.ext he))
  have h1 : a = 1 := by
    apply mul_right_cancel₀ hx
    rw [one_mul, ← smul_eq_mul, ← map_smul, ← hf, r.op.normalized, r.op.normalized]
  intro y
  rw [hf, h1, one_smul]

/-- An operator in Arthur's normalization is an involution. -/
theorem ArthurNormalized.involutive (r : ArthurNormalized.{u,l} σ hσ ψ A act) (hn : 0 < n) :
    Function.Involutive act := by
  let := (fieldData F E).topology
  intro y
  obtain ⟨f, rfl⟩ := r.standard.2.1 y
  rw [r.induces, r.induces, r.op_involutive hn]

end Normalized

section Terminal
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}

/-- A terminal sign between irreducible representations whose operators are involutions
squares to one. In terminal degree the signed operator induces the target action
scaled by the sign and the degree factor. -/
theorem TerminalSign.sq_eq_one {N : ℕ} (hc : letI := (fieldData F E).topology; Continuous σ)
    (rep : MixedSign.Space.{u, max u l} F E N)
    (finite : letI := (fieldData F E).topology; rep.HasFiniteLength) (action : rep ≃ₗ[ℂ] rep)
    (twists : letI := (fieldData F E).topology
      ∀ g v, action (rep.representation g v) = rep.representation (glTwist σ N hσ g) (action v))
    (hirr : letI := (fieldData F E).topology; rep.representation.IsIrreducible)
    (hinv : Function.Involutive action)
    (tgt : MixedSign.Space.{u, max u l} F E N) (A : tgt ≃ₗ[ℂ] tgt)
    (htw : letI := (fieldData F E).topology
      ∀ g v, A (tgt.representation g v) = tgt.representation (glTwist σ N hσ g) (A v))
    (htirr : letI := (fieldData F E).topology; tgt.representation.IsIrreducible)
    (htinv : Function.Involutive A) {β : ℂ}
    (hT : TerminalSign (sourceComplex σ hσ hc rep finite action twists) tgt A β) :
    β ^ 2 = 1 := by
  let := (fieldData F E).topology
  obtain ⟨B, t, hs, v, hv, hdet⟩ := hT
  let Z := sourceComplex σ hσ hc rep finite action twists
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hv rfl
  have hq := Z.resolves_comp B hs hirr htirr t ht0
  have hall := Z.traceDiagram.op_signed (B.length - 1) htirr _ hq Z.θ A.toLinearMap
    (Z.equivariant _) htw β ⟨v, hv, hdet⟩
  have hop : Z.traceDiagram.op (B.length - 1) (Z.traceDiagram.op (B.length - 1) v) = v :=
    (Z.laws _ v).2.2.2 hinv
  have hA2 : ∀ y, A (A y) = y := htinv
  have twice := hall (Z.traceDiagram.op (B.length - 1) v)
  rw [hop, hdet] at twice
  simp only [map_smul, LinearEquiv.coe_coe, hA2, smul_smul] at twice
  have hsquare : ((-1 : ℂ) ^ (B.length - 1) * β) ^ 2 = 1 := by
    apply (smul_left_inj hv).mp
    rw [one_smul, sq]
    exact twice.symm
  rw [mul_pow, ← pow_mul, mul_comm (B.length - 1), pow_mul, neg_one_sq, one_pow,
    one_mul] at hsquare
  exact hsquare

/-- The terminal sign of the actual Aubert complex of an Arthur row on another Arthur row
squares to one. -/
theorem ArthurRow.terminalSign_sq {hc : letI := (fieldData F E).topology; Continuous σ}
    {ψW : AdditiveCharacter F E}
    {c : Correspondence.FullMap.{u,uc,max u l} (E.asPadicField (p := p))}
    {m : ℕ} {d : Fin m → ℕ} {X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}
    {X' : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}
    (src : ArthurRow.{u,uc,l} σ hσ ψW c X) (tgt : ArthurRow.{u,uc,l} σ hσ ψW c X') {β : ℂ}
    (hT : TerminalSign (sourceComplex σ hσ hc src.rep src.finite src.action src.twists)
      tgt.rep tgt.action β) : β ^ 2 = 1 :=
  TerminalSign.sq_eq_one hc src.rep src.finite src.action src.twists src.irreducible
    (src.normalized.involutive src.pos) tgt.rep tgt.action tgt.twists tgt.irreducible
    (tgt.normalized.involutive tgt.pos) hT

end Terminal

end MixedOperators

/-- The terminal sign between Arthur rows squares to one by involutivity of the
source and target actions. -/
theorem terminalSquare : TerminalSquareStatement.{u,l,uc} := by
  intro p _ F E σ hσ hc ψW c m d X X' src tgt β hT
  exact MixedOperators.ArthurRow.terminalSign_sq src tgt hT

end Langlands.Endoscopy.CoTempered
