import Langlands.Endoscopy.Tempered.SignedOuterDataStatement
import Langlands.Endoscopy.Tempered.SignedOuterNormalizationProof
import Langlands.Endoscopy.Tempered.InducedWhittakerProof

/-! # The outer packet data of the signed table

Genericity of a full induction is genericity of its inducing representation
for the product datum, in both branches of `InducedWhittaker.Branch`. A
nonzero inducing functional on each generic class feeds the exceptional
normalization, and the Whittaker count supplies the total dimension.
-/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open Induction GenericIntertwining Whittaker InducedWhittaker FiniteLocal
open scoped Classical

universe u v w i g r o a

namespace InducedWhittaker

/-- For a parabolic inside an open subgroup of index two whose involutive
coset representative preserves `(U, χ)`, the induction to the full group is
`(U, χ)`-generic exactly when the component space of the induction to the
subgroup is nonzero. -/
private theorem pieceGeneric {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (P : Subgroup G) (H : OpenSubgroup G) (ε : G)
    (hp : P ≤ H.toSubgroup) (hout : ε ∉ H) (hsq : ε * ε = 1)
    (hcov : ∀ x : G, x ∈ H ∨ ∃ h : H, x = ε * h)
    {U : Subgroup G} {χ : U →* ℂˣ} (hu : U ≤ H.toSubgroup) (hχ : Outer.Preserves ε U χ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ P V) :
    Nontrivial (functionals U χ (smoothInduced P σ)) ↔
      Nontrivial (componentSpace hu χ (smoothInduced (P.comap H.toSubgroup.subtype)
        (openSubgroupInducingRepresentation P H σ))) := by
  obtain ⟨j, _, hj⟩ := twoPieceInduction P H ε hp hout hsq hcov σ
  have piece : ConjugatePieces H.toSubgroup ε (smoothInduced P σ) _ j :=
    ⟨hj.1.injective, hj.2.surjective⟩
  exact Component.generic_iff hu hχ piece hsq

set_option maxHeartbeats 3500000 in
/-- Genericity is unchanged by induction in either branch: the induction of
a residual occurrence is `(U, χ)`-generic exactly when its inducing
representation is generic for the product datum. -/
theorem Branch.generic_iff {X : TablePlace.{u,v,w,i,g,r,o,a}}
    [NonarchimedeanGroup (X.B.group X.x).X] [NonarchimedeanGroup X.H]
    {U : Subgroup (X.B.group X.x).X} {χ : U →* ℂˣ}
    {A : Subgroup (linearGroup X)} {α : A →* ℂˣ}
    {B : Subgroup (X.B.group X.p.residual).X} {β : B →* ℂˣ}
    (h : Branch X U χ A α B β) (c : X.p.Class) :
    Nontrivial (functionals U χ (X.R.ind X.p c)) ↔
      Nontrivial (functionals (A.prod B) (character α β) (X.R.linear.inducing X.p c)) := by
  obtain ⟨_, b, rfl⟩ := c
  rcases h with ⟨_, cells, hs, _⟩ | ⟨hP, ε, hU, hout, hsq, hcov, hε, cells, hs, _⟩
  · exact (heredity (G := (X.B.group X.x).X) (M := X.R.linear.Levi X.p)
      (P := X.parabolic) (q := (model X).project) (δ := (model X).half)
      (U := U) (χ := χ) (N := A.prod B) (ψ := character α β) cells (X.inducingAt b)
      (hs b)).some.toEquiv.nontrivial_congr
  · let : LocallyCompactSpace X.H := (X.B.group X.x).identity.isOpen.locallyCompactSpace
    have h₁ := pieceGeneric X.parabolic (X.B.group X.x).identity ε hP hout hsq hcov
      hU hε (X.twistAt b)
    have h₂ := (heredity (G := X.H) (M := X.R.linear.Levi X.p)
      (P := intersection X) (q := project X) (δ := half X) (U := U.subgroupOf X.H)
      (χ := χ.comp (Subgroup.subgroupOfEquivOfLe hU).toMonoidHom) (N := A.prod B)
      (ψ := character α β) cells (X.inducingAt b) (hs b)).some.toEquiv.nontrivial_congr
    exact h₁.trans h₂

end InducedWhittaker

set_option maxHeartbeats 3000000 in
/-- The Whittaker count bounds each induction and gives the total dimension;
the exceptional normalization, applied to a nonzero inducing functional on
each generic class, gives the self-map equation for all functionals. -/
theorem signedOuterData : SignedOuterDataStatement.{u,v,w,i,g,r,o,a} := by
  intro X _ _ δ U χ s kind outside split hδ hsq hu hp det unique A α B β hl hr branch
    R p z Y F ht temp ha ecr lifts inv ε₀ prod D pair N ψ hg L hline hfix axis eqn
  have hdim := inducedWhittaker X U χ A α B β hl hr branch
  refine ⟨kind, outside, split, δ, U, χ, hδ, hsq, det, unique, ?_, hdim.2⟩
  refine signedOuterNormalization X δ U χ hδ hsq hu hp hdim.1 Y F ht temp ha ecr lifts inv ε₀
    prod pair N ψ B β hg hline hfix (A.prod B) (character α β) ?_ ?_ ?_
  · intro j n
    obtain ⟨a, ea, ha⟩ := axis j n
    refine ⟨(A.prodEquiv B).symm (a, 1), Prod.ext ea rfl, ?_⟩
    change α a * β 1 = _
    rw [map_one, mul_one, ha]
  · intro b
    refine ⟨(A.prodEquiv B).symm (1, b), rfl, ?_⟩
    change α 1 * β b = _
    rw [map_one, one_mul]
  · intro c h
    have := (Branch.generic_iff branch c).mp h
    obtain ⟨ω, hω⟩ := exists_ne (0 : functionals (A.prod B) (character α β) (R.linear.inducing p c))
    have hn : ω.val ≠ 0 := fun e => hω (Subtype.ext e)
    obtain ⟨Z, u, he, hd⟩ := eqn c ω hn
    exact ⟨Z, u, ω, hn, he, hd⟩

end Langlands.Endoscopy.Tempered
