import Langlands.Endoscopy.Tempered.OrdinaryLineStatement
import Langlands.Endoscopy.Tempered.OuterJacquetTest
import Langlands.Endoscopy.Tempered.SignedBlockLines
import Langlands.Endoscopy.Tempered.InducedWhittakerProof

/-! # The ordinary equation from heredity and the pinned comparison on a line -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open GenericIntertwining Whittaker InducedWhittaker Induction FiniteLocal
open scoped Classical

universe u v w i g r o a j t q f k l

/-- Recasting a section does not change its underlying function, so the
`(U, χ)`-functionals on the two inductions of a generic model agree. -/
def modelFunctionals {G M : Type g} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] [Group M] [TopologicalSpace M]
    {V : Type r} [AddCommGroup V] [Module ℂ V] {A : ParabolicModel G M}
    (Z : A.GenericModel) (U : Subgroup G) (χ : U →* ℂˣ) (π : Representation ℂ M V) :
    functionals U χ (Z.D.ind (Z.rep π)) ≃ₗ[ℂ] functionals U χ (A.ind π) :=
  LinearEquiv.ofLinearMap (functionalsComap (Z.toD (Z.rep_levi π)))
    (functionalsComap (Z.fromD (Z.rep_levi π))) (by ext; rfl) (by ext; rfl)

namespace RegularLine
private theorem finiteTwo {W : Type*} [AddCommGroup W] [Module ℂ W]
    (h : Module.finrank ℂ W = 2) : FiniteDimensional ℂ W :=
  Module.finite_of_finrank_eq_succ h

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [SecondCountableTopology G]
    {V : Type r} [AddCommGroup V] [Module ℂ V]
    {m : ℕ} {σ : SignedPermutation m} {H U : Subgroup G} {χ : U →* ℂˣ}
    {D : Parabolic G} {w : Lift D D} {τ : Representation ℂ D.M V}
    {T : (D.ind τ).IntertwiningMap (D.ind (w.act τ))} {ω : Module.Dual ℂ V}

/-- The pinned comparison supplies the Whittaker equation on the actual
operator at zero, and the continued integrals on both sides. -/
theorem values (h : RegularLine.{g,r,l} σ H U χ D w τ T ω) :
    IsSmooth (τ.comp D.split.projection) ∧ IsClosed (D.P : Set G) ∧
    ∃ (C : JacquetCell U) (Λ : functionals U χ (D.ind τ))
      (Λw : functionals U χ (D.ind (w.act τ))),
      C.long ∈ H ∧ IsClosed (C.domain : Set G) ∧
      Topology.IsOpenEmbedding (fun b : D.P × C.domain => (b.1 : G) * C.long⁻¹ * (b.2 : G)) ∧
      IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain) ∧
      JacquetValue C χ D τ ω Λ ∧ JacquetValue C χ D (w.act τ) ω Λw ∧
      w.WhittakerEquation τ T Λ Λw := by
  obtain ⟨hs, hp, p, hprime, F, E, x, d, roots, A, s, π, J, R, y, ha, hx, hn, he, hmem,
    hc, hr, hU, hχ, hω, hτ, hT, hl, hH, hd, ho, hk, ht⟩ := h
  subst U ω τ
  obtain rfl := eq_of_heq hχ
  obtain rfl := eq_of_heq hT
  exact ⟨hs, hp, y.cell, y.Ω 0, y.Ωw 0, hH, hd, ho, hk,
    ⟨y.K, π, y.Ω, y.S, y.A, hl, y.source, rfl, HEq.rfl⟩, ht,
    hc.whittaker ha hx hn he y hmem hr⟩

/-- With a nonzero inducing functional and one of the two rank
alternatives, the line data give `TableEquationData`. -/
theorem table [BorelSpace G] (h : RegularLine.{g,r,l} σ H U χ D w τ T ω) (hw : ω ≠ 0)
    (rank : Module.finrank ℂ (functionals U χ (D.ind τ)) = 1 ∨
      (Module.finrank ℂ (functionals U χ (D.ind τ)) = 2 ∧ U ≤ H ∧ D.P ≤ H ∧
        ∃ δ : G, δ ∉ H ∧ δ ^ 2 = 1 ∧ Outer.Preserves δ U χ)) :
    TableEquationData U χ D w τ T ω := by
  obtain ⟨hs,hp,C,Λ,Λw,hl,hd,ho,hk,hΛ,hΛw,he⟩ := h.values
  refine ⟨hs,hp,C,Λ,Λw,hd,ho,hk,hΛ,hΛw,he,?_⟩
  rcases rank with hr | ⟨hr,hu,hp',δ,hout,hsq,hχ⟩
  · exact .inl ⟨hr, JacquetTest.nonzero hΛ hw hs hp hd ho hk⟩
  · exact .inr ⟨finiteTwo hr, hr.le, H, δ, hu, hp', hl, hout, hsq, hχ⟩
end RegularLine

namespace InducedWhittaker

/-- Whittaker functionals on the induction and the Levi are isomorphic
under the open-cell hypotheses. -/
theorem Cells.equiv {G M : Type g} [Group G] [TopologicalSpace G] [Group M]
    [NonarchimedeanGroup G] [LocallyCompactSpace G] [T2Space G]
    {P : Subgroup G} {q : P →* M} {δ : SmoothCharacter ℂ P}
    {U : Subgroup G} {χ : U →* ℂˣ} {N : Subgroup M} {ψ : N →* ℂˣ}
    (cells : Cells P q δ U χ N ψ) {V : Type r} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ M V) (hs : IsSmooth (π.comp q)) :
    Nonempty (functionals U χ (normalizedSmoothInduced P δ (π.comp q)) ≃ₗ[ℂ]
      functionals N ψ π) :=
  heredity cells π hs

private theorem composePair {W : Type*} {Y : Type*} {L : Type*}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup L] [Module ℂ L]
    (d : Nonempty (W ≃ₗ[ℂ] Y × Y)) (e : Nonempty (Y ≃ₗ[ℂ] L)) :
    Nonempty (W ≃ₗ[ℂ] L × L) :=
  ⟨d.some.trans (e.some.prodCongr e.some)⟩

end InducedWhittaker

namespace TablePlace.SignedSource
variable {P : TablePlace.{u,v,w,i,g,r,o,a}} [NonarchimedeanGroup (P.B.group P.x).X]
    [NonarchimedeanGroup P.H] {S : P.SignedSource.{u,v,w,i,g,r,o,a,j,t,q,f,k}}
    {U H : Subgroup (P.B.group P.x).X} {χ : U →* ℂˣ}

set_option maxHeartbeats 3000000 in
/-- The two branches of heredity give one or two copies of the same
space on the inducing representation, regardless of its dimension. -/
theorem OrdinaryCells.equiv (h : S.OrdinaryCells U χ H) (c : P.p.Class) :
    let L := functionals (S.A.prod S.N₀) (character S.α S.ξ) (P.R.linear.inducing P.p c)
    let W := functionals U χ (P.R.ind P.p c)
    Nonempty (W ≃ₗ[ℂ] L) ∨ (Nonempty (W ≃ₗ[ℂ] L × L) ∧ U ≤ H ∧ P.parabolic ≤ H ∧
      ∃ δ : (P.B.group P.x).X, δ ∉ H ∧ δ ^ 2 = 1 ∧ Outer.Preserves δ U χ) := by
  obtain ⟨_, b, rfl⟩ := c
  rcases h with ⟨-,cells,hs⟩ | ⟨rfl,hp,δ,hu,hout,hsq,hcov,hχ,cells,hs⟩
  · exact .inl (Cells.equiv (G := (P.B.group P.x).X) (M := P.R.linear.Levi P.p)
      (P := P.parabolic) (q := (model P).project) (δ := (model P).half)
      (U := U) (χ := χ) (N := S.A.prod S.N₀) (ψ := character S.α S.ξ)
      cells (P.inducingAt b) (hs b))
  · let : LocallyCompactSpace P.H := (P.B.group P.x).identity.isOpen.locallyCompactSpace
    have e := Cells.equiv (G := P.H) (M := P.R.linear.Levi P.p)
      (P := intersection P) (q := project P) (δ := half P) (U := U.subgroupOf P.H)
      (χ := χ.comp (Subgroup.subgroupOfEquivOfLe hu).toMonoidHom)
      (N := S.A.prod S.N₀) (ψ := character S.α S.ξ) cells (P.inducingAt b) (hs b)
    have d := pieces P.parabolic (P.B.group P.x).identity δ hp hout hsq hcov
      hu hχ (P.twistAt b)
    exact .inr ⟨composePair d e, hu, hp, δ, hout, by rw [sq, hsq], hχ⟩

private theorem lineRank {W : Type*} {L : Type*} {Y : Type*}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup L] [Module ℂ L] [AddCommGroup Y] [Module ℂ Y]
    {Q : Prop} (hw : Nontrivial W)
    (h : Nonempty (W ≃ₗ[ℂ] L) ∨ (Nonempty (W ≃ₗ[ℂ] L × L) ∧ Q))
    (e : Nonempty (L ≃ₗ[ℂ] Y)) (hy : Subsingleton Y ∨ Module.finrank ℂ Y = 1) :
    Nontrivial L ∧ (Module.finrank ℂ W = 1 ∨ (Module.finrank ℂ W = 2 ∧ Q)) := by
  have hl : Nontrivial L := by
    rcases h with d | ⟨⟨d⟩, _⟩
    · exact d.some.toEquiv.nontrivial_congr.mp hw
    · have h₂ := d.toEquiv.nontrivial_congr.mp hw
      by_contra! hs
      exact (not_nontrivial (L × L)) h₂
  have hn := e.some.toEquiv.nontrivial_congr.mp hl
  have hr := e.some.finrank_eq.trans (hy.resolve_left (not_subsingleton Y))
  refine ⟨hl, ?_⟩
  rcases h with d | ⟨⟨d⟩, hq⟩
  · exact .inl (d.some.finrank_eq.trans hr)
  · have := Module.finite_of_finrank_eq_succ hr
    exact .inr ⟨d.finrank_eq.trans (by rw [Module.finrank_prod, hr]), hq⟩

set_option maxHeartbeats 2500000 in
private theorem dimensions (h : S.OrdinaryCells U χ H)
    (hr : ∀ b, Outer.AtMostOne S.N₀ S.ξ (residualPart P b))
    (c : P.p.Class) (hnt : Nontrivial (functionals U χ (P.R.ind P.p c))) :
    Nontrivial (functionals (S.A.prod S.N₀) (character S.α S.ξ) (P.R.linear.inducing P.p c)) ∧
    (Module.finrank ℂ (functionals U χ (P.R.ind P.p c)) = 1 ∨
      (Module.finrank ℂ (functionals U χ (P.R.ind P.p c)) = 2 ∧ U ≤ H ∧ P.parabolic ≤ H ∧
        ∃ δ : (P.B.group P.x).X, δ ∉ H ∧ δ ^ 2 = 1 ∧ Outer.Preserves δ U χ)) := by
  obtain ⟨_, _, _, dim⟩ := signedBlockLines P.p P.R.linear S.proper S.θ S.sources S.N S.ψ S.coords
  have hd := dim S.A S.α S.axis S.projects
  have he := h.equiv c
  obtain ⟨_, b, rfl⟩ := c
  exact lineRank hnt he (slice (β := S.ξ) (residualPart P b) hd) (hr b)

end TablePlace.SignedSource

set_option maxHeartbeats 3200000 in
/-- Heredity bounds the induced Whittaker space by one or two copies of a
line, and the pinned comparison along a line gives the equation at zero. -/
theorem ordinaryLine : OrdinaryLineStatement.{u,v,w,i,g,r,o,a,j,t,q,f,k,l} := by
  intro P _ _ _ S U χ H e hr hcells hline c hnt
  obtain ⟨hl, rank⟩ := TablePlace.SignedSource.dimensions hcells hr c hnt
  obtain ⟨ω, hn⟩ := exists_ne (0 : functionals (S.A.prod S.N₀) (character S.α S.ξ)
    (P.R.linear.inducing P.p c))
  have hw : ω.val ≠ 0 := fun h => hn (Subtype.ext h)
  obtain ⟨Z, u, hu, hreg⟩ := hline c ω hw
  refine ⟨Z, u, ω, hw, hu, hreg.table hw ?_⟩
  have eq := (modelFunctionals Z.model U χ (P.R.linear.inducing P.p c)).finrank_eq
  rcases rank with h | ⟨h,hU,hp,hδ⟩
  · exact .inl (eq.trans h)
  · exact .inr ⟨eq.trans h, hU, fun g hg => hp ((Z.model.mem g).2 hg), hδ⟩

end Langlands.Endoscopy.Tempered
