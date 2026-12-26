import Langlands.Endoscopy.Tempered.PinnedExteriorStatement
import Langlands.Endoscopy.Tempered.ResidualWhittakerCount

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open GenericIntertwining Whittaker InducedWhittaker FiniteLocal
open scoped Classical

universe u v w i g r o a j t q f k l

section Line
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [SecondCountableTopology G]
    {V : Type r} [AddCommGroup V] [Module ℂ V] {m : ℕ} {σ : SignedPermutation m}
    {H U : Subgroup G} {χ : U →* ℂˣ} {C C' : JacquetCell U}
    {D Q : Parabolic G} {ε : Conjugator D Q} {w : Lift D D} {τ : Representation ℂ D.M V}
    {T : (D.ind τ).IntertwiningMap (D.ind (w.act τ))} {ω : Module.Dual ℂ V}

set_option maxHeartbeats 1200000 in
/-- Continue the comparison of the two normalizations on the residual
lift and translate the operator and target to the original parabolic. -/
theorem PinnedExteriorLine.equation (h : PinnedExteriorLine.{g,r,l} σ χ C C' ε w τ T ω) :
    ∃ (Λ : functionals U χ (D.ind (w.act τ))) (Λ' : functionals U χ (Q.ind (ε.toLift.act τ))),
      JacquetValue C χ D (w.act τ) ω Λ ∧ JacquetValue C' χ Q (ε.toLift.act τ) ω Λ' ∧
        w.ExceptionalEquation ε τ T Λ' Λ := by
  obtain ⟨p, hprime, F, E, x, d, roots, A, B, s, π, J, R, y, ha, hx, hnodup, he, hmem,
    hc, hb, h₀, h₁, h₂, hr, hU, hχ, hC', hω, hτ, hT, hε, hl, C₀, hC, ht⟩ := h
  subst U τ ω
  obtain rfl := eq_of_heq hχ
  obtain rfl := eq_of_heq hC'
  obtain rfl := eq_of_heq hC
  obtain rfl := eq_of_heq hT
  exact ⟨ε.target w (π 0) (y.Ωw 0), y.Ω 0, ht,
    ⟨y.K, _, y.Ω, y.S, y.A, hl, y.source, rfl, HEq.rfl⟩,
    hc.exceptional ε w π ha hx hnodup he y hε hmem hb h₀ h₁ h₂ hr⟩

/-- Pinned comparisons on one cell give the exterior equations: the conjugate
parabolic is `D.conj δ`, and the conjugate cell carries the image measure. -/
theorem PinnedExterior.equations [BorelSpace G] {δ : G} {hδ : Outer.Preserves δ U χ}
    {L : Submodule ℂ (Module.Dual ℂ V)}
    (h : PinnedExterior.{g,r,l} σ H U χ δ hδ D w τ T L) :
    ExteriorEquations H U χ δ D w τ T L := by
  obtain ⟨hw,hs,hp,C,hl,hd,ho,hk,hω⟩ := h
  exact ⟨hw, hs, hp, D.conj δ, D.conjugator δ, C, C.conj δ fun _ hn => hδ.conj_mem (C.le hn),
    C.conjEquiv δ _, rfl, hl, rfl, fun _ => rfl, C.measurePreserving_conjEquiv δ _,
    hd, ho, hk, fun ω hn => (hω ω hn).equation⟩

end Line

set_option maxHeartbeats 2600000 in
/-- Pinned exterior comparisons and connected multiplicity one give
`S.ExteriorCell` at positive even orthogonal residual degree. -/
theorem pinnedExterior : PinnedExteriorStatement.{u,v,w,i,g,r,o,a,j,t,q,f,k,l} := by
  intro P _ _ S e s kind out split hdeg line δ U χ he hsq hu hδ det unique cells hs h
  have ho : P.B.C.kind (P.B.P P.p.residual).group = .evenO := by
    rw [P.B.kind, P.B.group_eq] at kind ⊢
    have eq : ∀ G H : Index (Quadratic P.W), G.SameFamily H → H.kind = G.kind := by
      intro G H hsame
      cases G <;> cases H <;> simp [Index.SameFamily, Index.kind] at hsame ⊢
    exact (eq _ _ P.p.same).trans kind
  obtain ⟨fin,count⟩ := residualWhittakerCount P S hdeg ho line
  refine ⟨kind, out, split, δ, U, χ, he, hsq, hu, hδ, det, unique, cells, hs, fin, count, ?_⟩
  intro c π L hn
  obtain ⟨Z,u,hu,hp⟩ := h c hn
  exact ⟨Z,u,hu,hp.equations⟩

end Langlands.Endoscopy.Tempered
