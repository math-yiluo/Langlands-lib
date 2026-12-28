import Langlands.Endoscopy.Weighted.DiagramFrameFamily
import Langlands.Endoscopy.Weighted.DiagramLocusEquiv

/-! # The rational family and the original coefficient row -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.DiagramFrame.Logarithm.Parameter.Family
open GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open Langlands.Endoscopy.Weighted.Unramified
open DiagramMatchingParameterProof DiagramMatchingRow MatchingFibresCount
open scoped GeometricLie

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
attribute [local instance] diagramTopology affineG

universe a b d e m v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {Q : DiagramFrame D}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {δ : X}
  {P : InducedRegular.{a,b,d,0,e,0} F} {H : Type m} [Group H] [TopologicalSpace H]
  {R : CompactOrigin P.R H} {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O}
  (M : DiagramLeviModel C) (j : P.L.rows.regular)
  {I : DiagramJordan D (C.target (P.L.q j.val))} {L : Q.Logarithm I}
  {A : L.Parameter O δ} (V : A.Family)

local notation "Ω" => SeparableClosure F
local notation "Γ" => Ω ≃ₐ[F] Ω
local notation "ι₀" => twistRationalMap F D.G
local notation "T₀" => A.residual.twist

/-- Realization of the full family and its restriction. The last field
uses a numbering only when the surviving set is nonempty. -/
structure Row where
  levi : RationalLevi P (T₀)
  chart : DiagramRowRealization C M j levi A.E L.Z₀
  mem : ∀ q, levi.point (V.phi q) ∈ P.locus j
  covers : ∀ x ∈ P.locus j, ∃ q, P.R.space.IsConjugate P.M x (levi.point (V.phi q))
  support : ∀ q g, P.R.space.conj g (levi.point (V.phi q)) ∈ P.R.coset → V.survives q.val.1
  exclude : IsEmpty {i // V.survives i} → ∀ x ∈ P.locus j, ∀ g, P.R.space.conj g x ∉ P.R.coset
  retained : Nonempty {i // V.survives i} →
    let h := Nat.card {i // V.survives i}
    Nonempty (Fin h ≃ {i // V.survives i}) ∧
    ∀ z : Fin h ≃ {i // V.survives i},
      let fibres := fun i => {q : V.Pairs // q.val.1 = (z i).val}
      ∃ U : SurvivingClasses P j fibres,
        (∀ i, U.I i = (rationalTwistSubgroup ι₀ (T₀).I (V.t (z i).val)).map levi.f ∧
          U.N i = (rationalTwistSubgroup ι₀ (T₀).N (V.t (z i).val)).map levi.f) ∧
        (∀ q, U.ϕ q = levi.point (V.phi q.2.val)) ∧ (∀ i, Finite (fibres i)) ∧
        ∀ k, k ∈ Set.range U.label →
          let m := ((P.sums j).connected k).relIndex (P.R.space.centralizer ((P.sums j).δ k))
          Nat.card {q // U.label q = k} * m = h ∧ Nat.card {q // U.label q = k} = h / m

section Construction
variable [IsTopologicalGroup H] [T2Space H]

theorem exists_row (hb : WaldspurgerGroupBound F D.G) (pos : Nonempty (AmbientUnitPosition P R.i R.x))
    (row : DiagramRowModel C M j) : Nonempty (V.Row M j) := by
  obtain ⟨hbij, htor, ℓ, hf, hpt, hcoset⟩ := (diagramLeviRealization hb).2 C M (T₀)
    A.residual.origin pos
  have hpre : ∀ x, Z.Rational ((B.chart O.δ).symm x) → ∃ y, C.coordinates.geometric y = x := by
    intro x hx
    obtain ⟨y, hy⟩ := hbij.2 ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  have hℓ : DiagramRowRealization C M j ℓ A.E L.Z₀ := by
    refine ⟨hf, hpt, ?_, ?_, ?_, ?_⟩
    · rw [A.product, ← A.locus]
      exact locus_eq C M row ℓ.point hpt hpre
    · exact connected_eq C M row _ ℓ.point ℓ.f hf hpt (fun x => (hcoset _).mp (C.source_rational x))
    · intro y hy
      exact torsion_of C ℓ.point hpt hpre hcoset htor A.torsion
        (transportedTwist F D.G D.redG D.M D.redM hb (T₀) y hy).1
    · intro u hu
      have : Smooth D.G.X.hom := D.redG.smooth
      have ht := (((diagramGeometricExp D.G inferInstance).2.2 D.redG hb).2 A.E u).mp hu
      rw [hf u]
      exact isTopUnipotent_map (P.M.subtype.comp M.f.toMonoidHom)
        (continuous_subtype_val.comp M.continuous) ht
  let _ := O.galois
  have hc : B.centralizer (B.left (A.E.exp L.Z₀) (T₀).base) ≤ (T₀).I := by
    rw [A.product]
    exact A.centralizer
  have hr : HasAllRoots (MulAction.stabilizer _ L.Z₀ ⊓ (T₀).N) := by
    rw [A.stabilizer]
    exact A.torus.2.2
  obtain ⟨-, -, hmiss, -, hall⟩ := hyperspecialMatching P j D.G D.redG D.M D.redM hb ℓ V.t
    A.E.exp A.E.domain L.Z₀ (left_smul O) (right_smul O) A.origin_fixed V.reps A.E.stable
    A.E.conjugate A.E.galois A.E.injective A.domain A.neutral A.stable hc hr hℓ.locus
    hℓ.connected R.i R.x pos hℓ.torsion hℓ.unipotent
  obtain ⟨-, hm, hcov, hs, hret⟩ := hall V.S V.lie
  exact ⟨⟨ℓ, hℓ, hm, hcov, hs, hmiss, hret⟩⟩

end Construction

namespace Row
variable {M j V} (U : V.Row M j)

def label (q : V.Pairs) : P.Rep j := Classical.choose ((P.sums j).reps.covers _ (U.mem q))

theorem label_spec (q : V.Pairs) : P.R.space.IsConjugate P.M ((P.sums j).δ (U.label q))
    (U.levi.point (V.phi q)) := Classical.choose_spec ((P.sums j).reps.covers _ (U.mem q))

theorem label_surjective : Function.Surjective U.label := by
  intro k
  obtain ⟨q, h⟩ := U.covers _ ((P.sums j).reps.mem k)
  exact ⟨q, (P.sums j).reps.separates _ _ (isConjugate_trans _ (U.label_spec q)
    (isConjugate_symm _ h))⟩

theorem label_eq_iff (p q : V.Pairs) : U.label p = U.label q ↔
    B.IsConjugate (ι₀).range (V.phi p) (V.phi q) := by
  have he : B.IsConjugate (ι₀).range (V.phi p) (V.phi q) ↔
      P.R.space.IsConjugate P.M (U.levi.point (V.phi p)) (U.levi.point (V.phi q)) := by
    obtain ⟨x, hx, -⟩ := M.diagram_preimage j (V.descent.2.2.2.1 p)
    obtain ⟨y, hy, -⟩ := M.diagram_preimage j (V.descent.2.2.2.1 q)
    rw [← hx, ← hy, U.chart.point, U.chart.point, M.conjugate_iff]
  rw [he]
  constructor
  · intro h
    have hp := U.label_spec p
    rw [h] at hp
    exact isConjugate_trans _ (isConjugate_symm _ hp) (U.label_spec q)
  · intro h
    exact (P.sums j).reps.separates _ _ (isConjugate_trans _ (U.label_spec p)
      (isConjugate_trans _ h (isConjugate_symm _ (U.label_spec q))))

include U in
theorem finite_pairs (hb : WaldspurgerGroupBound F D.G) : Finite V.Pairs := by
  have h : ∀ k, Finite {q // U.label q = k} := by
    intro k
    obtain ⟨p, rfl⟩ := U.label_surjective k
    have := V.finite_fibre hb p
    exact Finite.of_equiv _ (Equiv.subtypeEquivRight fun q => (U.label_eq_iff p q).symm.trans eq_comm)
  exact Finite.of_equiv (Σ k, {q // U.label q = k}) (Equiv.sigmaFiberEquiv U.label)

end Row
end Langlands.Endoscopy.Weighted.DiagramFrame.Logarithm.Parameter.Family
