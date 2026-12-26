import Langlands.Endoscopy.Weighted.DiagonalFixedDegree
import Langlands.Endoscopy.Weighted.DiagonalEquation
import Langlands.Endoscopy.Weighted.DiagonalTransversality
import Langlands.Endoscopy.Weighted.DiagonalResultant
import Langlands.Endoscopy.Weighted.InvariantDegree

/-! # Transverse sections on diagonal models of fixed degree -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
open Nonstandard Ngo DiagonalPencil InvariantCoordinates LocalField
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 15000

universe u v t
variable {D : BasedDatum} {Γ : Type v} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} (E : RootInduction ρ σ S M)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (π : UnramifiedQuotient F Γ) {r : ℕ} [NeZero r]

private theorem of_fixedTwist {k K : Type u} [Field k] [Finite k] [Field K] [Finite K]
    [Algebra k K] [Algebra k F] [Algebra k (SeparableClosure F)] [IsScalarTower k F (SeparableClosure F)]
    (W : DiagonalTwist π k K r) (hc : Nat.card k = residueCardinality F)
    (hK : Nat.card K = Nat.card k ^ DiagonalTwist.splittingDegree r)
    (hr : 1 < r) (hq : r * Nat.card D.I < residueCardinality F)
    (hw : IsUnit (Nat.card D.datum.weylGroup : k)) :
    ∃ B : E.DiagonalModel π r, Module.finrank B.k B.K = DiagonalTwist.splittingDegree r := by
  rw [← hc] at hq
  have hq' : Nat.card D.I < Nat.card k :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (NeZero.pos r)) hq
  obtain ⟨L, _, _, _, _, _, hL, ⟨A⟩⟩ := RegularData.exists_extension W.P E.endoscopicChart
    (E.endoscopicAction.comp W.d) hw hq'
  exact ⟨{ k := k, K := K, L := L, card := hc, large := hq, exponent := hr,
           twist := W, auxDegree := hL, data := A }, DiagonalTwist.finrank_eq_of_card_pow hK⟩

/-- The model can be chosen with the same relative degree for all large base fields. -/
theorem exists_fixedDegree (p : ℕ) [Fact p.Prime] [CharP F p]
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hr : 1 < r) (hp : ¬ p ∣ r) (hd : Nat.card Γ ∣ r)
    (hq : r * Nat.card D.I < residueCardinality F) :
    ∃ B : E.DiagonalModel π r, Module.finrank B.k B.K = DiagonalTwist.splittingDegree r := by
  obtain ⟨Q, _, _, _, _, he, ⟨W⟩⟩ := DiagonalTwist.exists_fixedDegree π p hp hd
  have : CharP 𝓀[F] p := (algebraMap 𝓀[F] F).charP (algebraMap 𝓀[F] F).injective p
  have hcard := Q.residue
  rw [he] at hcard
  apply of_fixedTwist E π W rfl hcard hr hq
  rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff 𝓀[F] p]

variable {E π} (B : E.DiagonalModel π r)

/-- Simple intersection with the reduced discriminant away from the marked fibres. -/
def Transverse (R : TameResultant B.k D.datum E.endoscopicDatum)
    (x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair) : Prop :=
  SimpleSections.{u,t,0} B.twist.P x (E.reducedDiscriminant B.data.T R)

/-- A uniform bound for the residue field suffices to solve any liftable
prescription transversely in the specified degree. -/
theorem exists_transverse (E : RootInduction ρ σ S M) (r : ℕ) [NeZero r] (N m : ℕ)
    (hm : DiagonalTwist.splittingDegree r * (r-1) + (N+1) + 1 ≤ m)
    (hm' : N + 1 + 1 + r ≤ m) :
    ∃ q : ℕ, ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} (B : E.DiagonalModel π r),
      q < residueCardinality F → Module.finrank B.k B.K = DiagonalTwist.splittingDegree r →
      ∀ (R : TameResultant B.k D.datum E.endoscopicDatum) {Z : ToralPoint D (SeparableClosure F)}
        (J : B.Jet Z N), B.Liftable J → ∃ x, J.Sections m x ∧ Transverse.{u,v,t} B R x := by
  let d := max (m * Nat.card E.endoscopicDatum.weylGroup) (Nat.card D.I)
  obtain ⟨q, hq⟩ := DiagonalPencil.exists_simpleSections.{u,t} E.endoscopicDatum r
    (DiagonalTwist.splittingDegree r) m d N (by have := DiagonalTwist.splittingDegree_large r; omega) hm hm'
  refine ⟨q, ?_⟩
  intro F _ _ _ _ π B hsize hd R Z J hJ
  rw [← B.card] at hsize
  obtain ⟨l, x, hx⟩ := hJ.sections.exists
  have : Finite E.endoscopicDatum.weylGroup := Ngo.finite_weylGroup _
  exact hq hsize hd B.twist.P B.data.T _ B.data.linear
    (fun i => le_trans (Nat.mul_le_mul_left m (degree_le_card B.data.T i)) (le_max_left _ _))
    _ ((E.totalDegree_reducedDiscriminant B.data.T R).trans (le_max_right _ _))
    (E.reducedDiscriminant_squarefree B.data.T R) hx

end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
