import Langlands.Endoscopy.Weighted.DiagonalLiftInertia
import Langlands.Endoscopy.Weighted.DiagonalOrders

/-! # The reduced discriminant and inertia of diagonal lifts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
open Nonstandard Ngo InvariantCoordinates MvPolynomial
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000


/-- Contraction of a prime or ideal of the normalization to its chart. -/
def chartContraction {A L : Type*} [CommRing A] [Field L] [Algebra A L]
    (q : @Ideal (integralClosure A L) (inferInstance : CommRing _).toCommSemiring.toSemiring) :
    Ideal A := q.under A

instance {A L : Type*} [CommRing A] [Field L] [Algebra A L]
    (q : @Ideal (integralClosure A L) (inferInstance : CommRing _).toCommSemiring.toSemiring)
    [q.IsPrime] : (chartContraction q).IsPrime := by
  unfold chartContraction
  infer_instance

private theorem outside_prod {A L : Type*} [CommRing A] [Field L] [Algebra A L]
    (q : @Ideal (integralClosure A L) (inferInstance : CommRing _).toCommSemiring.toSemiring)
    [q.IsPrime] {ι : Type*} [Fintype ι] (z : ι → integralClosure A L) (a : A)
    (he : algebraMap A L a = ∏ i, (z i : L)) :
    (∀ i, z i ∉ q) ↔ a ∉ chartContraction q := by
  have eq : algebraMap A (integralClosure A L) a = ∏ i, z i := by
    apply Subtype.ext
    change algebraMap A L a = (integralClosure A L).val (∏ i, z i)
    rw [map_prod]
    exact he
  rw [chartContraction, Ideal.mem_under, eq, Ideal.IsPrime.prod_mem_iff]
  simp

universe u
variable {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}

omit [Finite Γ] in
private theorem outside_reduced {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (T : ToralGenerators k R.endoscopicDatum) (r : TameResultant k D.datum R.endoscopicDatum)
    (v : Fin (Module.finrank ℤ D.X) → A) (p : Ideal A) [p.IsPrime] :
    aeval v (R.reducedDiscriminant T r) ∉ p ↔ aeval v (R.endoscopicChart.ambientDiscriminant T) ∉ p := by
  let j := Ideal.Quotient.mkₐ k p
  have h := R.aeval_reducedDiscriminant_ne_zero_iff T r (fun i => j (v i))
  rw [← comp_aeval_apply v j, ← comp_aeval_apply v j] at h
  simp only [j, Ideal.Quotient.mkₐ_eq_mk, ne_eq, Ideal.Quotient.eq_zero_iff_mem] at h
  exact h

/-- Value of the reduced discriminant on the first chart of the cover. -/
def chartDiscriminant (B : R.DiagonalModel π n)
    (r : TameResultant B.k D.datum R.endoscopicDatum)
    (x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair) : B.twist.P.rationalPatch true :=
  aeval (fun i => B.twist.P.sectionComponent true (x i)) (R.reducedDiscriminant B.data.T r)

namespace FiniteLift
variable {F E : Type u} [Field F] [Field E]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E] [Algebra B.k F]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (U : B.FiniteLift F E x)

variable (q : @Ideal (integralClosure (B.twist.P.rationalPatch true) U.T)
    (inferInstance : CommRing _).toCommSemiring.toSemiring) [q.IsPrime]

variable (r : TameResultant B.k D.datum R.endoscopicDatum)

local notation "A" => B.twist.P.rationalPatch true

theorem regular_iff_discriminant : ToralRegular (U.reductionAt q) ↔
    B.chartDiscriminant r x ∉ chartContraction q := by
  let _ := Fintype.ofFinite D.I
  let y := fun i => B.twist.P.sectionComponent true (x i)
  have h : algebraMap A U.T (aeval y (R.endoscopicChart.ambientDiscriminant B.data.T)) =
      ∏ i, U.lift.vector (D.datum.root i) := by
    change IsScalarTower.toAlgHom B.k A U.T (aeval y _) = _
    rw [comp_aeval_apply]
    exact R.aeval_ambientDiscriminant B.data.T U.lift.image
  rw [U.reductionAt_regular_iff, chartDiscriminant, outside_reduced]
  exact outside_prod q (fun i => U.lift.integralVector (D.datum.root i)) _ h

theorem inertia_of_discriminant (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))
    (hr : B.chartDiscriminant r x ∉ chartContraction q) : q.inertia Gal(U.T/E) = ⊥ :=
  U.inertia_eq_bot q hW ((U.regular_iff_discriminant q r).mpr hr)

end FiniteLift
end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
