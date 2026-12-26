import Langlands.Endoscopy.Weighted.DiagonalLiftDiscriminant

/-! # Inertia depends only on the endoscopic roots -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
open Nonstandard Ngo MvPolynomial InducedDiagramProof
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000


private theorem residue_regular {k A L ι : Type*} [Field k] [CommRing A] [Algebra k A]
    [Field L] [Algebra A L] [Fintype ι]
    (q : @Ideal (integralClosure A L) (inferInstance : CommRing _).toCommSemiring.toSemiring)
    [q.IsPrime] (z : ι → integralClosure A L) (a : A)
    (he : algebraMap A L a = ∏ i, (z i : L)) (ha : a ∉ chartContraction q)
    {m : ℕ} (hm : IsUnit (m : k)) :
    IsUnit (m : q.ResidueField) ∧ ∀ i, algebraMap _ q.ResidueField (z i) ≠ 0 := by
  let f := (algebraMap (integralClosure A L) q.ResidueField).comp
    ((algebraMap A (integralClosure A L)).comp (algebraMap k A))
  refine ⟨by simpa only [map_natCast] using hm.map f, ?_⟩
  have eq : algebraMap A (integralClosure A L) a = ∏ i, z i := by
    apply Subtype.ext
    change algebraMap A L a = (integralClosure A L).val (∏ i, z i)
    rw [map_prod]
    exact he
  rw [chartContraction, Ideal.mem_under, eq, Ideal.IsPrime.prod_mem_iff] at ha
  intro i hi
  exact ha ⟨i, Finset.mem_univ _, Ideal.algebraMap_residueField_eq_zero.mp hi⟩

universe u
variable {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}

omit [Finite Γ] in
private theorem fixed_endoscopic (R : RootInduction ρ σ S M) {K : Type*} [Field K]
    (Y : ToralPoint D K) (hW : IsUnit (Nat.card R.endoscopicDatum.weylGroup : K))
    (hr : ∀ i : S, Y (D.datum.root i) ≠ 0)
    (w : leviWeyl D S) (hfix : ∀ χ, Y (w.val χ) = Y χ) : w = 1 := by
  have hw := (le_of_eq (leviWeyl_sub S R.endoscopic_closed.reflect S
    (Set.Subset.refl S)).symm) w.property
  apply Subtype.ext
  exact toralRegular_free (D := subBased S R.endoscopic_closed.reflect) Y hr hW
    (S := {i | i.val ∈ S}) w.val hw hfix

/-- Value of the endoscopic discriminant on the first affine chart. -/
def chartEndoscopicDiscriminant (B : R.DiagonalModel π n)
    (x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair) : B.twist.P.rationalPatch true :=
  aeval (fun i => B.twist.P.sectionComponent true (x i)) (R.endoscopicDiscriminant B.data.T)

namespace FiniteLift
variable {F E : Type u} [Field F] [Field E]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E] [Algebra B.k F]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (U : B.FiniteLift F E x)

variable (q : @Ideal (integralClosure (B.twist.P.rationalPatch true) U.T)
    (inferInstance : CommRing _).toCommSemiring.toSemiring) [q.IsPrime]

local notation "A" => B.twist.P.rationalPatch true

/-- Nonvanishing on the endoscopic roots suffices even at a zero of a
complementary factor of the ambient discriminant. -/
theorem inertia_of_endoscopic (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))
    (hr : B.chartEndoscopicDiscriminant x ∉ chartContraction q) : q.inertia Gal(U.T/E) = ⊥ := by
  let _ := Fintype.ofFinite S
  have hu : IsUnit (Nat.card R.endoscopicDatum.weylGroup : B.k) :=
    isUnit_of_dvd_unit (map_dvd (Nat.castRingHom B.k) R.endoscopicChart.weyl_card_dvd) hW
  have he : algebraMap A U.T (B.chartEndoscopicDiscriminant x) =
      ∏ i : S, U.lift.vector (D.datum.root i.val) := by
    let y := fun i => B.twist.P.sectionComponent true (x i)
    change IsScalarTower.toAlgHom B.k A U.T (aeval y (R.endoscopicDiscriminant B.data.T)) = _
    rw [comp_aeval_apply]
    exact R.aeval_endoscopicDiscriminant B.data.T U.lift.image
  have hh := residue_regular q (fun i : S => U.lift.integralVector (D.datum.root i)) _ he hr hu
  apply eq_bot_iff.mpr
  intro τ hτ
  change τ = 1
  apply U.coverWeyl_injective
  rw [map_one]
  exact fixed_endoscopic R (U.reductionAt q) hh.1 hh.2 _ (U.inertia_fixes q hτ)

end FiniteLift
end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
