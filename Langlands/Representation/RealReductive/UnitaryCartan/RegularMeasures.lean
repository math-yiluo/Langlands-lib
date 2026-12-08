import Langlands.Representation.RealReductive.UnitaryCartan.MeasureTransport

/-! # Measure packages on the regular part of the unitary Cartan -/

open MeasureTheory MeasureTheory.Measure Set
open Langlands.QuotientIntegration Langlands.TraceFormula

noncomputable section

namespace Langlands.RealReductive

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "T" => TorusAngles ι n

private theorem commute_angleMatrices_iff {θ : T} (hθ : vandermonde ι n θ ≠ 0) (X : A) :
    X * angleMatrices ι n θ = angleMatrices ι n θ * X ↔
      ∀ i k l, k ≠ l → X i k l = 0 := by
  have hdistinct := (unitaryVandermonde_ne_zero_iff θ).mp hθ
  constructor
  · intro h i k l hkl
    have hentry := congrArg (fun Y : A => Y i k l) h
    simp only [Pi.mul_apply, angleMatrices, Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
    have hz : X i k l * (circlePoint (θ (i, l)) - circlePoint (θ (i, k))) = 0 := by
      rw [mul_sub, ← mul_comm (circlePoint (θ (i, k))), hentry, sub_self]
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr fun he => hkl ((hdistinct i he).symm))
  · intro h
    funext i
    apply Matrix.ext
    intro k l
    simp only [Pi.mul_apply, angleMatrices, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hkl : k = l
    · subst l
      exact mul_comm _ _
    · rw [h i k l hkl, zero_mul, mul_zero]

private theorem mem_pointCentralizer_regular_iff {θ : T} (hθ : vandermonde ι n θ ≠ 0) (g : G) :
    g ∈ pointCentralizer ι n p (torusPoint ι n p θ) ↔
      ∀ i k l, k ≠ l → unitaryMatrices ι n p g i k l = 0 := by
  have hinj : Function.Injective (unitaryMatrices ι n p) :=
    fun _ _ h => Subtype.ext (Units.ext h)
  rw [pointCentralizer, twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff,
    ← hinj.eq_iff]
  exact commute_angleMatrices_iff hθ (unitaryMatrices ι n p g)

private theorem pointCentralizer_eq_of_regular {θ ψ : T}
    (hθ : vandermonde ι n θ ≠ 0) (hψ : vandermonde ι n ψ ≠ 0) :
    pointCentralizer ι n p (torusPoint ι n p θ) =
      pointCentralizer ι n p (torusPoint ι n p ψ) := by
  ext g
  rw [mem_pointCentralizer_regular_iff hθ g, mem_pointCentralizer_regular_iff hψ g]

private theorem centralizerLie_eq_of_regular {θ ψ : T}
    (hθ : vandermonde ι n θ ≠ 0) (hψ : vandermonde ι n ψ ≠ 0) :
    centralizerLie ι n p (angleMatrices ι n θ) = centralizerLie ι n p (angleMatrices ι n ψ) := by
  ext X
  simp only [centralizerLie, Submodule.mem_inf, Subalgebra.mem_toSubmodule,
    Subalgebra.mem_centralizer_iff, mem_singleton_iff, forall_eq]
  exact and_congr_right fun _ =>
    eq_comm.trans ((commute_angleMatrices_iff hθ X).trans
      ((commute_angleMatrices_iff hψ X).symm.trans eq_comm))

section SubgroupMeasures

private local instance (H : Subgroup G) : MeasurableSpace H := borel _
private local instance (H : Subgroup G) : BorelSpace H := ⟨rfl⟩
private local instance (H : Subgroup G) : MeasurableSpace (LeftQuotient H) := borel _
private local instance (H : Subgroup G) : BorelSpace (LeftQuotient H) := ⟨rfl⟩

private def orbitMeasuresOfSubgroup {μG : Measure G} {δ : G} {c : ℝ} {H : Subgroup G}
    (hH : H = pointCentralizer ι n p δ) (μH : Measure H)
    [IsHaarMeasure μH] [IsMulRightInvariant μH]
    (hDensity : HasTraceDensity ι n μH (fun h => unitaryMatrices ι n p h.1)
      (centralizerLie ι n p (unitaryMatrices ι n p δ)) c)
    (ν : Measure (LeftQuotient H)) (hCompatible : IsCompatible H μG μH ν) :
    OrbitMeasures ι n p μG δ c := by
  subst H
  exact { centralizer := μH
          density := hDensity
          quotient := ν
          compatible := hCompatible }

/-- Regular diagonal points in a fixed signature have the same centralizer and trace
density on its Lie algebra. The measures of one regular orbit can be used at any other. -/
def OrbitMeasures.atRegularTorusPoint {μG : Measure G} {c : ℝ} {θ ψ : T}
    (M : OrbitMeasures ι n p μG (torusPoint ι n p θ) c)
    (hθ : vandermonde ι n θ ≠ 0) (hψ : vandermonde ι n ψ ≠ 0) :
    OrbitMeasures ι n p μG (torusPoint ι n p ψ) c := by
  let := M.haar
  let := M.rightInvariant
  refine orbitMeasuresOfSubgroup (pointCentralizer_eq_of_regular hθ hψ) M.centralizer
    ?_ M.quotient M.compatible
  rw [show unitaryMatrices ι n p (torusPoint ι n p ψ) = angleMatrices ι n ψ from rfl,
    ← centralizerLie_eq_of_regular (p := p) hθ hψ]
  exact M.density

end SubgroupMeasures

omit [Fintype ι] in
/-- Regularity is invariant under stable conjugacy. -/
theorem IsStablyConjugate.isRegularPoint {γ δ : G} (h : IsStablyConjugate ι n p γ δ)
    (hγ : IsRegularPoint ι n p γ) : IsRegularPoint ι n p δ := by
  intro i
  rw [← h.charpoly_eq p i]
  exact hγ i

/-- A stable class package yields an orbit package at its base point by conjugating
the representative of its ordinary class. -/
theorem StableClassMeasures.nonempty_orbit {μG : Measure G} [IsMulLeftInvariant μG]
    {γ : G} {c : ℝ} (M : StableClassMeasures ι n p μG γ c) :
    Nonempty (OrbitMeasures ι n p μG γ c) := by
  obtain ⟨j, hj⟩ := M.exhaustive γ (IsConj.refl _)
  obtain ⟨M', _⟩ := (M.orbit j).exists_conj hj
  exact ⟨M'⟩

/-- An orbit package at a regular diagonal point induces a stable class package
using one Weyl translate from each ordinary conjugacy class. -/
theorem StableClassMeasures.nonempty_of_regularOrbit {μG : Measure G}
    {c : ℝ} {θ : T} (M : OrbitMeasures ι n p μG (torusPoint ι n p θ) c)
    (hθ : vandermonde ι n θ ≠ 0) :
    Nonempty (StableClassMeasures ι n p μG (torusPoint ι n p θ) c) := by
  classical
  let q (w : UnitaryWeylGroup ι n) := torusPoint ι n p (permuteUnitaryAngles w θ)
  let s : Setoid (UnitaryWeylGroup ι n) :=
    ⟨fun w v => IsConj (q w) (q v), fun w => IsConj.refl (q w),
      fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  let : Fintype (Quotient s) := Fintype.ofSurjective (Quotient.mk s) Quotient.mk_surjective
  let e := (Fintype.equivFin (Quotient s)).symm
  have hst (w : UnitaryWeylGroup ι n) : IsStablyConjugate ι n p (torusPoint ι n p θ) (q w) :=
    isStablyConjugate_permuteUnitaryAngles p w θ
  have hreg := (isRegularPoint_torusPoint_iff p θ).mpr hθ
  refine ⟨{ size := Fintype.card (Quotient s)
            representatives := fun j => q (e j).out
            stablyConjugate := fun j => hst (e j).out
            distinct := ?_
            exhaustive := ?_
            orbit := ?_ }⟩
  · intro j k hjk hj
    exact hjk (e.injective ((Quotient.out_eq (e j)).symm.trans
      ((Quotient.sound hj).trans (Quotient.out_eq (e k)))))
  · intro δ hδ
    obtain ⟨w, hw⟩ := exists_isConj_permuteUnitaryAngles p (hδ.isRegularPoint hreg) hδ
    let j := e.symm (Quotient.mk s w)
    have hj : Quotient.mk s (e j).out = Quotient.mk s w :=
      (Quotient.out_eq _).trans (e.apply_symm_apply _)
    exact ⟨j, (show IsConj (q (e j).out) (q w) from Quotient.exact hj).trans hw⟩
  · intro j
    exact M.atRegularTorusPoint hθ ((isRegularPoint_torusPoint_iff p _).mp
      ((hst (e j).out).isRegularPoint hreg))

end Langlands.RealReductive
