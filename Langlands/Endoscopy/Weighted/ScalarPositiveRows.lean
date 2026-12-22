import Langlands.Endoscopy.Weighted.PositiveTerms
import Langlands.Endoscopy.Weighted.ScalarRealization
import Langlands.Endoscopy.Weighted.LocalModel

/-! # Simultaneous scalar extension of the positive rows of a stable family -/

noncomputable section
universe u v w
open Filter

namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard PrimeDescent RootInduction Langlands.AlgebraicGeometry.PointTopology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 160000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D}

namespace LocalLieFamily

variable {C : LocalLevi π ρ S} (U : LocalLieFamily C e) (b : RegularParameter π ρ S)
  {P : ℕ → UnramifiedStage F} {π' : ∀ ℓ, UnramifiedQuotient (P ℓ).K Γ}
  {C' : ∀ ℓ, LocalLevi (π' ℓ) ρ S} {U' : ∀ ℓ, LocalLieFamily (C' ℓ) e}
  {b' : ∀ ℓ, RegularParameter (π' ℓ) ρ S}

/-- The standard integral and the reciprocal compact order descend separately
for each matched class. The class bijections then reindex the upper sums. -/
theorem positiveValue_descent {m : ℕ} (hm : 0 < m) (hd : U.translationPeriod b ∣ m)
    (hr : ∀ᶠ ℓ in atTop, Nat.Prime ℓ → Module.finrank F (P ℓ).K = degree m ℓ)
    (hs : U.Standard) (hs' : ∀ ℓ, (U' ℓ).Standard)
    (A : ∀ ℓ, U.ScalarComparison b (P ℓ) (U' ℓ) (b' ℓ)) :
    PrimeDescent (fun ℓ => ((U' ℓ).family.data (b' ℓ)).positiveValue
      ((U' ℓ).family.measures (b' ℓ))) ((U.family.data b).positiveValue (U.family.measures b)) := by
  let R := U.primeFamily b hm hd hr hs hs' A (fun _ => 1) (fun _ _ => 1)
    (Eventually.of_forall fun _ _ _ => rfl)
  let D' := fun ℓ => (U' ℓ).family.data (b' ℓ)
  let n := fun ℓ => (U' ℓ).family.measures (b' ℓ)
  let f := fun ℓ c => (D' ℓ).positiveTerm (n ℓ) ((A ℓ).classes c)
  let x := (U.family.data b).positiveTerm (U.family.measures b)
  have h (c : (U.family.data b).C) : PrimeDescent (fun ℓ => f ℓ c) (x c) := by
    have ht : PrimeDescent (fun ℓ => (D' ℓ).unitTerm (n ℓ) ((A ℓ).classes c))
        ((U.family.data b).unitTerm (U.family.measures b) c) := by
      refine PrimeDescent.unitTerm (A := D') (ν := n) (a := fun ℓ => (A ℓ).classes c)
        (R.normalized c) (R.fg c) ?_ (R.compare c)
      filter_upwards [hr, R.order c] with ℓ hℓ he hp
      exact ⟨(P ℓ).residue.trans (congrArg (LocalField.residueCardinality F ^ ·) (hℓ hp)), he hp⟩
    have hi := PrimeDescent.inv_nat
      (n := fun ℓ => ((U' ℓ).stabilizerTorus (b' ℓ) ((A ℓ).classes c)).compactOrder)
      (U.stabilizerTorus b c).compactOrder_pos (hr.mono fun ℓ hℓ hp =>
        (A ℓ).compactOrder_modEq c (r := 2 * Nat.totient m) hp (hℓ hp))
    unfold x
    rw [U.positiveTerm_eq_standard b c hs]
    exact (hi.mul ht).congr (Eventually.of_forall fun ℓ _ =>
      ((U' ℓ).positiveTerm_eq_standard _ _ (hs' ℓ)).symm)
  let := Fintype.ofFinite (U.family.data b).C
  rw [LieSumData.positiveValue_eq_sum]
  apply (PrimeDescent.sum (f := f) (x := x) h).congr
  filter_upwards with ℓ _
  let := Fintype.ofFinite (D' ℓ).C
  exact Fintype.sum_equiv (A ℓ).classes (f ℓ) ((D' ℓ).positiveTerm (n ℓ)) (fun _ => rfl)

end LocalLieFamily

namespace StableLieFamily
variable {h : IsLevi D ρ S} (L : StableLieFamily h π e) (b : RegularParameter π ρ S)

/-- A common period for the ordinary class bijections and translation lattices. -/
def rowPeriod : ℕ :=
  let := Fintype.ofFinite (trivial h).Row
  ∏ i, (L.Ui i).standardize.scalarPeriod (L.parameter b i) *
    (L.Ui i).standardize.translationPeriod (L.parameter b i)

theorem rowPeriod_pos : 0 < L.rowPeriod b := by
  let := Fintype.ofFinite (trivial h).Row
  exact Finset.prod_pos fun i _ => Nat.mul_pos ((L.Ui i).standardize.scalarPeriod_pos _)
    ((L.Ui i).standardize.translationPeriod_pos _)

theorem dvd_rowPeriod (i : (trivial h).Row) :
    (L.Ui i).standardize.scalarPeriod (L.parameter b i) *
      (L.Ui i).standardize.translationPeriod (L.parameter b i) ∣ L.rowPeriod b := by
  let := Fintype.ofFinite (trivial h).Row
  exact Finset.dvd_prod_of_mem (fun j => (L.Ui j).standardize.scalarPeriod (L.parameter b j) *
    (L.Ui j).standardize.translationPeriod (L.parameter b j)) (Finset.mem_univ i)

section
variable (P : UnramifiedStage F) [Algebra F (SeparableClosure P.K)]
  [IsScalarTower F P.K (SeparableClosure P.K)] {π' : UnramifiedQuotient P.K Γ}
  (b' : RegularParameter π' ρ S)

/-- All upper rows carry normalized measures and the same restriction diagram. -/
structure ScalarRows where
  row (i : (trivial h).Row) : (L.Ui i).standardize.ScalarRealization (L.parameter b i) P
    ((L.A i).restrict.map b')

theorem scalarRows_nonempty (hu : L.Unramified)
    (hW : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F))
    (hn : Module.finrank F P.K ≡ 1 [MOD Nat.card Γ])
    (hd : Module.finrank F P.K ≡ 1 [MOD L.rowPeriod b]) :
    Nonempty (L.ScalarRows b P (P.parameter hn b)) := by
  refine ⟨⟨fun i => Classical.choice ?_⟩⟩
  rw [← P.parameter_restrict hn (L.A i).restrict b]
  exact (L.Ui i).standardize.scalarRealization_nonempty _ P
    ⟨(hu i).2.1, (hu i).2.2, (L.Ui i).standardize_integral (hu i).1,
      (L.Ui i).standardize_standard⟩
    (isUnit_of_dvd_unit (Nat.cast_dvd_cast ((trivial h).weyl_dvd L.A i)) hW) hn
    (hd.of_dvd ((dvd_mul_right _ _).trans (L.dvd_rowPeriod b i)))

variable {L b P b'} (R : L.ScalarRows b P b')

def ScalarRows.upper : StableLieFamily h π' e where
  A := L.A
  Ci i := (R.row i).upper
  Ui i := (R.row i).family

theorem ScalarRows.normalized (i : (trivial h).Row) : (R.upper.Ui i).Normalized :=
  (R.row i).normalized

end

/-- Positive descent on every row goes back to the original compatible
measures by classwise cancellation of the Haar scaling factors. -/
theorem positiveRow_descent {P : ℕ → UnramifiedStage F}
    [∀ ℓ, Algebra F (SeparableClosure (P ℓ).K)]
    [∀ ℓ, IsScalarTower F (P ℓ).K (SeparableClosure (P ℓ).K)]
    {π' : ∀ ℓ, UnramifiedQuotient (P ℓ).K Γ} {b' : ∀ ℓ, RegularParameter (π' ℓ) ρ S}
    {m : ℕ} (hm : 0 < m) (hd : L.rowPeriod b ∣ m)
    (hr : ∀ᶠ ℓ in atTop, Nat.Prime ℓ → Module.finrank F (P ℓ).K = degree m ℓ)
    (R : ∀ ℓ, L.ScalarRows b (P ℓ) (b' ℓ)) (i : (trivial h).Row) :
    PrimeDescent (fun ℓ => (R ℓ).upper.positiveRow (b' ℓ) i) (L.positiveRow b i) := by
  have : T2Space (L.data b i).G := rationalPoint_t2Space F (L.Ci i).G
  have : SecondCountableTopology (L.data b i).G :=
    rationalPoint_secondCountableTopology F (L.Ci i).G
  unfold positiveRow
  rw [(L.data b i).positiveValue_eq_of_measures (L.measures b i)
    ((L.Ui i).standardize.family.measures (L.parameter b i))]
  exact (L.Ui i).standardize.positiveValue_descent (L.parameter b i) hm
    ((dvd_mul_left _ _).trans ((L.dvd_rowPeriod b i).trans hd)) hr
    (L.Ui i).standardize_standard (fun ℓ => ((R ℓ).normalized i).standard)
    (fun ℓ => ((R ℓ).row i).comparison)

end StableLieFamily
end Langlands.Endoscopy.Weighted
