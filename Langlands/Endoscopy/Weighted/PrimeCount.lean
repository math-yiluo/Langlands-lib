import Langlands.Endoscopy.Weighted.TranslationFrobenius
import Langlands.Endoscopy.Weighted.PrimeDegree

/-! # Prime congruences for normalized orbital counts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Function MulAction QuotientIntegration ActionOrbital Filter
open scoped ENNReal

namespace LieSumData
variable {F F' : Type*} [Field F] [Field F'] {D : LieSumData F} {D' : LieSumData F'}
  {c : D.C} {c' : D'.C}

/-- A compact open subgroup and the maximal compact in the centralizer,
with a compact bound for the support in the left quotient. -/
structure UnitCosets (D : LieSumData F) (c : D.C) where
  K : OpenSubgroup D.G
  T : Subgroup (stabilizer D.G (D.point c))
  compact : IsCompact (K : Set D.G)
  compactT : IsCompact (T : Set (stabilizer D.G (D.point c)))
  maximal : ∀ J : Subgroup (stabilizer D.G (D.point c)),
    IsCompact (J : Set (stabilizer D.G (D.point c))) → J ≤ T
  right : ∀ g k : D.G, k ∈ K → D.weightedUnit c (Quotient.mk _ (g * k)) =
    D.weightedUnit c (Quotient.mk _ g)
  bound : ∃ S, IsCompact S ∧ support (D.weightedUnit c) ⊆ S

namespace UnitCosets
variable (P : D.UnitCosets c) (Q : D'.UnitCosets c')

def weight (x : D.G ⧸ P.K.toSubgroup) : ℝ :=
  D.weightedUnit c (leftQuotientMap _ x.out)

theorem weight_mk (g : D.G) : P.weight g = D.weightedUnit c (leftQuotientMap _ g) := by
  have hm : g⁻¹ * (g : D.G ⧸ P.K.toSubgroup).out ∈ P.K.toSubgroup :=
    QuotientGroup.eq.mp (Quotient.out_eq _).symm
  have h := P.right g _ hm
  rw [mul_inv_cancel_left] at h
  exact h

def count : ℂ := (D.weightedCount c P.K P.T).toReal

variable {Λ : Type*} [Group Λ]

theorem weight_project (L : TranslationLattice P.T Λ) (x : D.G ⧸ P.K.toSubgroup) :
    L.weight P.K.toSubgroup (D.weightedUnit c) (L.project P.K.toSubgroup x) = P.weight x := by
  induction x using QuotientGroup.induction_on with | _ g =>
  rw [P.weight_mk]
  exact L.weight_mk _ _ P.right g

theorem finite (L : TranslationLattice P.T Λ) :
    (support (L.weight P.K.toSubgroup (D.weightedUnit c))).Finite := by
  obtain ⟨S, hs, hw⟩ := P.bound
  exact L.finite_support P.K (D.closed c) P.compact P.compactT P.maximal _ hs hw

/-- A comparison on cosets with a common translation group. -/
structure Comparison (n : ℕ) (B : Submodule ℤ ℂ) (Λ : Type*) [Group Λ] where
  base : TranslationLattice P.T Λ
  ext : TranslationLattice Q.T Λ
  lift : base.FrobeniusLift P.K.toSubgroup ext Q.K.toSubgroup n
  invariant : ∀ y, Q.weight (lift.σ y) = Q.weight y
  restrict : ∀ x, P.weight x = Q.weight (lift.embed x)
  mem : ∀ y, (Q.weight y : ℂ) ∈ B

variable {P Q} {ℓ r : ℕ} {B : Submodule ℤ ℂ}

theorem Comparison.error (A : P.Comparison Q (ℓ ^ r) B Λ) (hp : ℓ.Prime) :
    ∃ b ∈ B, Q.count - P.count = ℓ • b := by
  let := (P.finite A.base).fintype
  let := (Q.finite A.ext).fintype
  rw [count, count, D'.weightedCount_eq_sum c' Q.K A.ext Q.compact Q.compactT Q.maximal,
    D.weightedCount_eq_sum c P.K A.base P.compact P.compactT P.maximal]
  refine A.lift.error hp (TranslationLattice.stabilizer_le Q.K (D'.closed c') Q.compact Q.maximal)
    Q.maximal _ _ ?_ ?_ ?_
  · intro y
    rw [Q.weight_project, Q.weight_project, A.invariant]
  · intro x
    rw [P.weight_project, Q.weight_project, A.restrict]
  · intro y
    rw [Q.weight_project]
    exact A.mem y

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Mass one on the compact open and on the largest compact subgroup of the
centralizer, with the separation and countability used by the count formula. -/
structure Normalized (P : D.UnitCosets c) (μ : D.Measures) : Prop where
  separated : T2Space D.G
  second : SecondCountableTopology D.G
  group : D.dg (P.K : Set D.G) = 1
  centralizer : μ.dt c (P.T : Set (stabilizer D.G (D.point c))) = 1

/-- The two Haar normalizations identify this count times the
half-discriminant with the normalized integral. -/
theorem Normalized.unitTerm_eq {μ : D.Measures} (h : P.Normalized μ) :
    D.unitTerm μ c = (lieDiscriminantFactor F (D.point c) : ℂ) * P.count := by
  have := h.separated
  have := h.second
  exact D.unitTerm_eq_count c μ P.K P.compact h.group P.T P.compactT P.maximal h.centralizer P.right

end UnitCosets
end LieSumData

namespace PrimeDescent
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ}

/-- Descent of the square root for a family of field elements with unchanged
order and the prescribed residue cardinalities, including order infinity. -/
theorem sqrt_absoluteValue (m : ℕ) (x : F) {E : ℕ → Type*} [∀ ℓ, Field (E ℓ)]
    [∀ ℓ, ValuativeRel (E ℓ)] [∀ ℓ, TopologicalSpace (E ℓ)]
    [∀ ℓ, IsNonarchimedeanLocalField (E ℓ)] (y : ∀ ℓ, E ℓ)
    (h : ∀ᶠ ℓ in atTop, Nat.Prime ℓ →
      LocalField.residueCardinality (E ℓ) = LocalField.residueCardinality F ^ degree m ℓ ∧
      FML.ord (E ℓ) (y ℓ) = FML.ord F x) :
    PrimeDescent (fun ℓ => (Real.sqrt (LocalField.residueNormalizedAbsoluteValue (E ℓ) (y ℓ)) : ℂ))
      (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F x) : ℂ) := by
  by_cases hx : x = 0
  · subst x
    apply (const _).congr
    filter_upwards [h] with ℓ h hp
    have hy : y ℓ = 0 := (FML.ord_eq_top_iff (E ℓ)).mp
      ((h hp).2.trans ((FML.ord_eq_top_iff F).mpr rfl))
    simp [hy]
  · let d := -WithZero.log (FML.normalizedMultiplicativeValuation F x)
    have hd : FML.ord F x = (d : WithTop ℤ) := FML.ord_of_ne_zero F hx
    rw [LocalField.residueNormalizedAbsoluteValue_of_ord_eq F hd]
    apply (sqrt_zpow m (lt_trans Nat.zero_lt_one (LocalField.residueCardinality_gt_one F)) (-d)).congr
    filter_upwards [h] with ℓ h hp
    rw [LocalField.residueNormalizedAbsoluteValue_of_ord_eq (E ℓ) ((h hp).2.trans hd), (h hp).1]

variable {E : ℕ → Type*} [∀ ℓ, Field (E ℓ)] [∀ ℓ, ValuativeRel (E ℓ)]
  [∀ ℓ, TopologicalSpace (E ℓ)] [∀ ℓ, IsNonarchimedeanLocalField (E ℓ)]
  {D : LieSumData F} {μ : D.Measures} {A : ∀ ℓ, LieSumData (E ℓ)}
  {ν : ∀ ℓ, (A ℓ).Measures}

theorem unitTerm {c : D.C} {a : ∀ ℓ, (A ℓ).C} {P : D.UnitCosets c}
    {Λ : Type*} [Group Λ] {B : Submodule ℤ ℂ}
    (hP : P.Normalized μ) (hB : B.FG)
    (hd : ∀ᶠ ℓ in atTop, Nat.Prime ℓ →
      LocalField.residueCardinality (E ℓ) = LocalField.residueCardinality F ^ degree m ℓ ∧
      FML.ord (E ℓ) (lieDiscriminant (E ℓ) ((A ℓ).point (a ℓ))) =
        FML.ord F (lieDiscriminant F (D.point c)))
    (h : ∀ᶠ ℓ in atTop, Nat.Prime ℓ → ∃ Q : (A ℓ).UnitCosets (a ℓ),
      Q.Normalized (ν ℓ) ∧ Nonempty (P.Comparison Q (degree m ℓ) B Λ)) :
    PrimeDescent (fun ℓ => (A ℓ).unitTerm (ν ℓ) (a ℓ)) (D.unitTerm μ c) := by
  let d (ℓ : ℕ) := (lieDiscriminantFactor (E ℓ) ((A ℓ).point (a ℓ)) : ℂ)
  have hf : PrimeDescent d (lieDiscriminantFactor F (D.point c) : ℂ) :=
    sqrt_absoluteValue m _ (E := E) (fun ℓ => lieDiscriminant (E ℓ) ((A ℓ).point (a ℓ))) hd
  have hc : ∀ᶠ ℓ in atTop, Nat.Prime ℓ → ∃ z : ℂ,
      (A ℓ).unitTerm (ν ℓ) (a ℓ) = d ℓ * z ∧ ∃ b ∈ B, z - P.count = ℓ • b := by
    filter_upwards [h] with ℓ h hp
    obtain ⟨Q, hQ, ⟨R⟩⟩ := h hp
    exact ⟨Q.count, hQ.unitTerm_eq, R.error hp⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  choose! z hz using hN
  have hg : PrimeDescent z P.count := by
    refine ⟨B, hB, ?_⟩
    filter_upwards [eventually_ge_atTop N] with ℓ hl hp
    exact ⟨1, Nat.coprime_one_right _, by rw [one_smul]; exact (hz ℓ hl hp).2⟩
  rw [hP.unitTerm_eq]
  apply (hf.mul hg).congr
  filter_upwards [eventually_ge_atTop N] with ℓ hl hp using (hz ℓ hl hp).1.symm

theorem value {w : D.C → ℂ} {w' : ∀ ℓ, (A ℓ).C → ℂ}
    (e : ∀ ℓ, D.C ≃ (A ℓ).C)
    (hw : ∀ᶠ ℓ in atTop, Nat.Prime ℓ → ∀ c, w c = w' ℓ (e ℓ c))
    (h : ∀ c, PrimeDescent (fun ℓ => (A ℓ).unitTerm (ν ℓ) (e ℓ c)) (D.unitTerm μ c)) :
    PrimeDescent (fun ℓ => (A ℓ).value (ν ℓ) (w' ℓ)) (D.value μ w) := by
  let := Fintype.ofFinite D.C
  let f (ℓ : ℕ) (c : D.C) := w c * (A ℓ).unitTerm (ν ℓ) (e ℓ c)
  let x (c : D.C) := w c * D.unitTerm μ c
  have hs := sum (f := f) (x := x) (fun c => (h c).mul_left (w c))
  apply hs.congr
  filter_upwards [hw] with ℓ hl hp
  let := Fintype.ofFinite (A ℓ).C
  exact Fintype.sum_equiv (e ℓ) (f ℓ) (fun i => w' ℓ i * (A ℓ).unitTerm (ν ℓ) i)
    (fun c => congrArg (· * _) (hl hp c))

end PrimeDescent
end Langlands.Endoscopy.Weighted
