import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer.Matching

universe u v w
variable {X A B C : Tests.{u,v}}

/-- Substitute a family of finite coefficient vectors into a row. -/
def substitute {J K : Type v} (k : J → K →₀ ℂ) : (J →₀ ℂ) →ₗ[ℂ] (K →₀ ℂ) :=
  Finsupp.linearCombination ℂ k

theorem expand {J : Type v} (k : J → X.Index →₀ ℂ) (r : J →₀ ℂ) (f : X.Test) :
    Finsupp.linearCombination ℂ X.orbital (substitute k r) f =
      ∑ j ∈ r.support, r j * Finsupp.linearCombination ℂ X.orbital (k j) f := by
  unfold substitute
  rw [Finsupp.linearCombination_apply (R := ℂ) (v := k), Finsupp.sum, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- Coefficients outside the first regular locus will not be used. -/
def extended (m : Matching A B) (j : B.Index) : A.Index →₀ ℂ := by
  classical
  exact if h : j ∈ m.regular then m.coeff ⟨j,h⟩ else 0

/-- Composition on the rows for which the intermediate support is regular. -/
def composite (m : Matching A B) (n : Matching B C) : Matching A C where
  regular := {k | ∃ hk : k ∈ n.regular, ∀ j ∈ (n.coeff ⟨k,hk⟩).support, j ∈ m.regular}
  coeff k := substitute m.extended (n.coeff ⟨k.val,k.property.choose⟩)

variable (m : Matching A B) (n : Matching B C)

theorem composite_apply (k : (m.composite n).regular) (f : A.Test) (g : B.Test)
    (h : ∀ j : m.regular, B.orbital j.val g = m.row j f) :
    (m.composite n).row k f = n.row ⟨k.val,k.property.choose⟩ g := by
  let r := n.coeff ⟨k.val,k.property.choose⟩
  change Finsupp.linearCombination ℂ A.orbital (substitute m.extended r) f =
    Finsupp.linearCombination ℂ B.orbital r g
  rw [expand, Finsupp.linearCombination_apply (R := ℂ) (v := B.orbital), Finsupp.sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  have reg : j ∈ m.regular := k.property.choose_spec j hj
  rw [extended, dite_eq_left reg, LinearMap.smul_apply, smul_eq_mul]
  exact congrArg (r j * ·) (h ⟨j,reg⟩).symm

theorem composite_exists (hm : m.ExistsMatches) (hn : n.ExistsMatches) :
    (m.composite n).ExistsMatches := by
  intro f
  obtain ⟨g, hg⟩ := hm f
  obtain ⟨b, hb⟩ := hn g
  exact ⟨b, fun k => (hb ⟨k.val,k.property.choose⟩).trans (m.composite_apply n k f g hg).symm⟩

variable (X B)

/-- Finitely many source descents contributing to one target. `kernel` gives
the expansion of each descended orbital functional in ambient coordinates. -/
structure SumData where
  Y : Type w
  [finite : Fintype Y]
  localSource : Y → Tests.{u,v}
  middle : Y → Tests.{u,v}
  first : ∀ y, Matching (localSource y) (middle y)
  second : ∀ y, Matching (middle y) B
  standard : ∀ y, (first y).ExistsMatches
  nonstandard : ∀ y, (second y).ExistsMatches
  down : ∀ y, X.Test →ₗ[ℂ] (localSource y).Test
  scalar : Y → ℂˣ
  kernel : ∀ y, (localSource y).Index → X.Index →₀ ℂ

attribute [instance] SumData.finite

namespace SumData
variable {X B} (D : SumData.{u,v,w} X B)

abbrev localRows (y : D.Y) := (D.first y).composite (D.second y)

def rows : Matching X B where
  regular := {i | ∀ y, i ∈ (D.localRows y).regular}
  coeff i := ∑ y, (D.scalar y : ℂ) • substitute (D.kernel y)
    ((D.localRows y).coeff ⟨i.val,i.property y⟩)

/-- Only the local orbital evaluations actually occurring in the composite
row need to be expanded. -/
def Descent : Prop := ∀ (i : D.rows.regular) y,
  ∀ j ∈ ((D.localRows y).coeff ⟨i.val,i.property y⟩).support, ∀ f : X.Test,
    (D.localSource y).orbital j (D.down y f) = Finsupp.linearCombination ℂ X.orbital (D.kernel y j) f

theorem formula (descent : D.Descent) (i : D.rows.regular) (f : X.Test) :
    D.rows.row i f = ∑ y, (D.scalar y : ℂ) * (D.localRows y).row ⟨i.val,i.property y⟩ (D.down y f) := by
  change Finsupp.linearCombination ℂ X.orbital (∑ y, (D.scalar y : ℂ) • substitute (D.kernel y)
    ((D.localRows y).coeff ⟨i.val,i.property y⟩)) f = _
  rw [map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro y _
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, expand]
  apply congrArg ((D.scalar y : ℂ) * ·)
  rw [row, Finsupp.linearCombination_apply (R := ℂ) (v := (D.localSource y).orbital), Finsupp.sum,
    LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  rw [LinearMap.smul_apply, smul_eq_mul, descent i y j hj]

theorem existsMatches (descent : D.Descent) : D.rows.ExistsMatches := by
  intro f
  choose g hg using fun y => composite_exists _ _ (D.standard y) (D.nonstandard y) (D.down y f)
  refine ⟨∑ y, (D.scalar y : ℂ) • g y, fun i => ?_⟩
  rw [map_sum, D.formula descent]
  apply Finset.sum_congr rfl
  intro y _
  rw [map_smul, smul_eq_mul]
  exact congrArg ((D.scalar y : ℂ) * ·) (hg y ⟨i.val,i.property y⟩)

end SumData
end Langlands.Endoscopy.SimultaneousTransfer.Matching
