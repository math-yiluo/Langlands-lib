import Langlands.Endoscopy.Classical.OddOrthogonalRationalFlags
import Langlands.Endoscopy.CoTempered.DynamicModel

/-! # Standard odd orthogonal parabolics and their dynamic models -/

noncomputable section
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy
open GroupScheme
universe u

namespace SelfDualBlocks
open GroupScheme.GeneralLinear

/-- Coarsening the ordered weight blocks gives an inclusion of parabolic functors. -/
theorem diagonal_parabolic_le {N : ℕ} (R : CommRingCat.{u}) (e f : Fin N → ℤ)
    (h : ∀ i j, f i < f j → e i < e j) :
    Dynamic.parabolic (diagonalCocharacter (Fin N) R e) ≤
      Dynamic.parabolic (diagonalCocharacter (Fin N) R f) := by
  rw [parabolic_diagonalCocharacter, parabolic_diagonalCocharacter]
  intro T x hx
  rw [mem_blockParabolic] at hx ⊢
  exact fun i j hij => hx i j (h i j hij)

end SelfDualBlocks

namespace SplitBC.OddOrthogonal
open SelfDualBlocks EvenOrthogonal.Cuts

variable (F : Type u) [Field F] [CharZero F] {n : ℕ}
local notation "N" => size Family.oddSO n
local notation "R" => CommRingCat.of F

/-- The complete flag has consecutive integral labels centred at zero. -/
def fullLabel (n : ℕ) (i : Index .oddSO n) : ℤ := (i.val : ℤ) - n

theorem fullLabel_selfDual : IsSelfDual (fullLabel n) := by
  intro i
  have hi := i.isLt
  have hr := Fin.val_rev i
  simp only [fullLabel, size] at hi hr ⊢
  omega

theorem fullLabel_strictMono : StrictMono (fullLabel n) := by
  intro i j h
  unfold fullLabel
  have hij : i.val < j.val := h
  omega

theorem generic_embedding :
    (CommGroupScheme.groupHom (chart F n).ν ≫ (chart F n).i) ≫ embedding F n =
      GroupScheme.GeneralLinear.diagonalCocharacter (Fin N) R (-fullLabel n) := by
  have he : (chart F n).ν = labelWeight F (fullLabel n) := by
    change weights F n (fun i => (n : ℤ) - i.val) = weights F n (fun i => -fullLabel n (row .oddSO i))
    simp only [fullLabel, row, neg_sub]
  rw [he]
  exact label_embedding F fullLabel_selfDual

/-- Every standard isotropic flag parabolic contains the minimal one as a
subgroup functor over the base field. -/
theorem flag_standard (c : EvenOrthogonal.Cuts n) :
    Dynamic.parabolic (CommGroupScheme.groupHom (chart F n).ν ≫ (chart F n).i) ≤
      Dynamic.parabolic (flagHom F c) := by
  have he := label_embedding F (cutLabel_isSelfDual (b := .oddSO) c)
  change flagHom F c ≫ embedding F n = _ at he
  erw [Dynamic.parabolic_eq_comap_of_isClosedSubgroup
      (CommGroupScheme.groupHom (chart F n).ν ≫ (chart F n).i) (embedding F n) (closed F n),
    Dynamic.parabolic_eq_comap_of_isClosedSubgroup (flagHom F c) (embedding F n) (closed F n),
    generic_embedding, he]
  apply SubgroupFunctor.comap_mono
  apply diagonal_parabolic_le
  intro i j h
  have hb := cutLabel_monotone (b := .oddSO) c
  exact neg_lt_neg (fullLabel_strictMono
    (lt_of_not_ge fun hle => (not_lt_of_ge (hb hle)) (neg_lt_neg_iff.mp h)))

theorem chart_rank : Module.finrank ℤ (characterLattice (chart F n).T) = n := by
  have e : characterLattice (chart F n).T ≃ₗ[ℤ] (Fin n → ℤ) :=
    GroupScheme.GeneralLinear.characterCoordEquiv (Fin n) F
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

open scoped Langlands.PadicField.CanonicalLocalField
attribute [local instance] padic_charZero
variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p)

/-- The defining cocharacter and its point comparisons in the single-cut
product coordinates. -/
def dynamicModel (i : Fin n) : (singleLevi K .oddSO i).DynamicModel (realization K n) where
  χ := flagHom K.Carrier (single i)
  pointP y := (flag_membership K (single i) y).1
  pointM y := (flag_membership K (single i) y).2.1
  pointU y := (flag_membership K (single i) y).2.2
  scalar m t h := by
    rw [singleLevi_eval K i m t h]
    rfl

end SplitBC.OddOrthogonal
end Langlands.Endoscopy
