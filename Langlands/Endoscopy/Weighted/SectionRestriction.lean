import Langlands.Endoscopy.Weighted.SignedSection
import Langlands.Endoscopy.Weighted.WordPlacement

/-! # Restricting two normalizer sections to common root directions -/
noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Weighted
open Principal

namespace RootSigns
variable {Λ I J : Type*} [Group Λ] [Group J] [MulDistribMulAction Λ J]
  (s : RootSigns Λ I) (n : Λ → J)

/-- The absolute section may be defined on a larger acting group and
take values in a different normalizer. Several positive roots, or none,
may lie above a common direction. -/
structure Restriction where
  H : Type*
  [groupH : Group H]
  G : Type*
  [groupG : Group G]
  [action : MulDistribMulAction H G]
  T : Type*
  [groupT : CommGroup T]
  R : Type*
  [finiteR : Fintype R]
  abs : RootSigns H R
  torus : T →* G
  label : R → T
  word : H → G
  sectionLaw : abs.Section label torus word
  pull : Λ →* H
  map : G →* J
  equiv : ∀ h x, map (pull h • x) = h • map x
  agrees : ∀ h, map (word (pull h)) = n h
  index : R → I
  signs : ∀ h i, abs.neg (pull h) i = s.neg h (index i)

attribute [instance] Restriction.groupH Restriction.groupG Restriction.action
  Restriction.groupT Restriction.finiteR

namespace Restriction
variable {s n} (p : s.Restriction n)

def fibre (i : I) : p.T := ∏ b with p.index b = i, p.label b

theorem twice (h k : Λ) (b : p.R) :
    p.abs.neg (p.pull k) (p.abs.back (p.pull h) b) =
      s.neg k (s.back h (p.index b)) := by
  have e := p.signs (h * k) b
  rw [map_mul, p.abs.mul, s.mul, p.signs] at e
  cases s.neg h (p.index b) <;> simpa [back] using e

variable [Fintype I]

theorem group_defect (h k : Λ) :
    p.abs.defect p.label (p.pull h) (p.pull k) = s.defect p.fibre h k := by
  unfold defect
  rw [← Finset.prod_fiberwise Finset.univ p.index]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp_rw [p.twice, p.signs]
  split
  · rename_i he
    refine Finset.prod_congr rfl fun b hb => ?_
    rw [(Finset.mem_filter.mp hb).2, ite_eq_left he]
  · rename_i he
    refine Finset.prod_eq_one fun b hb => ?_
    rw [(Finset.mem_filter.mp hb).2, ite_eq_right he]

variable {M : Type*} [CommGroup M] (j : M →* J) (a : I → M)

/-- Compare only the product on each fibre, in the target normalizer. -/
def Labels : Prop := ∀ i, p.map (p.torus (p.fibre i)) = j (a i)

theorem product (hf : p.Labels j a) (h k : Λ) :
    n h * h • n k = j (s.defect a h k) * n (h * k) := by
  have e := congrArg p.map (p.sectionLaw.product (p.pull h) (p.pull k))
  rw [map_mul, map_mul, p.equiv, p.agrees, p.agrees, ← map_mul p.pull, p.agrees,
    p.group_defect] at e
  rw [e]
  congr 1
  unfold defect
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, map_mul p.torus, map_mul, map_mul, ih]
    congr 1
    split
    · exact hf i
    · simp

end Restriction
end RootSigns

namespace WeylCup.Normalizers.Alignment

variable {Λ Γ : Type} [Group Λ] [Group Γ] {J J' Y M N : Type*} [Group J] [Group J']
  [CommGroup M] [CommGroup N] {Z : TorusComplex Λ M N} {π : J →* J'}
  [MulDistribMulAction Λ J] {B : TwistedSpace J' Y} {T : TwistedCoordinates Z B π}
  [MulAction Λ Y] {A : Normalizers T} {y : Y} {v : N} (d : A.Alignment y v)
  {I K : Type*} [Fintype I] [CommGroup K] {s : RootSigns Λ I}
  {δ : Λ →* MulAut K} (r : s.Coordinates δ Z) (P : SignedAction Γ s) (a b : I → K)

/-- With the two sections aligned, matching their fibre labels supplies
the signed word input for every generator. -/
def ofSections (p : s.Restriction A.ambient) (q : s.Restriction A.lie)
    (hp : p.Labels T.j (fun i => r.coroot i (a i)))
    (hq : q.Labels ((MulAut.conj A.g⁻¹).toMonoidHom.comp T.j) (fun i => r.coroot i (b i))) :
    P.Words r T.j A.ambient A.lie A.g v a b :=
  d.words r P a b (fun h k _ => p.product _ _ hp h k) (fun h k _ => by
    have e := q.product _ _ hq h k
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at e
    exact e)

end WeylCup.Normalizers.Alignment
end Langlands.Endoscopy.Weighted
