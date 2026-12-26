import Langlands.Endoscopy.Weighted.SignedChangeBoundary
import Langlands.Endoscopy.Weighted.SectionRestriction

/-! # Changing the chamber of a normalizer section -/
noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Weighted.RootSigns

variable {H I U J : Type*} [Group H] [Fintype I] [CommGroup U] [Group J]
  (s : RootSigns H I) (b : I → Bool) (t : I → U)

/-- Change of section measured on the original positive labels. -/
def sectionChange (g : H) : U :=
  ∏ i, changeLabel (b i) (b (s.back g i)) (s.neg g i) (t i)

theorem map_changeLabel {J : Type*} [Group J] (j : U →* J) (b c n : Bool) (u : U) :
    j (changeLabel b c n u) =
      if b then (if c then 1 else if n then (j u)⁻¹ else 1)
      else (if c then (if n then 1 else j u) else 1) := by
  simp only [changeLabel,apply_ite j,map_inv,map_one]

theorem sectionChange_div (t' : I → U) (g : H) : s.sectionChange b (t / t') g =
    s.sectionChange b t g / s.sectionChange b t' g := by
  unfold sectionChange
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.div_apply,changeLabel]
  split_ifs <;> simp [div_eq_mul_inv,mul_comm]

omit [Fintype I] in
theorem neg_preimage (l : H) (i : I) : s.neg l (s.perm l i) = s.neg l⁻¹ i := by
  have h := s.mul l⁻¹ l i
  rw [inv_mul_cancel,s.one,map_inv] at h
  change false = xor (s.neg l⁻¹ i) (s.neg l (s.perm l i)) at h
  cases h₁ : s.neg l⁻¹ i <;> cases h₂ : s.neg l (s.perm l i) <;> simp_all

/-- The change from the inverse of a lifted chamber element is the
quotient of the two Tits defects in the intertwining relation. -/
theorem sectionChange_defect (l g k : H) (hk : k * l = l * g) :
    s.sectionChange (s.neg l⁻¹) (t ∘ s.perm l) g * s.defect t l g = s.defect t k l := by
  unfold sectionChange defect
  rw [← Equiv.prod_comp (s.perm l) (fun i => if s.neg l i && s.neg g (s.back l i) then t i else 1),
    ← Equiv.prod_comp (s.perm l) (fun i => if s.neg k i && s.neg l (s.back k i) then t i else 1),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have he : s.back k (s.perm l i) = s.perm l (s.back g i) := by
    apply (s.perm l).symm.injective
    change s.back l (s.back k (s.perm l i)) = _
    rw [← s.back_mul,hk,s.back_mul]
    simp [back]
  have hn := s.mul k l (s.perm l i)
  rw [hk,s.mul,s.neg_preimage] at hn
  change xor (s.neg l⁻¹ i) (s.neg g (s.back l (s.perm l i))) =
    xor (s.neg k (s.perm l i)) (s.neg l (s.back k (s.perm l i))) at hn
  have hb : s.back l (s.perm l i) = i := (s.perm l).symm_apply_apply _
  rw [he,hb,s.neg_preimage] at hn
  rw [he,hb,s.neg_preimage,s.neg_preimage,Function.comp_apply]
  cases h₁ : s.neg l⁻¹ i <;> cases h₂ : s.neg l⁻¹ (s.back g i) <;>
    cases h₃ : s.neg g i <;> cases h₄ : s.neg k (s.perm l i) <;>
    simp [h₁,h₂,h₃,h₄,changeLabel] at hn ⊢

namespace Section
variable [MulDistribMulAction H J] {s t} {j : U →* J} {n : H → J} (d : s.Section t j n)
include d

theorem move_change (l g : H) : n l * l • j (s.sectionChange b t g) =
    j (s.sectionChange b (t ∘ s.perm l) g) * n l := by
  rw [← mul_inv_eq_iff_eq_mul]
  let f := (MulAut.conj (n l)).toMonoidHom.comp
    (((MulDistribMulAction.toMulAut H J) l).toMonoidHom.comp j)
  change f (s.sectionChange b t g) = _
  have hf (i : I) : f (t i) = j (t (s.perm l i)) := mul_inv_eq_iff_eq_mul.mpr (d.transport l i)
  unfold sectionChange
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,map_mul,map_mul,ih]
    simp only [Function.comp_apply,map_changeLabel,hf]

theorem intertwine (l g k : H) (hk : k * l = l * g) :
    n l * l • (j (s.sectionChange (s.neg l⁻¹) t g) * n g) = n k * k • n l := by
  rw [smul_mul',← mul_assoc,d.move_change,mul_assoc,d.product,d.product,← mul_assoc,
    ← map_mul,s.sectionChange_defect t l g k hk,hk]

end Section

variable {G : Type*} [Group G] [MulDistribMulAction G J] {q : RootSigns G I} {n : G → J}
namespace Restriction
variable (p : q.Restriction n)

/-- Both choices of positive roots come from common directions, also
when evaluated at the preimage under the given element. -/
def Chamber (b : I → Bool) (l : p.H) : Prop :=
  (∀ i, p.abs.neg l⁻¹ i = b (p.index i)) ∧
  ∀ g i, p.abs.neg l⁻¹ (p.abs.back (p.pull g) i) = b (q.back g (p.index i))

omit [Fintype I] in
theorem chamber_pull (h : G) : p.Chamber (q.neg h⁻¹) (p.pull h) := by
  rw [Chamber,← map_inv]
  exact ⟨p.signs h⁻¹,fun g i => p.twice g h⁻¹ i⟩

theorem group_change {l : p.H} (hc : p.Chamber b l) (g : G) :
    p.abs.sectionChange (p.abs.neg l⁻¹) p.label (p.pull g) = q.sectionChange b p.fibre g := by
  unfold sectionChange
  rw [← Finset.prod_fiberwise Finset.univ p.index]
  refine Finset.prod_congr rfl fun i _ => ?_
  have he : ∀ j ∈ Finset.univ.filter (fun j => p.index j = i),
      changeLabel (p.abs.neg l⁻¹ j) (p.abs.neg l⁻¹ (p.abs.back (p.pull g) j))
        (p.abs.neg (p.pull g) j) (p.label j) =
          changeLabel (b i) (b (q.back g i)) (q.neg g i) (p.label j) := by
    intro j hj
    rw [hc.2,hc.1,p.signs,(Finset.mem_filter.mp hj).2]
  rw [Finset.prod_congr rfl he]
  unfold changeLabel fibre
  split_ifs <;> simp [Finset.prod_inv_distrib]

variable {M : Type*} [CommGroup M] {j : M →* J} {a : I → M}

theorem map_change (hf : p.Labels j a) {l : p.H} (hc : p.Chamber b l) (g : G) :
    p.map (p.torus (p.abs.sectionChange (p.abs.neg l⁻¹) p.label (p.pull g))) =
      j (q.sectionChange b a g) := by
  rw [p.group_change b hc]
  unfold sectionChange
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,map_mul p.torus,map_mul,map_mul,ih]
    congr 1
    unfold changeLabel
    split_ifs <;> simp [hf i]

/-- Transport the word in the changed chamber even if the chamber element
itself is not in the image of the common acting group. -/
theorem changed_word (hf : p.Labels j a) {l : p.H} (hc : p.Chamber b l) (g : G)
    (k : p.H) (hk : k * l = l * p.pull g) :
    j (q.sectionChange b a g) * n g =
      p.map (l⁻¹ • ((p.word l)⁻¹ * (p.word k * k • p.word l))) := by
  rw [← p.sectionLaw.intertwine l _ k hk,inv_mul_cancel_left,inv_smul_smul,map_mul,
    p.agrees,p.map_change b hf hc]

/-- Evaluate the conjugated element in the absolute section, then carry
the word back to the original coordinates. -/
def inChamber (l : p.H) (g : G) : J :=
  let k := l * p.pull g * l⁻¹
  p.map (l⁻¹ • ((p.word l)⁻¹ * (p.word k * k • p.word l)))

theorem inChamber_eq (hf : p.Labels j a) {l : p.H} (hc : p.Chamber b l) (g : G) :
    p.inChamber l g = j (q.sectionChange b a g) * n g :=
  (p.changed_word b hf hc g _ (inv_mul_cancel_right _ _)).symm

end Restriction

namespace Coordinates
open Principal
variable {K V : Type*} [CommGroup K] [CommGroup V] {s} {C : TorusComplex H U V}
  {δ : H →* MulAut K} (r : s.Coordinates δ C)

theorem wordChange_eq (A B : I → K) (g : H) :
    r.wordChange b (A / B) g =
      s.sectionChange b (fun i => r.coroot i (A i)) g /
        s.sectionChange b (fun i => r.coroot i (B i)) g := by
  rw [← sectionChange_div]
  unfold wordChange sectionChange
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.div_apply,map_changeLabel,map_div]
  rfl

end Coordinates
end Langlands.Endoscopy.Weighted.RootSigns

namespace Langlands.Endoscopy.Weighted.WeylCup.SignedAction.Words
open Principal
variable {G Γ : Type} {I K U V J : Type*} [Group G] [CommGroup K] [CommGroup U] [CommGroup V]
  [Group Γ] [Fintype I] [Group J] [MulDistribMulAction G J]
  {C : TorusComplex G U V} {a : G →* MulAut K} {s : RootSigns G I}
  {L : SignedAction Γ s} {r : s.Coordinates a C} {j : U →* J} {n m : G → J}
  {g : J} {v : V} {A B : I → K} (w : L.Words r j n m g v A B)

/-- The residual cochain after reorientation is the ratio of the two
transported normalizer words. The chamber elements may be different. -/
theorem ratio_change (b : I → Bool) (p : s.Restriction n) (q : s.Restriction m)
    (hp : p.Labels j (fun i => r.coroot i (A i)))
    (hq : q.Labels ((MulAut.conj g⁻¹).toMonoidHom.comp j) (fun i => r.coroot i (B i)))
    {l : p.H} {k : q.H} (hl : p.Chamber b l) (hk : q.Chamber b k) (h : G) :
    j (r.wordChange b (A / B) h * w.y h) =
      normalizerRatio h (p.inChamber l h) (q.inChamber k h) g := by
  rw [p.inChamber_eq b hp hl,q.inChamber_eq b hq hk,r.wordChange_eq,div_eq_mul_inv,
    mul_right_comm,map_mul,map_mul,map_inv,w.ratio]
  simp only [normalizerRatio,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_apply]
  group

end Langlands.Endoscopy.Weighted.WeylCup.SignedAction.Words
