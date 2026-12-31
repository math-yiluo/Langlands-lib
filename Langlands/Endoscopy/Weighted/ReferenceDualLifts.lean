import Langlands.Endoscopy.Weighted.ReferenceGaloisLifts
import Langlands.Endoscopy.TransferFactor.DualTitsTwist

/-! # The absolute dual normalizer for a pinned Weil section -/
noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Weighted.AbsoluteWord.TitsAction.Dual
open Group.RootBase TransferFactor TransferFactor.DualTits Parameter
open LinearAlgebra.RootDatumEllipticDescent
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000

variable {W : Type} [Group W] {n : ℕ} {grp : Subgroup (ComplexGL n × W)}
  {I X Y : Type} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  [Fintype I] [P.IsReduced] {b : P.Base}
  {Γ : Type} [Group Γ] {ρ : Representation ℤ Γ Y} {δ : Γ →* P.Aut}
  {q : W →* Γ} {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
  {x : I → Multiplicative ℂ →* ComplexGL n} {s : W → ComplexGL n}
  (H : TwistData grp P b ρ δ q j x s)

/-- The action on the dual torus in the pinned splitting. -/
def star : W →* P.Aut := MonoidHom.mk' H.aut fun u v => by
  rw [H.aut_mul,← H.omega_mul]
  rfl

omit [Fintype I] [P.IsReduced] in
theorem star_based (w : W) : star H w ∈ basedAutomorphisms P b := by
  intro i
  refine ⟨H.aut_mem_support w i, fun hi => ?_⟩
  have hx := H.aut_mem_support w⁻¹ _ hi
  change (star H w⁻¹).indexEquiv ((star H w).indexEquiv i) ∈ b.support at hx
  rw [map_inv] at hx
  change (star H w).indexEquiv.symm ((star H w).indexEquiv i) ∈ b.support at hx
  rwa [Equiv.symm_apply_apply] at hx

theorem based (w : W) : basedProj b (δ (q w)) = star H w := by
  apply eq_of_mem_based b (basedProj_mem b _) (star_based H w)
  have h : δ (q w) * (star H w)⁻¹ = (H.omega w).val := by
    change _ * (((H.omega w)⁻¹ : P.weylGroup).val * δ (q w))⁻¹ = _
    rw [mul_inv_rev,Subgroup.coe_inv,inv_inv,← mul_assoc,mul_inv_cancel,one_mul]
  have hx := P.weylGroup.mul_mem (basedProj_mul_inv_mem b (δ (q w)))
    (show δ (q w) * (star H w)⁻¹ ∈ P.weylGroup from h.symm ▸ (H.omega w).property)
  rwa [mul_assoc,inv_mul_cancel_left] at hx

theorem part_eq (w : W) : part b (δ (q w)) = H.omega w := by
  apply Subtype.ext
  change δ (q w) * (basedProj b (δ (q w)))⁻¹ = _
  rw [based H]
  change _ * (((H.omega w)⁻¹ : P.weylGroup).val * δ (q w))⁻¹ = _
  rw [mul_inv_rev,Subgroup.coe_inv,inv_inv,← mul_assoc,mul_inv_cancel,one_mul]

def pull : W →* compatible b (star H) :=
  pair b (star H) (δ.comp q) (MonoidHom.id W) (based H)

/-- Conjugation by the pinned matrix of the Weil element. -/
@[instance_reducible] def action : MulDistribMulAction W (ComplexGL n) :=
  MulDistribMulAction.compHom _ (MulAut.conj.comp (MonoidHom.mk' s H.splitting.section_mul))

@[instance_reducible] def extended : MulDistribMulAction (compatible b (star H)) (ComplexGL n) := by
  let := action H
  exact MulDistribMulAction.compHom _ (coeffMap b (star H))

def lifts : let := extended H
    Lifts (G := ComplexGL n) (U := Multiplicative Y →* ℂˣ) b (rootMap b (star H)) := by
  let := extended H
  refine dual _ (embedWeyl b (star H)) (fun _ => rfl) H.lifts H.splitting.root_hom ?_
  intro g
  refine ⟨s g.val.2,g.val.2,H.splitting.section_mem _,fun _ => rfl,?_,?_⟩
  · have hg : basedProj b (rootMap b (star H) g) = H.aut g.val.2 := g.property
    rw [hg]
    exact H.conj_section _
  · have hg : basedProj b (rootMap b (star H) g) = H.aut g.val.2 := g.property
    rw [hg]
    exact fun a ha => (H.conj_root _ ha).2

theorem rep_eq (w : W) : let := extended H
    (lifts H).rep (pull H w) = H.lift w := by
  change tits H.lifts (part b (δ (q w))) = _
  rw [part_eq H]
  rfl

/-- The absolute dual word evaluates to the prescribed Tits representative
of the Weyl twist, before appending the matrix of the pinned splitting. -/
def absolute : let := action H
    AbsoluteWord I H.lift := by
  let := action H
  let := extended H
  exact { L := compatible b (star H), G := ComplexGL n, U := Multiplicative Y →* ℂˣ
          o := orientation b (rootMap b (star H)), j := j, word := (lifts H).rep
          pull := pull H, m := MonoidHom.id _, equiv := fun _ _ => rfl, agrees := rep_eq H }

theorem absolute_law : let := action H
    (absolute H).Law (fun i => tensorPoint P.toLinearMap (-1) (P.root i)) := by
  let := extended H
  exact (lifts H).law

def absolute_tits : let := action H
    (absolute H).TitsData := by
  let := action H
  let := extended H
  refine TitsData.ofReduced (u := absolute H) (b := b) ?_ (simpleTits H.lifts) ?_
  · let f := rootMap b (star H)
    exact { e := Equiv.refl _, positive := fun _ => Iff.rfl
            w := fun k => part b (f k), star := fun k => (basedProj b (f k)).indexEquiv
            based := fun g => isPos_indexEquiv_iff b _ (fun a ha => (basedProj_mem b (f g) a).mp ha)
            action := on_index b f }
  · intro k l hl he
    change tits H.lifts (part b (rootMap b (star H) k)) = _
    change _ = part b (rootMap b (star H) k) at hl
    rw [← hl]
    exact tits_eq H.lifts he

/-- The defect on this absolute section, in the dual torus before applying
its matrix embedding. -/
def defect (u v : W) : Multiplicative Y →* ℂˣ :=
  let o := orientation b (rootMap b (star H))
  o.signs.defect (fun i => tensorPoint P.toLinearMap (-1) (P.root i.val)) (pull H u) (pull H v)

theorem defect_eq (u v : W) : defect H u v =
    titsSign b (H.omega u) (weylConj P (H.aut u) (H.omega v)) := by
  let := extended H
  have hh := (lifts H).law.product (pull H u) (pull H v)
  rw [← map_mul,rep_eq H,rep_eq H,rep_eq H] at hh
  change H.lift u * (s u * H.lift v * (s u)⁻¹) = j (defect H u v) * H.lift (u * v) at hh
  apply H.splitting.injective
  apply mul_right_cancel (b := H.lift (u * v) * s (u * v))
  rw [← H.lift_mul_lift,← mul_assoc,← hh,H.splitting.section_mul]
  group

theorem defect_roots (u v : W) : defect H u v =
    ∏ i ∈ Finset.univ.filter (fun i => b.IsPos i ∧ ¬b.IsPos ((δ (q u)⁻¹).indexEquiv i) ∧
      b.IsPos ((δ (q u * q v)⁻¹).indexEquiv i)), tensorPoint P.toLinearMap (-1) (P.root i) :=
  (defect_eq H u v).trans (H.titsSign_eq u v)
end Langlands.Endoscopy.Weighted.AbsoluteWord.TitsAction.Dual
