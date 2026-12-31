import Langlands.Endoscopy.Classification.LocalAubertDiagonal
import Langlands.Endoscopy.Classification.TensorCatalog
import Langlands.Endoscopy.CoTempered.StarInducingFieldProof
import Langlands.Endoscopy.CoTempered.MixedHattedMembers
import Langlands.Endoscopy.Parameter.ParityChangeLift

/-! # The original Arthur parameter in the field coordinates of the packet -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.StarFieldModels
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u v k i g r o t

variable {V : Type t} [Group V] [TopologicalSpace V]
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

private theorem translate_parity (s : QuadraticWeilLift F E) (a : weilSubgroup F E)
    {n : ℕ} (ρ : ARep nonarchimedean (weilSubgroup F E) n) (ε : ℂ) :
    HasParity (s.translate a).aData ρ.val ε ↔ HasParity s.aData ρ.val ε := by
  refine Iff.trans ?_ ((parityChangeLift _ s.aData n ρ.val ((a,1),1)).2 ε)
  apply MixedHattedMembers.hasParity_congr
  · rintro ⟨⟨w,d⟩,b⟩
    change (((s.translate a).action w,d),b) =
      ((a,1),1)⁻¹ * ((s.action w,d),b) * (((a,1),1)⁻¹)⁻¹
    simp [s.translate_action]
  · change (((s.translate a).square,1),1) =
      ((s.square,1),1) * ((s.action a,1),1) * ((a,1),1)
    simp [s.translate_square]

set_option maxHeartbeats 1300000 in
private theorem unitary_parity (base : V ≃ₜ* localWeilGroup F)
    (q : Quadratic V) (s : QuadraticWeilLift F E)
    (e : q.val.ker ≃* ↥(weilSubgroup F E)) (agree : ∀ w, (e w).val = base w.val)
    (hc : Continuous e.symm) {n : ℕ} (ρ : ARep nonarchimedean q.val.ker n)
    (ε : ℂ) (h : HasParity (quadraticAction q) ρ.val ε) :
    HasParity s.aData (transportARep e hc ρ).val ε := by
  let w := q.property.2.1.choose
  have hw : base w ∉ weilSubgroup F E := by
    intro mem
    obtain ⟨z,hz⟩ := e.surjective ⟨base w,mem⟩
    have he : z.val = w := base.injective ((agree z).symm.trans (congrArg Subtype.val hz))
    exact q.property.2.1.choose_spec (show q.val w = 1 by rw [← he]; exact z.property)
  let s₀ : QuadraticWeilLift F E := ⟨s.degree,base w,hw⟩
  obtain ⟨a,ha⟩ := s₀.exists_translate s
  rw [← ha,translate_parity]
  let f := (e.symm.toMonoidHom.prodMap (MonoidHom.id SL₂)).prodMap (MonoidHom.id SL₂)
  refine h.pullback f 1 ?_ (map_one _) (fun _ => Commute.one_left _) ?_
  · rintro ⟨⟨z,d⟩,b⟩
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    change e.symm (s₀.action z) = (MulAut.conjNormal w).symm (e.symm z)
    apply e.injective
    apply Subtype.ext
    rw [e.apply_symm_apply, s₀.action_val, agree, MulAut.conjNormal_symm_apply,
      map_mul, map_mul, map_inv, ← agree, e.apply_symm_apply]
  · rw [one_mul,one_mul]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    apply e.injective
    apply Subtype.ext
    change (e (e.symm s₀.square)).val = _
    rw [e.apply_symm_apply,agree]
    exact (map_pow base w 2).symm

variable {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K}
    {P : StarPlace.{u,t} V} (M : StarFieldModels P B)

/-- Choose a representative satisfying the standard group conditions and
transport it to the common Weil subgroup used by the field models. -/
def parameterRep (x : Key K) :
    ARep nonarchimedean (weilSubgroup P.F P.E) x.G.degree :=
  transportARep (M.models.weil x.G x.field_eq) (M.move x).symm.continuous
    x.ψ.property.choose

theorem parameterRep_class (x : Key K) :
    aClassOf (M.parameterRep x) =
      M.models.parameter x (M.move x).symm.continuous := by
  unfold PacketTable.BlockModels.parameter
  rw [← x.ψ.property.choose_spec.1]
  rfl

theorem parameterRep_tempered (x : Key K) (ht : x.G.Tempered x.ψ) :
    TemperedA (M.parameterRep x) := by
  obtain ⟨ρ,hρ,h⟩ := ht
  obtain ⟨g,hg⟩ := Quotient.exact (hρ.trans x.ψ.property.choose_spec.1.symm)
  intro a
  have ha : g * ρ.val (1,a) = x.ψ.property.choose.val (1,a) * g := hg (1,a)
  rw [h a,mul_one] at ha
  change x.ψ.property.choose.val (((M.models.weil x.G x.field_eq).symm 1,1),a) = 1
  rw [map_one]
  exact mul_right_cancel (ha.symm.trans (one_mul g).symm)

set_option maxHeartbeats 1400000 in
theorem parameterRep_parity (x : Key K) (hn : 0 < x.G.degree)
    (he : K = none ↔ P.lift = none) :
    HasParity (match P.lift with
      | none => ConjugationData.untwisted _
      | some s => s.aData) (M.parameterRep x).val x.G.blockSign := by
  obtain ⟨G,hG,ψ⟩ := x
  cases G with
  | unitary q n =>
    obtain ⟨s,hs⟩ := Option.ne_none_iff_exists'.mp (mt he.mpr (by rw [← hG]; simp [Index.extension]))
    rw [hs]
    let y : Key K := ⟨.unitary q n,hG,ψ⟩
    change HasParity s.aData (M.parameterRep y).val (Index.unitary q n).blockSign
    rw [Index.unitary_blockSign q n (Nat.ne_of_gt hn)]
    exact unitary_parity P.base q s (M.models.weil y.G hG) (M.agrees y)
      (M.move y).symm.continuous ψ.property.choose _ ψ.property.choose_spec.2
  | oddSO n | sp n | evenO n _ _ =>
    rw [he.mp hG.symm]
    let e := M.models.weil _ hG
    let f := (e.symm.toMonoidHom.prodMap (MonoidHom.id SL₂)).prodMap (MonoidHom.id SL₂)
    exact ψ.property.choose_spec.2.1.pullback f 1 (fun _ => rfl)
      (map_one _) (fun _ => Commute.one_left _) (by
        rw [one_mul,one_mul]
        exact map_one f)

end Langlands.Endoscopy.CoTempered.StarFieldModels
