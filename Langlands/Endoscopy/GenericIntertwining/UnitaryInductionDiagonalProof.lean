import Langlands.Endoscopy.GenericIntertwining.UnitaryInductionDiagonal
import Langlands.Endoscopy.Classical.ReflectionInduction
import Mathlib.Data.Fin.Tuple.Sort

/-! # Triangular forms by evaluation on two cosets -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open ArtinBlocks Representation
open scoped Classical

universe u v
namespace UnitaryBlocks.Induction

variable {ι : Type}

private theorem sort {V : Type v} [AddCommGroup V] [Module ℂ V] {T : Type} (A : Module.End ℂ V)
    (s : Finset T) (d : ↥s → ℂ) (f : ι ≃ ↥s)
    (h : TriangularCoordinates A (fun i => d (f i))) : DiagonalOn A s d := by
  obtain ⟨h,r,hs⟩ := h
  let b := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm.trans f.symm
  let g := (Tuple.sort (h ∘ b)).trans b
  let a := r.trans (LinearEquiv.funCongrLeft ℂ ℂ g)
  let B := (Pi.basisFun ℂ (Fin s.card)).map a.symm
  have hr (x : V) (i : Fin s.card) : B.repr x i = r x (g i) := by
    rw [Module.Basis.map_repr,LinearEquiv.trans_apply,LinearEquiv.symm_symm,Pi.basisFun_repr]
    rfl
  have entry (i j : Fin s.card) (hji : j ≤ i) :
      LinearMap.toMatrix B B A i j = d (f (g i)) * (Pi.single j 1 : Fin s.card → ℂ) i := by
    have hj (k : Fin s.card) : r (B j) (g k) = (Pi.single j 1 : Fin s.card → ℂ) k := by
      rw [← hr,Module.Basis.repr_self]
      simp [Finsupp.single_apply,Pi.single_apply,eq_comm]
    rw [LinearMap.toMatrix_apply,hr,hs,hj]
    intro l hl
    obtain ⟨k,rfl⟩ := g.surjective l
    have hle : h (g j) ≤ h (g i) := Tuple.monotone_sort (h ∘ b) hji
    have hne : k ≠ j := by rintro rfl; exact hl.not_ge hle
    rw [hj,Pi.single_eq_of_ne hne]
  refine ⟨g.trans f,B,?_,?_⟩
  · intro i j hji
    change j < i at hji
    rw [entry i j hji.le,Pi.single_eq_of_ne (ne_of_gt hji),mul_zero]
  · intro i
    rw [entry i i le_rfl,Pi.single_eq_same,mul_one]
    rfl

private def copies : ((ι → ℂ) × (ι → ℂ)) ≃ₗ[ℂ] (Bool × ι → ℂ) where
  toFun v j := if j.1 then v.2 j.2 else v.1 j.2
  invFun y := (fun i => y (false,i),fun i => y (true,i))
  left_inv _ := rfl
  right_inv y := by funext j; rcases j with ⟨_|_,i⟩ <;> rfl
  map_add' x y := by funext j; rcases j with ⟨_|_,i⟩ <;> rfl
  map_smul' c x := by funext j; rcases j with ⟨_|_,i⟩ <;> rfl

private def exchange (a : ι → ℂˣ) : ((ι → ℂ) × (ι → ℂ)) ≃ₗ[ℂ] ((ι → ℂ) × (ι → ℂ)) where
  toFun v := (fun i => (a i : ℂ) * v.1 i + v.2 i,fun i => (a i : ℂ) * v.1 i - v.2 i)
  invFun z := (fun i => (z.1 i + z.2 i) / (2 * (a i : ℂ)),fun i => (z.1 i - z.2 i) / 2)
  left_inv v := by
    ext i <;> dsimp <;> field_simp <;> ring
  right_inv z := by
    ext i <;> dsimp <;> field_simp <;> ring
  map_add' x y := by ext i <;> simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply] <;> ring
  map_smul' c x := by ext i <;> simp [smul_eq_mul] <;> ring

variable {G : Type u} [Group G] {H : Subgroup G} [H.FiniteIndex] (hi : H.index = 2)
  (V : FiniteRepresentation.{0,u,v} ℂ H) {s w : G}

private def evalTwo (hi : H.index = 2) (V : FiniteRepresentation.{0,u,v} ℂ H) (hs : s ∉ H) :
    (FiniteRepresentation.induce H V) ≃ₗ[ℂ] V × V := by
  let l : (FiniteRepresentation.induce H V) →ₗ[ℂ] V × V :=
    { toFun := fun x => (x.val 1,x.val s)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hin : Function.Injective l := by
    intro f g he
    exact ClassicalReflection.Unitary.Cocycle.coind_ext s hs hi
      (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hd : Module.finrank ℂ (FiniteRepresentation.induce H V) = Module.finrank ℂ (V × V) := by
    rw [Module.finrank_prod,← two_mul]
    exact (FiniteRepresentation.rank_induce H V).trans (by rw [hi]; rfl)
  exact LinearEquiv.ofBijective l ⟨hin,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hin⟩

include hi in
private lemma subgroup (hs : s ∉ H) (hw : w ∈ H) (hc : s * w * s⁻¹ ∈ H) (a b : ι → ℂ)
    (ha : TriangularCoordinates (V.representation ⟨w,hw⟩) a)
    (hb : TriangularCoordinates (V.representation ⟨s * w * s⁻¹,hc⟩) b) :
    TriangularCoordinates ((FiniteRepresentation.induce H V).representation w)
      (fun j : Bool × ι => if j.1 then b j.2 else a j.2) := by
  obtain ⟨h,r,hr⟩ := ha
  obtain ⟨k,t,ht⟩ := hb
  refine ⟨fun j => if j.1 then k j.2 else h j.2,
    ((evalTwo hi V hs).trans (r.prodCongr t)).trans copies,?_⟩
  rintro f ⟨_|_,i⟩ hz
  · change r (f.val (1 * w)) i = a i * r (f.val 1) i
    have he : f.val (w * 1) = V.representation ⟨w,hw⟩ (f.val 1) := f.property ⟨w,hw⟩ 1
    rw [one_mul,← mul_one w,he,hr]
    exact fun j hj => hz (false,j) hj
  · change t (f.val (s * w)) i = b i * t (f.val s) i
    have he : f.val (s * w * s⁻¹ * s) = V.representation ⟨s * w * s⁻¹,hc⟩ (f.val s) :=
      f.property ⟨s * w * s⁻¹,hc⟩ s
    rw [inv_mul_cancel_right] at he
    rw [he,ht]
    exact fun j hj => hz (true,j) hj

include hi in
private lemma other (hw : w ∉ H) (h₂ : w ^ 2 ∈ H) (a : ι → ℂˣ)
    (ha : TriangularCoordinates (V.representation ⟨w ^ 2,h₂⟩) (fun i => (a i : ℂ) ^ 2)) :
    TriangularCoordinates ((FiniteRepresentation.induce H V).representation w)
      (fun j : Bool × ι => if j.1 then -(a j.2 : ℂ) else (a j.2 : ℂ)) := by
  obtain ⟨h,r,hr⟩ := ha
  refine ⟨fun j => h j.2,(((evalTwo hi V hw).trans (r.prodCongr r)).trans (exchange a)).trans copies,?_⟩
  rintro f ⟨b,i⟩ hz
  have h0 (j : ι) (hj : h i < h j) : r (f.val 1) j = 0 := by
    have hp : (a j : ℂ) * r (f.val 1) j + r (f.val w) j = 0 := hz (false,j) hj
    have hm : (a j : ℂ) * r (f.val 1) j - r (f.val w) j = 0 := hz (true,j) hj
    apply (mul_eq_zero.mp (show (a j : ℂ) * r (f.val 1) j = 0 from ?_)).resolve_left (a _).ne_zero
    linear_combination (hp + hm) / 2
  have he : f.val (w ^ 2 * 1) = V.representation ⟨w ^ 2,h₂⟩ (f.val 1) := f.property ⟨w ^ 2,h₂⟩ 1
  rw [mul_one] at he
  have hv : r (f.val (w * w)) i = (a i : ℂ) ^ 2 * r (f.val 1) i := by
    rw [← pow_two,he,hr _ _ h0]
  cases b
  · change (a i : ℂ) * r (f.val (1 * w)) i + r (f.val (w * w)) i =
      (a i : ℂ) * ((a i : ℂ) * r (f.val 1) i + r (f.val w) i)
    rw [one_mul,hv]; ring
  · change (a i : ℂ) * r (f.val (1 * w)) i - r (f.val (w * w)) i =
      -(a i : ℂ) * ((a i : ℂ) * r (f.val 1) i - r (f.val w) i)
    rw [one_mul,hv]; ring

end UnitaryBlocks.Induction

theorem unitaryInductionDiagonal : UnitaryInductionDiagonalStatement.{u,v} := by
  refine ⟨fun A s d f => UnitaryBlocks.Induction.sort A s d f,?_⟩
  intro G hG H hfin hi V w ι
  exact ⟨fun _ => UnitaryBlocks.Induction.subgroup hi V,UnitaryBlocks.Induction.other hi V⟩

end Langlands.Endoscopy.GenericIntertwining
