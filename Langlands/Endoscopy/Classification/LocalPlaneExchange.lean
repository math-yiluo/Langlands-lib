import Langlands.Endoscopy.Classification.LocalArthurPlaneProof
import Langlands.Endoscopy.Classification.LocalFactorsProof

/-! # The two representatives for the exchanged plane -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Parameter Parameter.LocalKind Packet DeligneDetection Matrix.SpecialLinearGroup
open scoped Classical
universe u v w i g r o
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

private theorem trivial_line {n : ℕ} (hn : n = 1) (ρ : SL₂ →* ComplexGL n) (g : SL₂) :
    ρ g = 1 := by
  subst n
  have comm (a b : ComplexGL 1) : a * b = b * a := by
    apply Units.ext
    ext j k
    fin_cases j
    fin_cases k
    simp [Matrix.mul_apply, mul_comm]
  refine Matrix.SL2.transvection_induction (fun k => ρ k = 1) ?_ ?_ g
  · intro i j hij a
    have e := congrArg ρ (t_root hij (a/2))
    rw [map_mul, map_mul, comm (ρ t)] at e
    rw [← add_halves a, transvection_add, map_mul]
    refine (congrArg (ρ (transvection hij (a/2)) * ·) (mul_right_cancel e)).trans ?_
    rw [← map_mul, transvection_mul_neg, map_one]
  · intro A C hA hC
    rw [map_mul, hA, hC, one_mul]

/-- A nontrivial Deligne action in degree two must occupy the entire degree. -/
theorem single_of_not_coTempered (hp : B.Presents x) (ht : ¬ x.G.CoTempered x.ψ)
    (hd : x.G.degree = 2) : ∃ b, (B.P x).blocks = {b} ∧ B.C.dim b = 2 := by
  have hn := mt (B.coTempered_iff_blocks x hp).mpr ht
  unfold TrivialDeligneBlocks at hn
  push Not at hn
  obtain ⟨b, hb, d, hne⟩ := hn
  have hd1 : B.C.dim b ≠ 1 := fun h => hne (trivial_line h
    ((B.block x.G x.field_eq b).val.comp
      ((MonoidHom.inl (x.G.Weil × SL₂) SL₂).comp (MonoidHom.inr x.G.Weil SL₂))) d)
  have pos (c : B.C.Block) : 0 < B.C.dim c := Nat.mul_pos (B.C.lPos c) (B.C.arthurPos c)
  have hdim := (B.degree x).trans hd
  obtain ⟨M, hM⟩ := Multiset.exists_cons_of_mem hb
  rw [hM, ECR.Catalog.dimension, Multiset.map_cons, Multiset.sum_cons] at hdim
  have := pos b
  have hs : (M.map B.C.dim).sum = 0 := by omega
  rw [Multiset.sum_eq_zero_iff] at hs
  have hM0 : M = 0 := Multiset.eq_zero_of_forall_notMem fun c hc =>
    (pos c).ne' (hs _ (Multiset.mem_map_of_mem _ hc))
  exact ⟨b, by rw [hM, hM0]; rfl, by omega⟩

namespace Swap
variable (d : B.Swap x)

theorem original_block (hp : B.Presents d.original) (ht : ¬ x.G.Tempered x.ψ)
    (hd : x.G.degree = 2) : ∃ b, (B.P d.original).blocks = {b} ∧
      B.C.lDim b = 2 ∧ B.C.arthurDim b = 1 := by
  have hn : ¬ d.original.G.CoTempered d.original.ψ := by
    rintro ⟨φ, hφ, he⟩
    have h : φ = x.ψ := Subtype.ext ((swapClass_swapClass φ.val).symm.trans
      ((congrArg swapClass he).trans d.swapped))
    exact ht (h ▸ hφ)
  obtain ⟨b, hb, hdim⟩ := single_of_not_coTempered hp hn hd
  have ha := hp.2.mp d.tempered b (by rw [hb]; exact Multiset.mem_singleton_self _)
  rw [ECR.Catalog.dim, ha, mul_one] at hdim
  exact ⟨b, hb, hdim, ha⟩

/-- Use zero for the positive whole factor and the all-ones representative
for the negative whole factor. -/
def planeRepOf (s : A (B.P x).I) : A (B.P d.original).I :=
  if s = 0 then 0 else z _

theorem planeRepOf_quotient (h : B.PlaneBlock (B.P x) 2) (s : A (B.P x).I) :
    d.quotient ((B.P x).family.centralRelations.mkQ s) =
      (B.P d.original).family.centralRelations.mkQ (d.planeRepOf s) := by
  obtain ⟨a, ha⟩ := d.quotient.surjective
    ((B.P d.original).family.centralRelations.mkQ (d.planeRepOf s))
  obtain ⟨b, rfl⟩ := (B.P x).family.centralRelations.mkQ_surjective a
  rw [← ha, h.mkQ, h.mkQ]

theorem planeRepOf_factors (hp : B.Presents d.original) (ht : ¬ x.G.Tempered x.ψ)
    (hd : x.G.degree = 2) (s : A (B.P x).I) :
    let P := B.P d.original
    let a := d.planeRepOf s
    (s = 0 → P.plus a = P.blocks ∧ P.minus a = 0) ∧
    (s ≠ 0 → P.plus a = 0 ∧ P.minus a = P.blocks) := by
  obtain ⟨_, hb, _⟩ := d.original_block hp ht hd
  obtain ⟨hbad, _, _⟩ := B.single_block hb
  intro P a
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have ha : a = 0 := ite_eq_left h
    rw [ha]
    simp [ECR.Parameter.plus, ECR.Parameter.minus, ECR.Parameter.blocks, ECR.Catalog.expand]
  · have ha : a = z _ := ite_eq_right h
    rw [ha]
    simp [P, ECR.Parameter.plus, ECR.Parameter.minus, ECR.Parameter.blocks, ECR.Catalog.expand,
      hbad, z]

end Swap
end Langlands.Endoscopy.Classification.PacketTable
