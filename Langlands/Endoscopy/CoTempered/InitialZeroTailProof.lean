import Langlands.Endoscopy.CoTempered.InitialZeroTail
import Langlands.Endoscopy.CoTempered.InitialSortingProof
import Langlands.Endoscopy.CoTempered.MixedInducedSum
import Langlands.Representation.Induction.Equivalences

/-! # The embedding into the sorted induction with its zero suffix grouped -/

noncomputable section
set_option maxHeartbeats 1600000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet Finsupp Induction.BinaryTensor
open MixedRealization
open scoped Classical

universe g r i o w t v k l
attribute [local instance 2000] CommSemiring.toSemiring CommRing.toCommSemiring
namespace InitialZeroTail

private theorem suffix {X : Type*} (x : X → ℤ) {q : X} {m : Multiset X} {n : ℕ}
    (h : ∀ a ∈ m, x a < x q) {l : List X} (he : (l : Multiset X) = m + Multiset.replicate n q)
    (hs : l.Pairwise (fun a b => x a ≤ x b)) :
    ∃ u : List X, (u : Multiset X) = m ∧ l = u ++ List.replicate n q := by
  induction l generalizing m with
  | nil =>
    have hc := congrArg Multiset.card he
    rw [Multiset.card_add,Multiset.card_replicate] at hc
    change 0 = m.card + n at hc
    have hm := Multiset.card_eq_zero.mp (show m.card = 0 by omega)
    exact ⟨[],hm.symm,by simp [show n = 0 by omega]⟩
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp hs
    by_cases e : a = q
    · subst a
      have hm : m = 0 := by
        by_contra hn
        obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero hn
        have hin : b ∈ q :: l := Multiset.mem_coe.mp (he.symm ▸ Multiset.mem_add.mpr (Or.inl hb))
        apply (h b hb).not_ge
        rcases List.mem_cons.mp hin with rfl|hmem
        · exact le_rfl
        exact ha b hmem
      rw [hm,zero_add,← Multiset.coe_replicate] at he
      exact ⟨[],hm.symm,List.perm_replicate.mp (Multiset.coe_eq_coe.mp he)⟩
    have hh : a ∈ m + Multiset.replicate n q := he ▸ Multiset.mem_coe.mpr (by simp)
    have ham : a ∈ m := (Multiset.mem_add.mp hh).resolve_right (by simp [Multiset.mem_replicate,e])
    obtain ⟨m',rfl⟩ := Multiset.exists_cons_of_mem ham
    rw [Multiset.cons_add,← Multiset.cons_coe,Multiset.cons_inj_right] at he
    obtain ⟨u,hu,rfl⟩ := ih (fun z hz => h z (Multiset.mem_cons_of_mem hz)) he hl
    exact ⟨a :: u,by rw [← Multiset.cons_coe,hu],rfl⟩

/-- Normalized induction in a fixed outer parabolic preserves an injection
on the residual factor. -/
theorem induceRight_injective {G M H : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group M] [TopologicalSpace M] [Group H] [TopologicalSpace H]
    (P : ParabolicModel G (M × H)) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (σ : Representation ℂ M E)
    {X : Type*} [AddCommGroup X] [Module ℂ X] {π : Representation ℂ H X}
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y] {τ : Representation ℂ H Y}
    (f : π.IntertwiningMap τ) (hf : Function.Injective f) :
    Function.Injective (induceRight P σ f) := by
  unfold induceRight
  apply Induction.smoothInducedMap_injective
  exact TensorProduct.map_injective_of_flat_flat (LinearMap.id : E →ₗ[ℂ] E) f.toLinearMap
    Function.injective_id hf

variable {Λ : Type l} {W : Type w} {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {G : LocalGroup.{g}} {S : StandardModules.{g,max g r,l} Λ}
    {f : Λ → W} {b : W} {n y : ℕ} {M : HalfMultisegment Λ} {ρ : Λ}

private theorem inserts (line : f ρ = b) : InitialLanglands.Insert f b y M (positive ρ y M) := by
  unfold InitialLanglands.Insert positive
  split
  · exact ⟨ρ,line,rfl⟩
  exact rfl

private theorem nested (hm : InitialNested.Nested (positive ρ y M)) :
    InitialNested.Nested (augmented ρ n y M) := by
  intro a ha
  rcases Multiset.mem_add.mp ha with ha | ha
  · exact hm a ha
  obtain ⟨_,rfl⟩ := Multiset.mem_replicate.mp ha
  rfl

private theorem extract {H : LocalGroup.{g}} (hp : (positive ρ y M).Positive)
    (R : S.Induced G H (S.opposite (augmented ρ n y M))) (hs : Monotone (fun j => (R.seg j).mid)) :
    ∃ u : List (HalfSegment Λ), (u : Multiset _) = S.opposite (positive ρ y M) ∧
      List.ofFn R.seg = u ++ List.replicate n (point (S.dual ρ)) ∧
      u.Pairwise (fun a b => a.mid ≤ b.mid) := by
  have he : (↑(List.ofFn R.seg) : Multiset _) = S.opposite (positive ρ y M) +
      Multiset.replicate n (point (S.dual ρ)) := by
    rw [← Fin.univ_val_map,R.enum,augmented,StandardModules.opposite,Multiset.map_add,
      Multiset.map_replicate]
    simp [StandardModules.opposite,point]
  have h (a) (ha : a ∈ S.opposite (positive ρ y M)) : a.mid < (point (S.dual ρ)).mid := by
    obtain ⟨s,hs',rfl⟩ := Multiset.mem_map.mp ha
    change -s.mid < 0
    exact neg_lt_zero.mpr (hp s hs')
  have ho : (List.ofFn R.seg).Pairwise (fun a b => a.mid ≤ b.mid) := by
    rw [List.pairwise_ofFn]
    exact fun _ _ hlt => hs hlt.le
  obtain ⟨u,hu,hv⟩ := suffix HalfSegment.mid h he ho
  rw [hv] at ho
  exact ⟨u,hu,hv,(List.pairwise_append.mp ho).1⟩

variable {P : SmoothRep.{0,g,max g r} ℂ G.X} {p t : TableIrr B} {I : Module.End ℕ (TableIrr B →₀ ℕ)}

private def Includes {G : Type g} [Group G] {E : Type*} [AddCommGroup E] [Module ℂ E]
    {F : Type*} [AddCommGroup F] [Module ℂ F] (σ : Representation ℂ G E) (τ : Representation ℂ G F) : Prop :=
  ∃ ι : σ.IntertwiningMap τ, Function.Injective ι

private theorem lift (D : Data S f G P p t I b n y M)
    (emb : S.Embeds (H := B.Y.group p.1) (K := B.Y.group t.1) p.2 M t.2) :
    ∃ R : S.Induced G (B.Y.group t.1) (S.opposite (augmented D.ρ n y M)),
      Includes P.representation (R.ind t.2) := by
  obtain ⟨L,_,ι,hι⟩ := emb
  obtain ⟨R,⟨e⟩⟩ := D.join L
  have inj := induceRight_injective D.outer D.blocks.representation ι hι
  exact ⟨R,e.toIntertwiningMap.comp ((induceRight D.outer D.blocks.representation ι).comp
    D.packed.toIntertwiningMap),e.injective.comp (inj.comp D.packed.injective)⟩

end InitialZeroTail

open InitialZeroTail

/-- Conditional ordered family from the smaller embedding: lift it through the
outer parabolic, sort, and group the zero singletons with the residual factor. -/
theorem initialZeroTail : InitialZeroTailStatement.{g,r,i,o,w,t,v,k,l} := by
  intro order W V _ _ K B Λ S f G P p t I b n y M hn hm emb D
  have hi : InitialLanglands.Insert f b y M (positive D.ρ y M) := inserts D.line
  have hp := (InitialLanglands.insert_map hi hm.1).1
  obtain ⟨R,ι,hι⟩ := InitialZeroTail.lift D emb
  obtain ⟨R',hs,⟨e⟩⟩ := InitialSorting.reorder (nested (InitialNested.insert hi hn)) D.pairs R
  obtain ⟨u,hu,hv,hord⟩ := extract hp R' hs
  obtain ⟨A⟩ := D.split R' u hu hv
  have sorted : Monotone (fun j => (A.L.seg j).mid) := by
    rw [← A.order,List.pairwise_ofFn] at hord
    intro i j hij
    rcases hij.eq_or_lt with rfl|h
    · exact le_rfl
    exact hord h
  apply order
  exact ⟨_,hi,A.a,A.L,sorted,A.Y,A.finite,A.adm,A.unitary,A.count,
    A.stages.toIntertwiningMap.comp (e.toIntertwiningMap.comp ι),
    A.stages.injective.comp (e.injective.comp hι)⟩

end Langlands.Endoscopy.CoTempered
