import Langlands.Endoscopy.Tempered.StandardRowStatement
import Langlands.Endoscopy.Packet.CollapseProof

/-! # Counting simple blocks and reading the component of a word -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Packet

universe u v w i g r o a d s

private theorem inBlocks {I : Type d} [Fintype I] {B : Type u} {b : I → B} {m : I → ℕ}
    {x : B} : x ∈ assemble b m ↔ ∃ j, m j ≠ 0 ∧ x = b j := by
  simp only [assemble, Multiset.mem_bind, Finset.mem_val, Finset.mem_univ, true_and,
    Multiset.mem_replicate]

private theorem inGoodPart {C : ECR.Catalog.{u,v,w}} (X : ECR.Parameter.{u,v,w,i} C)
    (b : C.Block) (hb : C.goodType X.group b) :
    X.blocks.count b = Fintype.card {j // X.block j = b} := by
  have h₁ : b ∉ X.bad := fun h => (X.other b h).1 hb
  have h₂ : b ∉ X.bad.map C.dualConj := by
    intro h
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp h
    exact (X.other x hx).2 hb
  rw [ECR.Parameter.blocks, ECR.Catalog.expand, Multiset.count_add, Multiset.count_add,
    Multiset.count_eq_zero_of_notMem h₁, Multiset.count_eq_zero_of_notMem h₂, add_zero,
    zero_add, Multiset.count_map, Fintype.card_subtype]
  simp only [Finset.card, Finset.filter_val, eq_comm]

private theorem readClasses {C : ECR.Catalog.{u,v,w}} (X : ECR.Parameter.{u,v,w,i} C)
    {I : Type d} [Fintype I] (B : Signs I) (b : I ↪ C.Block)
    (hpos : ∀ j, 0 < B.mult j) (hgood : ∀ j, C.goodType X.group (b j) ↔ B.good j)
    (hdim : ∀ j, C.dim (b j) = B.dim j) (hfull : X.blocks = assemble b B.mult) :
    ∃ R : B.Classes X.family, ∀ j, b (R.tag (X.family.classOf j)) = X.block j := by
  have hcount (k : I) (hk : B.good k) :
      B.mult k = Fintype.card {j // X.block j = b k} := by
    rw [← inGoodPart X _ ((hgood k).mpr hk), hfull, assemble, Multiset.count_bind]
    change _ = ∑ j : I, Multiset.count (b k) (Multiset.replicate (B.mult j) (b j))
    simp [Multiset.count_replicate, b.injective.eq_iff]
  have cover (j : X.I) : ∃ k, b k = X.block j := by
    have h : X.block j ∈ X.blocks := by
      rw [← Multiset.count_pos, inGoodPart X _ (X.good j)]
      exact Fintype.card_pos_iff.mpr ⟨⟨j, rfl⟩⟩
    rw [hfull] at h
    obtain ⟨k, -, he⟩ := inBlocks.mp h
    exact ⟨k, he.symm⟩
  choose f hf using cover
  have eqc (j k : X.I) : X.family.classOf j = X.family.classOf k ↔ X.block j = X.block k :=
    ⟨Quotient.exact, fun h => Quotient.sound (s := X.family.iso) h⟩
  let t : X.family.Class ↪ I := ⟨fun c => f c.out, by
    intro c e h
    have he := (eqc c.out e.out).mpr (by rw [← hf, ← hf e.out, show f c.out = f e.out from h])
    exact c.out_eq.symm.trans (he.trans e.out_eq)⟩
  have ht (c : X.family.Class) : b (t c) = X.block c.out := hf _
  have htag (j : X.I) : b (t (X.family.classOf j)) = X.block j :=
    (ht _).trans ((eqc _ _).mp (X.family.classOf j).out_eq)
  have hg (c) := (hgood (t c)).mp (by rw [ht]; exact X.good _)
  refine ⟨⟨t, ?_, ?_, ?_⟩, htag⟩
  · intro k
    constructor
    · intro h
      obtain ⟨⟨j, hj⟩⟩ := Fintype.card_pos_iff.mp ((hcount k h.1) ▸ h.2 :
        0 < Fintype.card {j // X.block j = b k})
      exact ⟨X.family.classOf j, b.injective ((htag j).trans hj)⟩
    · rintro ⟨c, rfl⟩
      exact ⟨hg c, hpos _⟩
  · intro c
    rw [← hdim, ht]
    exact congrArg X.family.classDim c.out_eq
  · intro c
    rw [hcount _ (hg c), ht, Fintype.card_subtype, Fintype.card_subtype]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← eqc, show X.family.classOf c.out = c from c.out_eq]

private theorem readWord {I : Type d} [Fintype I] {B : Signs I} {ι : Type i} [Fintype ι]
    {F : GoodFamily ι} (C : B.Classes F) (x : A ι) (hdet : B.special = true → x ∈ F.plus) :
    ∃ a : B.raw, ∀ c, F.collapse x c = a.val (C.tag c) := by
  let y := Function.extend C.tag (F.collapse x) (0 : I → Bit)
  have he (c) : y (C.tag c) = F.collapse x c := C.tag.injective.extend_apply _ _ _
  have hzero (j) (hj : ¬ B.Active j) : y j = 0 :=
    Function.extend_apply' _ (0 : I → Bit) _ (mt (C.active j).mpr hj)
  refine ⟨⟨y, hzero, ?_⟩, fun c => (he c).symm⟩
  intro hs
  have h := Finset.sum_subset (f := fun j => y j * (B.dim j : Bit))
    (Finset.subset_univ (Finset.univ.map C.tag)) (by
      intro j _ hj
      have hn : ¬ B.Active j := by
        intro ha
        obtain ⟨c, rfl⟩ := (C.active j).mp ha
        exact hj (Finset.mem_map.mpr ⟨c, Finset.mem_univ _, rfl⟩)
      rw [hzero j hn, zero_mul])
  change ∑ j, y j * (B.dim j : Bit) = 0
  rw [← h, Finset.sum_map]
  simp_rw [he, C.dim]
  exact (F.classDet_collapse x).trans (LinearMap.mem_ker.mp (hdet hs))

theorem standardRow : StandardRowStatement.{u,v,w,i,g,r,o,a,d,s} := by
  intro P hP I _ L R Q cse hpattern hdet hreflect
  refine ⟨hP.2.mpr ?_, ?_, ?_, ?_⟩
  · intro b hb
    rw [R.full] at hb
    obtain ⟨j, -, rfl⟩ := inBlocks.mp hb
    exact R.arthur j
  · intro h
    rw [P.B.kind, P.B.group_eq] at h
    have hA : L.series = .arthur := by
      cases hs : L.series with
      | arthur => rfl
      | mok => exact False.elim (by have : P.x.G.kind = .unitary := R.series.mp hs; simp [h] at this)
    have hn : L.target ≠ true := fun ht => by
      have := (R.alternating hA).mp ht
      simp [h] at this
    simp [LocalData.signs, hA, hn]
  · obtain ⟨ρ, hρ, htr⟩ := hP.1
    refine ⟨ρ, hρ, fun z => ?_⟩
    rw [htr, R.full, assemble, Multiset.map_bind, Multiset.sum_bind]
    simp only [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, R.trace]
    rfl
  · obtain ⟨C, htag⟩ := readClasses (P.B.P P.x) L.signs R.block L.positive R.good R.dim R.full
    obtain ⟨a₀, ha⟩ := readWord C (P.p.component P.z) hdet
    refine ⟨C, a₀, htag, ?_, ha⟩
    cases cse with
    | symplecticDouble | orthogonalTriple => trivial
    | regular =>
      refine ⟨a₀, rfl, fun j hj => ?_⟩
      obtain ⟨c, rfl⟩ := (C.active j).mp ⟨(hpattern.2 j).1, L.positive j⟩
      rw [← ha]
      exact hreflect rfl c ((C.mult c).symm.trans hj)

end Langlands.Endoscopy.Tempered
