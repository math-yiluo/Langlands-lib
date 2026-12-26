import Langlands.Endoscopy.Classification.SmallDegreeRows
import Langlands.Endoscopy.Classification.TensorCatalog

/-! # Mixed parameters with a paired summand have degree at least six -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind CoTempered.PacketCoordinates
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u v w i g r o
variable {W : Type u} [Group W] [TopologicalSpace W]

/-- The inclusion corresponding to the Arthur (`true`) or Deligne (`false`) projection. -/
def Index.slInclusion (G : Index (Quadratic W)) : Bool → SL₂ →* ASource nonarchimedean G.Weil
  | true => MonoidHom.inr _ _
  | false => (MonoidHom.inl _ _).comp (MonoidHom.inr _ _)

theorem Index.slInclusion_fixed (G : Index (Quadratic W)) (i : Bool) (z : SL₂) :
    (familyConj G).c (G.slInclusion i z) = G.slInclusion i z := by
  cases G with
  | unitary E n =>
    have h : ∀ d a : SL₂, (quadraticAction E).c ((1,d),a) = ((1,d),a) := by
      intro d a
      exact Prod.ext (Prod.ext (map_one (ConjugationData.ofLift E.val.ker
        E.property.2.1.choose (by
          change E.val (_ ^ 2) = 1
          rw [map_pow, E.property.2.2])).c) rfl) rfl
    cases i
    · exact h z 1
    · exact h 1 z
  | _ => rfl

namespace PacketTable

/-- A conjugate contragredient has trivial action wherever the original
representation acts trivially at a conjugation-fixed argument. -/
theorem DualModels.trivial_on_fixed {U : Type*} [Group U] {m n : ℕ} {D : ConjugationData U}
    {P : U →* ComplexGL m} {Q : U →* ComplexGL n} (h : DualModels D P Q)
    (z : U) (hz : D.c z = z) (hp : P z = 1) : Q z = 1 := by
  obtain ⟨R,e,A,hA⟩ := h
  obtain ⟨rfl, hR⟩ := Sigma.mk.inj e
  cases eq_of_heq hR
  apply mul_left_cancel (a := A)
  apply Units.ext
  rw [Units.val_mul, hA, hz, hp, inv_one, Units.val_one, Matrix.transpose_one,
    Matrix.one_mul, mul_one]

variable {K : Option (Quadratic W)} (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)

/-- One and the same special linear factor acts trivially on each occurrence. -/
def PureSource (M : Multiset B.C.Block) : Prop :=
  ∃ i : Bool, ∀ b ∈ M, ∀ z : SL₂, (B.block x.G x.field_eq b).val (x.G.slInclusion i z) = 1

theorem pure_of_pureSource (hp : B.Presents x) (h : B.PureSource x (B.P x).blocks) :
    x.G.Tempered x.ψ ∨ x.G.CoTempered x.ψ := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨ρ,he,htr⟩ := hp.1
  have ht := (DeligneDetection.trivial_iff (ρ.val.comp (x.G.slInclusion i)) (dim := B.C.dim)
    (fun b => (B.block x.G x.field_eq b).val.comp (x.G.slInclusion i)) (B.P x).blocks
    (fun z => htr (x.G.slInclusion i z))).mpr hi
  cases i
  · exact .inr ((x.G.coTempered_iff_deligne x.ψ ρ he).mpr ht)
  · exact .inl ⟨ρ,he,ht⟩

private theorem trivial_small {n : ℕ} (hd : n ≤ 1) (φ : SL₂ →* ComplexGL n) (z : SL₂) :
    φ z = 1 := by
  rcases n with _ | n
  · apply Units.ext
    ext j
    exact Fin.elim0 j
  have hn : n = 0 := by omega
  subst n
  exact Index.trivial_on_line φ z

private theorem member_le (M : Multiset B.C.Block) {b : B.C.Block} (hb : b ∈ M) :
    B.C.dim b ≤ B.C.dimension M := by
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hb
  rw [ECR.Catalog.dimension, Multiset.map_cons, Multiset.sum_cons]
  exact Nat.le_add_right _ _

/-- Purity in dimension at most three holds also for a submultiset, without
an assumption realizing the submultiset as a classical parameter. -/
theorem pureSource_of_le_three (M : Multiset B.C.Block) (hd : B.C.dimension M ≤ 3) :
    B.PureSource x M := by
  by_cases lines : ∀ b ∈ M, B.C.dim b ≤ 1
  · exact ⟨true, fun b hb => trivial_small (lines b hb)
      ((B.block x.G x.field_eq b).val.comp (x.G.slInclusion true))⟩
  push Not at lines
  obtain ⟨b,hb,hb2⟩ := lines
  have hb3 := (B.member_le M hb).trans hd
  obtain ⟨R,hR⟩ := Multiset.exists_cons_of_mem hb
  rw [hR, ECR.Catalog.dimension, Multiset.map_cons, Multiset.sum_cons] at hd
  have hr : B.C.dimension R ≤ 1 := by unfold ECR.Catalog.dimension; omega
  let ρ := (B.block x.G x.field_eq b).val
  let τ (i) := ρ.comp (x.G.slInclusion i)
  have comm (a d : SL₂) : Commute (τ true a) (τ false d) := by
    change ρ (1,a) * ρ ((1,d),1) = ρ ((1,d),1) * ρ (1,a)
    rw [← map_mul, ← map_mul]
    simp
  obtain ⟨i,hi⟩ : ∃ i, ∀ z, τ i z = 1 := by
    rcases CubicPair.dichotomy hb3 (τ true) (τ false) comm with h | h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  refine ⟨i,fun c hc => ?_⟩
  rw [hR] at hc
  rcases Multiset.mem_cons.mp hc with rfl | hc
  · exact hi
  · exact trivial_small ((B.member_le R hc).trans hr)
      ((B.block x.G x.field_eq c).val.comp (x.G.slInclusion i))

private theorem pureSource_pair (b c : B.C.Block) (M : Multiset B.C.Block)
    (dim : B.C.dim c = B.C.dim b)
    (keep : ∀ i z, (B.block x.G x.field_eq b).val (x.G.slInclusion i z) = 1 →
      (B.block x.G x.field_eq c).val (x.G.slInclusion i z) = 1)
    (hd : B.C.dimension (c ::ₘ b ::ₘ M) ≤ 5) : B.PureSource x (c ::ₘ b ::ₘ M) := by
  simp only [ECR.Catalog.dimension, Multiset.map_cons, Multiset.sum_cons] at hd
  have pure : B.PureSource x (b ::ₘ M) := by
    by_cases large : 2 ≤ B.C.dim b
    · apply B.pureSource_of_le_three x
      rw [ECR.Catalog.dimension, Multiset.map_cons, Multiset.sum_cons]
      omega
    have pos : 0 < B.C.dim b := Nat.mul_pos (B.C.lPos b) (B.C.arthurPos b)
    obtain ⟨i,hi⟩ := B.pureSource_of_le_three x M (by unfold ECR.Catalog.dimension; omega)
    refine ⟨i, fun a ha => ?_⟩
    rcases Multiset.mem_cons.mp ha with rfl | ha
    · exact trivial_small (by omega) ((B.block x.G x.field_eq a).val.comp (x.G.slInclusion i))
    · exact hi _ ha
  obtain ⟨i,hi⟩ := pure
  refine ⟨i,fun a ha => ?_⟩
  rcases Multiset.mem_cons.mp ha with rfl | ha
  · exact fun z => keep i z (hi b (Multiset.mem_cons_self _ _) z)
  · exact hi _ ha

/-- It suffices to know the conjugate dual model for each occurrence in
the chosen bad half. No closure under deletion is required. -/
theorem mixed_distinctGood (hp : B.Presents x) (ht : ¬ x.G.Tempered x.ψ)
    (hc : ¬ x.G.CoTempered x.ψ) (hd : x.G.degree ≤ 5)
    (dual : ∀ b ∈ (B.P x).bad, DualModels (familyConj x.G) (B.block x.G x.field_eq b).val
      (B.block x.G x.field_eq (B.C.dualConj b)).val) : B.DistinctGood x := by
  have nd : ¬ B.PureSource x (B.P x).blocks := fun h => (B.pure_of_pureSource x hp h).elim ht hc
  rw [← B.degree x] at hd
  have bad : (B.P x).bad = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun b hb => ?_
    obtain ⟨r,hr⟩ := Multiset.exists_cons_of_mem hb
    let M := r + Finset.univ.val.map (B.P x).block + r.map B.C.dualConj
    have eq : (B.P x).blocks = B.C.dualConj b ::ₘ b ::ₘ M := by
      rw [ECR.Parameter.blocks, ECR.Catalog.expand, hr, Multiset.map_cons]
      unfold M
      simp only [← Multiset.singleton_add]
      ac_rfl
    rw [eq] at nd hd
    exact nd (B.pureSource_pair x _ _ M (dual b hb).dim
      (fun i z => (dual b hb).trivial_on_fixed _ (x.G.slInclusion_fixed i z)) hd)
  refine ⟨bad, Fintype.nodup_map_univ_iff_injective.mp ?_⟩
  have eq : (B.P x).blocks = Finset.univ.val.map (B.P x).block := by
    simp [ECR.Parameter.blocks, ECR.Catalog.expand, bad]
  rw [← eq, Multiset.nodup_iff_ne_cons_cons]
  intro b M hM
  rw [hM] at nd hd
  exact nd (B.pureSource_pair x b b M rfl (fun _ _ h => h) hd)

end PacketTable
end Langlands.Endoscopy.Classification
