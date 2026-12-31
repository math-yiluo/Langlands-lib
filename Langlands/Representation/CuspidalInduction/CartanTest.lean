import Langlands.Representation.CuspidalInduction.WallTest

/-! Only the full Levi part of the standard Cartan system is needed here.
The wall contraction and Cartan hypotheses are stated as in JacquetCartanAssembly. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands Filter Topology
open scoped Pointwise

theorem uniform_small {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {I : Type*} [Finite I] {K : Set H} (hk : IsCompact K)
    {O : I → Set H} (ho : ∀ i, O i ∈ 𝓝 1) :
    ∃ V ∈ 𝓝 (1 : H), ∀ k ∈ K, ∀ t ∈ V, ∀ i, k*t*k⁻¹ ∈ O i := by
  obtain ⟨U,le,op,h1⟩ := mem_nhds_iff.mp (Filter.iInter_mem.mpr ho)
  let f := fun p : H × H => p.1 * p.2 * p.1⁻¹
  have cont : Continuous f := (continuous_fst.mul continuous_snd).mul continuous_fst.inv
  have inc : K ×ˢ {(1:H)} ⊆ f ⁻¹' U := by
    rintro ⟨k,t⟩ ⟨_,ht⟩
    change t = 1 at ht
    simpa [f,ht] using h1
  obtain ⟨A,V,_,hv,ha,hv1,h⟩ := generalized_tube_lemma hk isCompact_singleton
    (op.preimage cont) inc
  exact ⟨V,hv.mem_nhds (hv1 rfl),fun k hK t ht =>
    Set.mem_iInter.mp (le (h (show (k,t) ∈ A ×ˢ V from ⟨ha hK,ht⟩)))⟩

variable {G E I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {q : E →* G}
    {radicals : Set (Subgroup G)}

theorem escape_of_cartan (ext : Extension q) (fg : ZCompact.AlmostFG (Subgroup.center G))
    [Finite I] {U : I → Subgroup G} (rad : ∀ i, U i ∈ radicals)
    {L : Subgroup G} (top : L = ⊤) {K A : Set G} (hk : IsCompact K)
    (cartan : ∀ g ∈ L, ∃ k ∈ K, ∃ t ∈ A, ∃ d ∈ K, g = k * t * d)
    (contraction : ∀ O ∈ 𝓝 (1 : G), ∀ S : I → Finset G,
      (∀ i, (S i : Set G) ⊆ U i ⊓ L) →
      ∃ D : Set G, IsCompact D ∧ ∀ t ∈ A,
        (∃ d ∈ D, ∃ z ∈ L, (∀ m ∈ L, m * z = z * m) ∧ t = d * z) ∨
          ∃ i, ∀ u ∈ S i, t * u * t⁻¹ ∈ O) :
    Escape q radicals := by
  classical
  apply escape_of_wall_test rad ((proper ext).isCompact_preimage hk)
  apply lift_wall_test ext fg
  intro O ho W
  obtain ⟨V,hv,small⟩ := uniform_small hk ho
  let M := fun i : I => (W i).image Subtype.val
  have inc : ∀ i : I, (M i : Set G) ⊆ U i ⊓ L := by
    intro i a ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨b.property,by rw [top]; exact Subgroup.mem_top _⟩
  obtain ⟨D,hd,alt⟩ := contraction V hv M inc
  refine ⟨_,(hk.mul hd).mul hk,fun g => ?_⟩
  obtain ⟨k,hk',t,ht,d,hD,rfl⟩ := cartan g (by rw [top]; exact Subgroup.mem_top _)
  rcases alt t ht with ⟨a,ha,z,_,hz,rfl⟩|⟨i,hi⟩
  · have cent : z ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun m =>
      hz m (by rw [top]; exact Subgroup.mem_top _)
    exact Or.inl ⟨_,Set.mul_mem_mul (Set.mul_mem_mul hk' ha) hD,z,cent,
      by simp only [mul_assoc,Subgroup.mem_center_iff.mp cent d]⟩
  right
  refine ⟨(k*t,d),rfl,hD,i,fun a ha => ?_⟩
  have ok := small k hk' _ (hi a.val (Finset.mem_image_of_mem _ ha)) i
  simpa only [MonoidHom.id_apply,mul_inv_rev,mul_assoc] using ok

end CuspidalInduction.Cover
