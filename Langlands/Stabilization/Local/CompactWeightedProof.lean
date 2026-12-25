import Langlands.Stabilization.Local.CompactWeighted

/-! # Proof of MW VIII.1.9 (2) and (3) for the compact weighted orbital integrals -/

noncomputable section
open Classical Finset

namespace Langlands.Stabilization.Local
open Endoscopy.SimultaneousTransfer

universe u v w t r s z

/-- The saturation `Ω^M` is monotone in `Ω`. -/
theorem saturation_mono (M : Type r) {X : Type s} [Group M] [MulAction M X]
    {Ω Ω' : Set X} (h : Ω ⊆ Ω') : saturation M Ω ⊆ saturation M Ω' := by
  rintro x ⟨m, y, hy, rfl⟩
  exact ⟨m, y, h hy, rfl⟩

namespace CompactSystem

variable {ι : Type w} [PartialOrder ι] [Fintype ι] {A : ι → Tests.{u,v}}
    (C : CompactSystem A)

/-- Every orbital class is the class of a test function. -/
theorem classOf_surjective (B : Tests.{u,v}) : Function.Surjective B.classOf :=
  B.kernel.mkQ_surjective

/-- Two rows satisfying the recursion VIII.1.5(1) for the same `φ` are equal. -/
theorem recursion_unique {V : Type t} [AddCommGroup V] [Module ℂ V]
    (φ : ∀ G, (A G).Test →ₗ[ℂ] V) (θ θ' : Row A V)
    (h : C.Recursion φ θ) (h' : C.Recursion φ θ') : θ = θ' := by
  funext G
  induction G using WellFoundedLT.induction with
  | _ G ih =>
    apply LinearMap.ext
    intro x
    obtain ⟨f, rfl⟩ := classOf_surjective (A G) x
    rw [h G f, h' G f]
    congr 1
    refine Finset.sum_congr rfl fun L hL => ?_
    rw [ih L (Finset.mem_filter.mp hL).2]

/-- If `φ L G` vanishes for `¬ L ≤ G`, a row `θ` satisfying the recursion for `φ L`
vanishes at every `K` with `¬ L ≤ K`. -/
theorem recursion_off {V : ι → Type t} [∀ L, AddCommGroup (V L)] [∀ L, Module ℂ (V L)]
    (φ : ∀ L G, (A G).Test →ₗ[ℂ] V L) (hφ : ∀ L G, ¬ L ≤ G → φ L G = 0)
    (L : ι) (θ : Row A (V L)) (hθ : C.Recursion (φ L) θ) :
    ∀ K, ¬ L ≤ K → θ K = 0 := by
  intro K
  induction K using WellFoundedLT.induction with
  | _ K ih =>
    intro hK
    apply LinearMap.ext
    intro x
    obtain ⟨f, rfl⟩ := classOf_surjective (A K) x
    rw [hθ K f, hφ L K hK]
    simp only [LinearMap.zero_apply, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun K' hK' => ?_
    have hlt := (Finset.mem_filter.mp hK').2
    rw [ih K' hlt fun hLK' => hK (hLK'.trans hlt.le)]
    rfl

/-- MW VIII.1.9(3): `cI G = ∑_{L ≤ G} I L ∘ θ L G`. -/
theorem link : LinkStatement.{u,v,w,t} := by
  intro ι _ _ A C J cI hcI V _ _ φ hφ θ hθ I hI G x
  have hoff : ∀ L K, ¬ L ≤ K → θ L K = 0 := fun L => recursion_off C φ hφ L (θ L) (hθ L)
  let R : Row A ℂ := fun G => ∑ L, (I L).comp (θ L G)
  have hR : ∀ G y, R G y = ∑ L ∈ univ.filter (· ≤ G), I L (θ L G y) := by
    intro G y
    rw [Finset.sum_filter_of_ne]
    · simp [R, LinearMap.sum_apply]
    · intro L _ hne
      by_contra hLG
      exact hne (by rw [hoff L G hLG]; simp)
  have hJ : ∀ G f, J G f = ∑ L, I L (φ L G f) := by
    intro G f
    rw [hI G f, Finset.sum_filter_of_ne]
    intro L _ hne
    by_contra hLG
    exact hne (by rw [hφ L G hLG]; simp)
  have hrec : C.Recursion J R := by
    intro G f
    simp only [R, LinearMap.sum_apply, LinearMap.comp_apply]
    rw [hJ G f, Finset.sum_comm (s := univ.filter (· < G))]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [hθ L G f, map_sub, map_sum]
  rw [recursion_unique C J cI R hcI hrec, hR]

/-- MW VIII.1.9(2): compact support of `cI γ G` in `γ`, by induction on `G`. -/
theorem support : SupportStatement.{u,v,w,r,s,z} := by
  intro ι _ _ A C M X _ _ _ Γ supp J cI hcI hJ G
  induction G using WellFoundedLT.induction with
  | _ G ih =>
    intro x
    obtain ⟨f, rfl⟩ := classOf_surjective (A G) x
    obtain ⟨Ω₀, hΩ₀, h₀⟩ := hJ G f
    have hL : ∀ L, ∃ Ω : Set X, IsCompact Ω ∧ (L < G →
        ∀ γ, Disjoint (supp γ) (saturation M Ω) → cI γ L (C.cφ L G f) = 0) := by
      intro L
      by_cases hLG : L < G
      · obtain ⟨Ω, hΩ, h⟩ := ih L hLG (C.cφ L G f)
        exact ⟨Ω, hΩ, fun _ => h⟩
      · exact ⟨∅, isCompact_empty, fun h => absurd h hLG⟩
    choose Ω hΩ hvan using hL
    refine ⟨Ω₀ ∪ ⋃ L ∈ univ.filter (· < G), Ω L, hΩ₀.union
      ((univ.filter (· < G)).isCompact_biUnion fun L _ => hΩ L), ?_⟩
    intro γ hγ
    have h0 : J γ G f = 0 := h₀ γ (hγ.mono_right (saturation_mono M Set.subset_union_left))
    show cI γ G ((A G).classOf f) = 0
    rw [hcI γ G f, h0]
    rw [zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun L hLm => ?_
    have hlt := (Finset.mem_filter.mp hLm).2
    refine hvan L hlt γ (hγ.mono_right (saturation_mono M ?_))
    exact Set.subset_union_of_subset_right
      (Set.subset_biUnion_of_mem (u := fun L => Ω L) hLm) _

/-- MW VIII.1.9(2) and (3). -/
theorem compactWeighted : CompactWeightedStatement.{u,v,w,t,r,s,z} :=
  ⟨support, link⟩

end CompactSystem
end Langlands.Stabilization.Local
