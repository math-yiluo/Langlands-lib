import Langlands.Representation.RealReductive.OrthogonalSumIndexCount
import Langlands.Representation.RealReductive.OrthogonalSumOrbitCount

/-! # Bounding the full commutant by blocks of the restricted representation -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean
namespace Langlands.RealReductive.HilbertRepresentation
open private exists_intertwiner_test intertwiner_zero_of_not_equivalent from
  Langlands.Representation.RealReductive.OrthogonalSumCommutant

universe v w z i k
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Subgroup G} [H.Normal] {π : HilbertRepresentation.{v,z} G}
  {ι : Type i} [Fintype ι] {δ : ι → HilbertRepresentation.{v,w} H}

/-- For each type, some conjugate has its entire multiplicity block in `s`.
The block consists of all ordered pairs of indices of that type. -/
def CoversConjugateBlocks (δ : ι → HilbertRepresentation.{v,w} H) (s : Finset (ι × ι)) : Prop :=
  ∀ a, ∃ g : G, ∀ b c, ((δ a).conjNormal g).IsEquivalent (δ b) →
    (δ b).IsEquivalent (δ c) → (b,c) ∈ s

omit [Fintype ι] in
private theorem conjNormal_coordinate_zero (hu : π.IsUnitary)
    (j : (a : ι) → (δ a).Space →ₗᵢ[ℂ] π.Space)
    (hj : ∀ a, (δ a).IsIrreducible ∧ ∀ (h : H) x, j a ((δ a).action h x) = π.action h (j a x))
    (a b : ι) (g : G) (hne : ¬ ((δ a).conjNormal g).IsEquivalent (δ b)) (x : (δ a).Space) :
    (j b).toContinuousLinearMap.adjoint (π.action g⁻¹ (j a x)) = 0 := by
  let T := (j b).toContinuousLinearMap.adjoint.comp ((π.action g⁻¹).comp (j a).toContinuousLinearMap)
  have hu' : (π.restrict H).IsUnitary := fun h => hu h
  have hd (c : ι) := isUnitary_of_isometricEmbedding (j c) (hj c).2 hu'
  have hp := adjoint_mem_boundedIntertwiners (δ b).action (π.restrict H).action (hd b)
    hu' ⟨(j b).toContinuousLinearMap,(hj b).2⟩
  have hT : T ∈ boundedIntertwiners ((δ a).conjNormal g).action (δ b).action := by
    intro h y
    change (j b).toContinuousLinearMap.adjoint (π.action g⁻¹ (j a ((δ a).action (MulAut.conjNormal g h) y))) = _
    rw [(hj a).2]
    refine Eq.trans ?_ (hp h (π.action g⁻¹ (j a y)))
    change (j b).toContinuousLinearMap.adjoint ((π.action g⁻¹ * π.action (g * (h : G) * g⁻¹)) (j a y)) =
      (j b).toContinuousLinearMap.adjoint ((π.action h * π.action g⁻¹) (j a y))
    rw [← map_mul, ← map_mul, ← mul_assoc, inv_mul_cancel_left]
  have hz := intertwiner_zero_of_not_equivalent (σ := (δ a).conjNormal g)
    (fun h => hd a (MulAut.conjNormal g h)) (hd b) ((δ a).isIrreducible_conjNormal g (hj a).1)
    (hj b).1 hne ⟨T,hT⟩
  exact DFunLike.congr_fun hz x

set_option maxHeartbeats 600000 in
/-- A full intertwiner is determined by its entries in one complete
multiplicity block per orbit of restricted types. -/
theorem IsOrthogonalSumOf.commutant_le_of_conjugate_blocks (hr : (π.restrict H).IsOrthogonalSumOf δ)
    (hu : π.IsUnitary) {s : Finset (ι × ι)} (hs : CoversConjugateBlocks δ s) :
    Module.finrank ℂ π.commutant ≤ s.card := by
  classical
  obtain ⟨j,hj,ho,hsum⟩ := hr
  have hu' : (π.restrict H).IsUnitary := fun h => hu h
  have hd (c : ι) := isUnitary_of_isometricEmbedding (j c) (hj c).2 hu'
  have hsub : π.commutant ≤ (π.restrict H).commutant := by
    intro T ht
    refine (Subalgebra.mem_centralizer_iff ℂ).mpr ?_
    rintro _ ⟨g,rfl⟩
    exact (Subalgebra.mem_centralizer_iff ℂ).mp ht _ ⟨(g : G),rfl⟩
  let L : π.commutant →ₗ[ℂ] (π.restrict H).commutant :=
    Submodule.inclusion (show π.commutant.toSubmodule ≤ (π.restrict H).commutant.toSubmodule from hsub)
  choose f hf using fun b c => exists_intertwiner_test (hd b) (hd c) (hj b).1 (hj c).1
  let F : π.commutant →ₗ[ℂ] (↥s → ℂ) := LinearMap.pi fun p =>
    (f p.val.1 p.val.2).comp ((summandEntry (j p.val.1) (j p.val.2)).comp L)
  suffices hinj : Function.Injective F by
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro T hzero
  have he (b c : ι) (hp : (δ b).IsEquivalent (δ c) → (b,c) ∈ s) :
      summandEntry (j b) (j c) (L T) = 0 := by
    have hm := summandEntry_mem_boundedIntertwiners (j b) (j c) (hj b).2 (hj c).2 hu' (hd c) (L T)
    by_cases h : (δ b).IsEquivalent (δ c)
    · exact hf b c ⟨_,hm⟩ (congrFun hzero ⟨(b,c),hp h⟩)
    exact intertwiner_zero_of_not_equivalent (hd b) (hd c) (hj b).1 (hj c).1 h ⟨_,hm⟩
  have hkill (b : ι) (hp : ∀ c, (δ b).IsEquivalent (δ c) → (b,c) ∈ s) (x : (δ b).Space) :
      T.val (j b x) = 0 := by
    rw [← sum_adjoint_coordinates (π := π.restrict H) j ho hsum (T.val (j b x))]
    refine Finset.sum_eq_zero fun c _ => ?_
    change j c (summandEntry (j b) (j c) (L T) x) = 0
    rw [he b c (hp c), zero_apply, map_zero]
  have hall (a : ι) (x : (δ a).Space) : T.val (j a x) = 0 := by
    obtain ⟨g,hg⟩ := hs a
    have htrans : T.val (π.action g⁻¹ (j a x)) = 0 := by
      rw [← sum_adjoint_coordinates (π := π.restrict H) j ho hsum (π.action g⁻¹ (j a x)), map_sum]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases h : ((δ a).conjNormal g).IsEquivalent (δ b)
      · exact hkill b (fun c => hg b c h) _
      have hzero := congrArg (j b) (conjNormal_coordinate_zero hu j hj a b g h x)
      exact (congrArg T.val (hzero.trans (map_zero _))).trans (map_zero _)
    have ht : π.action g⁻¹ (T.val (j a x)) = T.val (π.action g⁻¹ (j a x)) :=
      DFunLike.congr_fun ((Subalgebra.mem_centralizer_iff ℂ).mp T.property _ ⟨g⁻¹,rfl⟩) _
    have hz := congrArg (π.action g) (ht.trans htrans)
    rwa [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self, map_zero] at hz
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := hsum x
  change T.val (∑ a, j a (y a)) = 0
  rw [map_sum]
  exact Finset.sum_eq_zero fun a _ => hall a _

/-- A multiplicity-one representative for every orbit suffices to bound
the commutant by the number of representatives. -/
theorem IsOrthogonalSumOf.commutant_le_of_conjugate_representatives
    (hr : (π.restrict H).IsOrthogonalSumOf δ) (hu : π.IsUnitary)
    {κ : Type k} [Fintype κ] (r : κ → ι)
    (hrep : ∀ a, ∃ t g, ((δ a).conjNormal g).IsEquivalent (δ (r t)))
    (hone : ∀ t b, (δ (r t)).IsEquivalent (δ b) → r t = b) :
    Module.finrank ℂ π.commutant ≤ Fintype.card κ := by
  classical
  let s := Finset.univ.image (fun t => (r t,r t))
  refine le_trans (hr.commutant_le_of_conjugate_blocks hu (s := s) ?_)
    (Finset.card_image_le.trans (le_of_eq (Finset.card_univ)))
  intro a
  obtain ⟨t,g,e,he⟩ := hrep a
  refine ⟨g,fun b c h₁ h₂ => ?_⟩
  obtain ⟨f,hf⟩ := h₁
  have hb : r t = b := by
    apply hone
    refine ⟨e.symm.trans f, fun h y => ?_⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [← he]
    simpa only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply] using hf h x
  subst b
  rw [← hone t c h₂]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ t)

/-- If all restricted types are conjugate to a single multiplicity-one
summand, the original representation is irreducible. -/
theorem IsOrthogonalSumOf.isIrreducible_of_transitive_restrict
    (hr : (π.restrict H).IsOrthogonalSumOf δ) (hu : π.IsUnitary) (r : ι)
    (hrep : ∀ a, ∃ g, ((δ a).conjNormal g).IsEquivalent (δ r))
    (hone : ∀ b, (δ r).IsEquivalent (δ b) → r = b) : π.IsIrreducible := by
  let := (finiteDimensional_commutant_of_restrict hu hr).1
  have h := hr.commutant_le_of_conjugate_representatives hu (fun _ : Fin 1 => r)
    (fun a => ⟨0,hrep a⟩) (fun _ => hone)
  obtain ⟨j,hj,_,_⟩ := hr
  let := (hj r).1.1
  have hn : Nontrivial π.Space := (j r).injective.nontrivial
  have hs := π.isOrthogonalSumOf_of_finrank_commutant_le (fun _ : Fin 1 => π) hu h
    (fun _ => hn) (fun _ => LinearIsometry.id) (fun _ _ _ => rfl)
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim) (fun x => ⟨fun _ => x,Fin.sum_univ_one _⟩)
  obtain ⟨_,h',_,_⟩ := hs
  exact (h' 0).1

end Langlands.RealReductive.HilbertRepresentation
