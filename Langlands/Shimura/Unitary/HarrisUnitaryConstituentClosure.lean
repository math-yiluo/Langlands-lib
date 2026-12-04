import Langlands.Shimura.Unitary.HarrisUnitaryConstituentAdmissible

/-!
# Closures of compact-stable subspaces of the constituent

Let `H` be a topologically irreducible closed invariant subspace of a square-integrable
realization `L` of `L²(Δ \ G¹)`, `V = harrisUnitaryConstituent L H` its compact-finite smooth
constituent, and `D = harrisUnitarySquareSumOperator Δ Y` the sum of the squares of the real
right derivatives along the real spanning family `Y` of `harrisUnitarySquareFamily`. This file
proves:

* `D` is symmetric for the square-integrable inner product, and so is `r(D)` for every
  polynomial with `r̄ = r` (`inner_smoothEmbedding_aeval_squareSum`);
* `D` preserves every subspace of `V` that is stable under the compact group
  (`squareSum_mem_of_compact_stable`), and every vector of such a subspace lies in a
  finite-dimensional compact-stable subspace of it (`exists_finite_compact_stable`);
* **closure recovery** (`starProjection_closure_map_mem`): if `M ⊆ V` is stable under the compact
  group and `W` is the closure of the image of `M` in `L²`, the orthogonal projection onto `W`
  maps the class of every element of `V` to the class of an element of `M`;
* **graph-norm approximation** (`exists_constituent_graph_approx`): if the image of `V` is
  dense in `H`, every smooth function with class in `H` is approximated by elements of `V`
  simultaneously in `L²` and in all real derivatives.
-/

noncomputable section

open MeasureTheory Polynomial
open scoped InnerProductSpace
open Langlands.Automorphic.CuspidalAdmissible

set_option autoImplicit false

namespace Langlands.Shimura

/-! ## Symmetric operators pulled back along an injective map -/

section Symmetric

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] (ι : E →ₗ[ℂ] F)

/-- Let `A` be symmetric for the inner product pulled back along an injective `ι`. On a
finite-dimensional `A`-stable subspace `U`, every vector is a sum of a vector of `ker A` and a
vector of `A(U)`, both in `U`. -/
theorem exists_eq_add_of_symmetric (hι : Function.Injective ι) (A : Module.End ℂ E)
    (hA : ∀ f g, ⟪ι (A f), ι g⟫_ℂ = ⟪ι f, ι (A g)⟫_ℂ) (U : Submodule ℂ E)
    [FiniteDimensional ℂ U] (hU : ∀ u ∈ U, A u ∈ U) {m : E} (hm : m ∈ U) :
    ∃ a ∈ U, A a = 0 ∧ ∃ u ∈ U, m = a + A u := by
  let S := A.restrict hU
  have hSv : ∀ u : U, (S u : E) = A u := fun u => rfl
  have hinf : LinearMap.ker S ⊓ LinearMap.range S = ⊥ := by
    rw [eq_bot_iff]
    rintro a ⟨ha1, u, rfl⟩
    rw [Submodule.mem_bot]
    have ha1' : A (A (u : E)) = 0 := by
      have := congrArg Subtype.val (LinearMap.mem_ker.mp ha1)
      rwa [hSv, hSv] at this
    have h0 : ⟪ι (A (u : E)), ι (A (u : E))⟫_ℂ = 0 := by
      rw [hA, ha1', map_zero, inner_zero_right]
    have h1 : ι (A (u : E)) = 0 := inner_self_eq_zero.mp h0
    apply Subtype.ext
    rw [hSv, ZeroMemClass.coe_zero]
    exact hι (h1.trans (map_zero ι).symm)
  have hsup : LinearMap.ker S ⊔ LinearMap.range S = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker S) (LinearMap.range S)
    have h2 := LinearMap.finrank_range_add_finrank_ker S
    rw [hinf, finrank_bot] at h1
    omega
  have hmem : (⟨m, hm⟩ : U) ∈ LinearMap.ker S ⊔ LinearMap.range S := by
    rw [hsup]
    exact Submodule.mem_top
  obtain ⟨a, ha, b, ⟨u, rfl⟩, hab⟩ := Submodule.mem_sup.mp hmem
  refine ⟨a, a.2, ?_, u, u.2, ?_⟩
  · have := congrArg Subtype.val (LinearMap.mem_ker.mp ha)
    rwa [hSv] at this
  · rw [← hSv]
    exact (congrArg Subtype.val hab).symm

/-- Projection onto the image of the kernel of a symmetric `A`: if every vector of `M` lies in
a finite-dimensional `A`-stable subspace of `M`, and `N = ker A ⊓ S` with `M ≤ S`, then the
orthogonal projection onto `ι(N)` maps `ι(M)` into `ι(M ⊓ N)`. -/
theorem starProjection_map_ker_mem (hι : Function.Injective ι) (A : Module.End ℂ E)
    (hA : ∀ f g, ⟪ι (A f), ι g⟫_ℂ = ⟪ι f, ι (A g)⟫_ℂ) {M S : Submodule ℂ E} (hMS : M ≤ S)
    (hfin : ∀ m ∈ M, ∃ U : Submodule ℂ E, U ≤ M ∧ FiniteDimensional ℂ U ∧
      (∀ u ∈ U, A u ∈ U) ∧ m ∈ U)
    [((LinearMap.ker A ⊓ S).map ι).HasOrthogonalProjection] :
    ∀ m ∈ M, ((LinearMap.ker A ⊓ S).map ι).starProjection (ι m) ∈
      (M ⊓ (LinearMap.ker A ⊓ S)).map ι := by
  intro m hm
  obtain ⟨U, hUM, hUf, hUA, hmU⟩ := hfin m hm
  obtain ⟨a, haU, ha0, u, -, rfl⟩ := exists_eq_add_of_symmetric ι hι A hA U hUA hmU
  have haN : a ∈ M ⊓ (LinearMap.ker A ⊓ S) := ⟨hUM haU, ha0, hMS (hUM haU)⟩
  have hQa : ((LinearMap.ker A ⊓ S).map ι).starProjection (ι a) = ι a :=
    Submodule.starProjection_eq_self_iff.mpr ⟨a, haN.2, rfl⟩
  have hQb : ((LinearMap.ker A ⊓ S).map ι).starProjection (ι (A u)) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [← hA, LinearMap.mem_ker.mp hx.1, map_zero, inner_zero_left]
  rw [map_add, map_add, hQa, hQb, add_zero]
  exact ⟨a, haN, rfl⟩

/-- **Closure recovery, abstract form.** Suppose that `ι(M ⊓ N)` is finite-dimensional and
that the orthogonal projection onto `ι(N)` maps `ι(M)` into `ι(M ⊓ N)`. Then the orthogonal
projection onto the closure `W` of `ι(M)` maps `ι(N)` into `ι(M)`. -/
theorem starProjection_closure_mem_of_kernel {M N : Submodule ℂ E}
    [FiniteDimensional ℂ ((M ⊓ N).map ι)] [(N.map ι).HasOrthogonalProjection]
    [(M.map ι).topologicalClosure.HasOrthogonalProjection]
    (hQ : ∀ m ∈ M, (N.map ι).starProjection (ι m) ∈ (M ⊓ N).map ι) {y : E} (hy : y ∈ N) :
    (M.map ι).topologicalClosure.starProjection (ι y) ∈ M.map ι := by
  have hQW : ∀ w ∈ (M.map ι).topologicalClosure,
      (N.map ι).starProjection w ∈ (M.map ι).topologicalClosure := by
    intro w hw
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hw ⊢
    refine map_mem_closure (N.map ι).starProjection.continuous hw fun x hx => ?_
    obtain ⟨m, hm, rfl⟩ := hx
    exact Submodule.map_mono inf_le_left (hQ m hm)
  have hcomm : (M.map ι).topologicalClosure.starProjection ((N.map ι).starProjection (ι y)) =
      (N.map ι).starProjection ((M.map ι).topologicalClosure.starProjection (ι y)) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hQW _ ((M.map ι).topologicalClosure.starProjection_apply_mem _)) fun w hw => ?_
    rw [← map_sub, Submodule.inner_starProjection_left_eq_right]
    exact Submodule.starProjection_inner_eq_zero _ _ (hQW w hw)
  have hQy : (N.map ι).starProjection (ι y) = ι y :=
    Submodule.starProjection_eq_self_iff.mpr ⟨y, hy, rfl⟩
  rw [← hQy, hcomm]
  have h1 : (M.map ι).topologicalClosure.starProjection (ι y) ∈
      ((M.map ι).topologicalClosure : Set F) :=
    (M.map ι).topologicalClosure.starProjection_apply_mem _
  rw [Submodule.topologicalClosure_coe] at h1
  have h2 := map_mem_closure (t := (((M ⊓ N).map ι : Submodule ℂ F) : Set F))
    (N.map ι).starProjection.continuous h1 fun x hx => by
      obtain ⟨m, hm, rfl⟩ := hx
      exact hQ m hm
  rw [(Submodule.closed_of_finiteDimensional _).closure_eq] at h2
  exact Submodule.map_mono inf_le_left h2

/-- Projection onto the image of a finite-dimensional `A`-stable subspace `U` commutes with a
symmetric `A` on images: `Q(ι z) = ι w` with `w ∈ U` and `Q(ι (A z)) = ι (A w)`. -/
theorem exists_starProjection_map_symmetric (A : Module.End ℂ E)
    (hA : ∀ f g, ⟪ι (A f), ι g⟫_ℂ = ⟪ι f, ι (A g)⟫_ℂ) (U : Submodule ℂ E)
    [(U.map ι).HasOrthogonalProjection] (hU : ∀ u ∈ U, A u ∈ U) (z : E) :
    ∃ w ∈ U, ι w = (U.map ι).starProjection (ι z) ∧
      (U.map ι).starProjection (ι (A z)) = ι (A w) := by
  obtain ⟨w, hwU, hw⟩ : (U.map ι).starProjection (ι z) ∈ U.map ι :=
    (U.map ι).starProjection_apply_mem _
  refine ⟨w, hwU, hw, ?_⟩
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨A w, hU w hwU, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  rw [← map_sub, ← map_sub, hA, map_sub, hw]
  exact Submodule.starProjection_inner_eq_zero _ _ ⟨A u, hU u hu, rfl⟩

/-- The orthogonal projection onto a subspace is at least as close as any of its elements. -/
theorem norm_sub_starProjection_le_of_mem (U : Submodule ℂ F) [U.HasOrthogonalProjection]
    (x : F) {u : F} (hu : u ∈ U) : ‖x - U.starProjection x‖ ≤ ‖x - u‖ := by
  rw [Submodule.starProjection_minimal]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ (⟨u, hu⟩ : U)

end Symmetric

open Langlands.Archimedean Langlands.QuotientIntegration

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "𝔤₀" => HarrisUnitaryLieModel n I d

variable (n I d) in
/-- The real spanning family `harrisUnitarySquareFamily`, reindexed by `Fin m`. -/
abbrev harrisUnitarySquareFamilyFin :
    Fin (Fintype.card (I × Fin n × Fin n × Bool)) → HarrisUnitaryLieModel n I d :=
  harrisUnitarySquareFamily n I d ∘ (Fintype.equivFin (I × Fin n × Fin n × Bool)).symm

variable {Δ : Subgroup (HarrisUnitaryGroup n I d)}

local notation "Q" => LeftQuotient Δ
local notation "S∞" => harrisUnitarySmoothQuotient n I d Δ
local notation "R∞" => harrisUnitarySmoothCompactAction n I d Δ
local notation "Yf" => harrisUnitarySquareFamilyFin n I d
local notation "Dsq" => harrisUnitarySquareSumOperator Δ (harrisUnitarySquareFamilyFin n I d)

local instance harrisUnitaryConstituentClosureAddCommGroup : AddCommGroup (harrisUnitarySmoothQuotient n I d Δ) :=
  Submodule.addCommGroup _

variable {π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ (harrisUnitarySmoothQuotient n I d Δ)}

/-- The inclusion of the real Lie model lands in the real form. -/
theorem harrisUnitaryLieModelInclusion_mem_realForm (Y : 𝔤₀) :
    harrisUnitaryLieModelInclusion n I d Y ∈ harrisUnitaryRealForm n I d := by
  change (Y : I → Matrix (Fin n) (Fin n) ℂ) +
    harrisArchimedeanInvolution n I d (Y : I → Matrix (Fin n) (Fin n) ℂ) = 0
  rw [mem_harrisUnitaryLieModel_iff.mp Y.2, add_neg_cancel]

/-! ## Symmetry of the elliptic operator -/

/-- Real right derivatives are skew-symmetric for the square-integrable inner product. -/
theorem inner_smoothEmbedding_realRightAction [CompactSpace Q]
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) (Y : 𝔤₀) (f g : S∞) :
    ⟪L.smoothEmbedding (harrisUnitaryRealRightAction Δ Y f), L.smoothEmbedding g⟫_ℂ =
      -⟪L.smoothEmbedding f, L.smoothEmbedding (harrisUnitaryRealRightAction Δ Y g)⟫_ℂ := by
  rw [harrisUnitaryRealRightAction_eq_lie hπ]
  exact eq_neg_of_add_eq_zero_left
    (inner_smoothEmbedding_lie_add hπ (harrisUnitaryLieModelInclusion_mem_realForm Y) L f g)

/-- The square-sum operator is symmetric for the square-integrable inner product. -/
theorem inner_smoothEmbedding_squareSum [CompactSpace Q]
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) (f g : S∞) :
    ⟪L.smoothEmbedding (Dsq f), L.smoothEmbedding g⟫_ℂ =
      ⟪L.smoothEmbedding f, L.smoothEmbedding (Dsq g)⟫_ℂ := by
  unfold harrisUnitarySquareSumOperator
  simp only [LinearMap.sum_apply, pow_two, Module.End.mul_apply, map_sum, sum_inner, inner_sum,
    inner_smoothEmbedding_realRightAction hπ L, neg_neg]

/-- `Re ⟪D f, f⟫ = -∑ ‖Y_k f‖²`. -/
theorem re_inner_smoothEmbedding_squareSum_self [CompactSpace Q]
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) (f : S∞) :
    (⟪L.smoothEmbedding (Dsq f), L.smoothEmbedding f⟫_ℂ).re =
      -∑ k, ‖L.smoothEmbedding (harrisUnitaryRealRightAction Δ (Yf k) f)‖ ^ 2 := by
  unfold harrisUnitarySquareSumOperator
  simp only [LinearMap.sum_apply, pow_two, Module.End.mul_apply, map_sum, sum_inner,
    Complex.re_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smoothEmbedding_realRightAction hπ L, Complex.neg_re, ← RCLike.re_to_complex,
    inner_self_eq_norm_mul_norm]

/-- Powers of the square-sum operator are symmetric. -/
theorem inner_smoothEmbedding_squareSum_pow [CompactSpace Q]
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) (k : ℕ) (f g : S∞) :
    ⟪L.smoothEmbedding ((Dsq ^ k) f), L.smoothEmbedding g⟫_ℂ =
      ⟪L.smoothEmbedding f, L.smoothEmbedding ((Dsq ^ k) g)⟫_ℂ := by
  induction k generalizing f g with
  | zero => simp
  | succ k ih =>
    have h1 : (Dsq ^ (k + 1)) f = (Dsq ^ k) (Dsq f) := by rw [pow_succ, Module.End.mul_apply]
    have h2 : (Dsq ^ (k + 1)) g = Dsq ((Dsq ^ k) g) := by rw [pow_succ', Module.End.mul_apply]
    rw [h1, h2, ih, inner_smoothEmbedding_squareSum hπ L]

/-- The formal adjoint of `q(D)` is `q̄(D)`, where `q̄` has conjugated coefficients. -/
theorem inner_smoothEmbedding_aeval_squareSum [CompactSpace Q]
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) (q : ℂ[X]) (f g : S∞) :
    ⟪L.smoothEmbedding (aeval Dsq q f), L.smoothEmbedding g⟫_ℂ =
      ⟪L.smoothEmbedding f,
        L.smoothEmbedding (aeval Dsq (q.map (starRingEnd ℂ)) g)⟫_ℂ := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add,
      map_add, inner_add_left, inner_add_right, hp, hq]
  | monomial k a =>
    rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, Module.End.mul_apply,
      Module.End.mul_apply, Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul,
      map_smul, inner_smul_left, inner_smul_right, inner_smoothEmbedding_squareSum_pow hπ L]

/-- `r = p · p̄` has real coefficients: `r̄ = r`. -/
theorem map_conj_mul_map_conj (p : ℂ[X]) :
    (p * p.map (starRingEnd ℂ)).map (starRingEnd ℂ) = p * p.map (starRingEnd ℂ) := by
  have hc : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by
    ext z
    simp
  rw [Polynomial.map_mul, Polynomial.map_map, hc, Polynomial.map_id, mul_comm]

/-! ## Stability -/

/-- The square-sum operator preserves the smooth functions whose class lies in a closed
invariant subspace. -/
theorem squareSum_mem [CompactSpace Q] (hn : 0 < n)
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) {H : Submodule ℂ (Lp ℂ 2 L.measure)}
    (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) {f : S∞} (hf : L.smoothEmbedding f ∈ H) :
    L.smoothEmbedding (Dsq f) ∈ H := by
  unfold harrisUnitarySquareSumOperator
  simp only [LinearMap.sum_apply, pow_two, Module.End.mul_apply, map_sum,
    harrisUnitaryRealRightAction_eq_lie hπ]
  exact Submodule.sum_mem _ fun k _ => smoothEmbedding_lie_mem hn hπ L hHc hHi _
    (smoothEmbedding_lie_mem hn hπ L hHc hHi _ hf)

/-- Every element of a compact-stable subspace of the constituent lies in a finite-dimensional
compact-stable subspace of it. -/
theorem exists_finite_compact_stable (L : HarrisUnitaryQuotientL2 n I d Δ)
    {H : Submodule ℂ (Lp ℂ 2 L.measure)} {M : Submodule ℂ S∞}
    (hMV : M ≤ harrisUnitaryConstituent L H)
    (hMK : ∀ k : harrisUnitaryCompact n I d, ∀ m ∈ M, R∞ k m ∈ M) {y : S∞} (hy : y ∈ M) :
    ∃ U : Submodule ℂ S∞, U ≤ M ∧ FiniteDimensional ℂ U ∧
      (∀ k : harrisUnitaryCompact n I d, ∀ u ∈ U, R∞ k u ∈ U) ∧ y ∈ U := by
  refine ⟨Langlands.FiniteVectors.orbitSpan R∞ y, ?_, (hMV hy).2, fun k u hu =>
    (Langlands.FiniteVectors.orbitSubrepresentation R∞ y).apply_mem_toSubmodule k hu,
    Langlands.FiniteVectors.self_mem_orbitSpan R∞ y⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  exact hMK k y hy

/-- The square-sum operator preserves every compact-stable subspace of the constituent of an
irreducible summand. On the constituent it is `c - ∑ (1 + ε^i_a ε^i_b) π(E^i_{ab})
π(E^i_{ba})` with compact matrix units. -/
theorem squareSum_mem_of_compact_stable [CompactSpace Q] (hn : 0 < n)
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) {H : Submodule ℂ (Lp ℂ 2 L.measure)}
    (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) (hH0 : H ≠ ⊥)
    (hHirr : ∀ T : Submodule ℂ (Lp ℂ 2 L.measure), T ≤ H →
      IsClosed (T : Set (Lp ℂ 2 L.measure)) →
      (∀ g f, f ∈ T → L.rightAction g f ∈ T) → T = ⊥ ∨ T = H)
    {U : Submodule ℂ S∞} (hUV : U ≤ harrisUnitaryConstituent L H)
    (hUK : ∀ k : harrisUnitaryCompact n I d, ∀ u ∈ U, R∞ k u ∈ U) :
    ∀ u ∈ U, Dsq u ∈ U := by
  obtain ⟨c, hc⟩ := exists_harrisUnitaryCasimir_eq_smul hn hπ L hHc hHi hH0 hHirr
  have hV := harrisUnitaryConstituent_lie hn hπ L hHc hHi
  let W : Submodule ℂ (Unit → harrisUnitaryConstituent L H) :=
    (U.comap (harrisUnitaryConstituent L H).subtype).comap (LinearMap.proj ())
  have hW : ∀ k, IsPiStable
      (harrisUnitaryRestrictCompact _ (harrisUnitaryConstituent_compact L hHi) k) W :=
    fun k w hw => hUK k _ hw
  obtain ⟨T, hT, hres⟩ : ∃ T : Module.End ℂ (harrisUnitaryConstituent L H), IsPiStable T W ∧
      ∀ v : harrisUnitaryConstituent L H, (T v : S∞) = Dsq v :=
    ⟨_, isPiStable_harrisUnitaryCompactSquare hn _ _
      (harrisUnitaryConstituent_isGKModule hn hπ L hHc hHi).1 c W hW,
      harrisUnitarySquareSumOperator_restrict hπ _ hV (c := c) fun v hv => hc v hv.1⟩
  intro u hu
  have h2 : (T ⟨u, hUV hu⟩ : S∞) ∈ U := hT (fun _ => ⟨u, hUV hu⟩) hu
  rw [hres] at h2
  exact h2

/-! ## Closure recovery -/

/-- **Closure recovery.** Let `M` be a subspace of the constituent of an irreducible summand
`H` that is stable under the compact group, and `W` the closure of its image in `L²`. The
orthogonal projection onto `W` maps the class of every element of the constituent to the class
of an element of `M`. -/
theorem starProjection_closure_map_mem [CompactSpace Q] (hn : 0 < n)
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) {H : Submodule ℂ (Lp ℂ 2 L.measure)}
    (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) (hH0 : H ≠ ⊥)
    (hHirr : ∀ T : Submodule ℂ (Lp ℂ 2 L.measure), T ≤ H →
      IsClosed (T : Set (Lp ℂ 2 L.measure)) →
      (∀ g f, f ∈ T → L.rightAction g f ∈ T) → T = ⊥ ∨ T = H)
    {M : Submodule ℂ S∞} (hMV : M ≤ harrisUnitaryConstituent L H)
    (hMK : ∀ k : harrisUnitaryCompact n I d, ∀ m ∈ M, R∞ k m ∈ M)
    [(M.map L.smoothEmbedding).topologicalClosure.HasOrthogonalProjection]
    {y : S∞} (hy : y ∈ harrisUnitaryConstituent L H) :
    (M.map L.smoothEmbedding).topologicalClosure.starProjection (L.smoothEmbedding y) ∈
      M.map L.smoothEmbedding := by
  have hDK : ∀ {U : Submodule ℂ S∞}, U ≤ harrisUnitaryConstituent L H →
      (∀ k : harrisUnitaryCompact n I d, ∀ u ∈ U, R∞ k u ∈ U) → ∀ u ∈ U, Dsq u ∈ U :=
    fun hUV hUK => squareSum_mem_of_compact_stable hn hπ L hHc hHi hH0 hHirr hUV hUK
  obtain ⟨U, hUV, hUf, hUK, hyU⟩ := exists_finite_compact_stable L (le_refl _)
    (harrisUnitaryConstituent_compact L hHi) hy
  obtain ⟨p, hpm, hpy⟩ : ∃ p : ℂ[X], p.Monic ∧ aeval Dsq p y = 0 :=
    ⟨_, LinearMap.charpoly_monic _, aeval_charpoly_restrict_apply Dsq (hDK hUV hUK) hyU⟩
  obtain ⟨r, hrm, hrr, hry⟩ : ∃ r : ℂ[X], r.Monic ∧ r.map (starRingEnd ℂ) = r ∧
      aeval Dsq r y = 0 :=
    ⟨p * p.map (starRingEnd ℂ), hpm.mul (hpm.map _), map_conj_mul_map_conj p, by
      rw [mul_comm, aeval_mul, Module.End.mul_apply, hpy, map_zero]⟩
  have hsym : ∀ f g : S∞, ⟪L.smoothEmbedding (aeval Dsq r f), L.smoothEmbedding g⟫_ℂ =
      ⟪L.smoothEmbedding f, L.smoothEmbedding (aeval Dsq r g)⟫_ℂ := by
    intro f g
    rw [inner_smoothEmbedding_aeval_squareSum hπ L, hrr]
  have hker := finiteDimensional_harrisUnitarySmoothQuotient_squareSumKernel Δ _
    span_harrisUnitarySquareFamily_equivFin r hrm
  have hNf : FiniteDimensional ℂ
      (LinearMap.ker (aeval Dsq r) ⊓ H.comap L.smoothEmbedding : Submodule ℂ S∞) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have hMNf : FiniteDimensional ℂ
      ((M ⊓ (LinearMap.ker (aeval Dsq r) ⊓ H.comap L.smoothEmbedding)).map L.smoothEmbedding) :=
    Module.Finite.map _ _
  have hQ := starProjection_map_ker_mem L.smoothEmbedding L.smoothEmbedding_injective
    (aeval Dsq r) hsym (S := H.comap L.smoothEmbedding) (fun m hm => (hMV hm).1)
    (fun m hm => by
      obtain ⟨Um, hUmM, hUmf, hUmK, hmUm⟩ := exists_finite_compact_stable L hMV hMK hm
      exact ⟨Um, hUmM, hUmf,
        fun u hu => aeval_mem_of_stable Dsq (hDK (hUmM.trans hMV) hUmK) r hu, hmUm⟩)
  exact starProjection_closure_mem_of_kernel L.smoothEmbedding hQ ⟨hry, hy.1⟩

/-! ## Graph-norm approximation -/

/-- A real right derivative is bounded by the elliptic quantity `∑ ‖Y_k f‖²`. -/
theorem exists_norm_realRightAction_sq_le (L : HarrisUnitaryQuotientL2 n I d Δ) (Y : 𝔤₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : S∞,
      ‖L.smoothEmbedding (harrisUnitaryRealRightAction Δ Y f)‖ ^ 2 ≤
        C * ∑ k, ‖L.smoothEmbedding (harrisUnitaryRealRightAction Δ (Yf k) f)‖ ^ 2 := by
  have hY : Y ∈ Submodule.span ℝ (Set.range Yf) := by
    rw [span_harrisUnitarySquareFamily_equivFin]
    exact Submodule.mem_top
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hY
  refine ⟨∑ k, a k ^ 2, Finset.sum_nonneg fun k _ => sq_nonneg _, fun f => ?_⟩
  have hexp : L.smoothEmbedding (harrisUnitaryRealRightAction Δ Y f) =
      ∑ k, a k • L.smoothEmbedding (harrisUnitaryRealRightAction Δ (Yf k) f) := by
    rw [← ha, map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, LinearMap.smul_apply, LinearMap.map_smul_of_tower]
  have hle : ‖L.smoothEmbedding (harrisUnitaryRealRightAction Δ Y f)‖ ≤
      ∑ k, |a k| * ‖L.smoothEmbedding (harrisUnitaryRealRightAction Δ (Yf k) f)‖ := by
    rw [hexp]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    rw [norm_smul, Real.norm_eq_abs]
  calc ‖L.smoothEmbedding (harrisUnitaryRealRightAction Δ Y f)‖ ^ 2
      ≤ (∑ k, |a k| * ‖L.smoothEmbedding (harrisUnitaryRealRightAction Δ (Yf k) f)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ ≤ (∑ k, |a k| ^ 2) *
        ∑ k, ‖L.smoothEmbedding (harrisUnitaryRealRightAction Δ (Yf k) f)‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ k, a k ^ 2) *
        ∑ k, ‖L.smoothEmbedding (harrisUnitaryRealRightAction Δ (Yf k) f)‖ ^ 2 := by
        simp only [sq_abs]

/-- **Graph-norm approximation.** If the image of the constituent is dense in `H`, then every
smooth function `z` with class in `H` is approximated by an element `v` of the constituent with
`‖z - v‖ ≤ η` and `∑ ‖Y_k (z - v)‖² ≤ η²`. -/
theorem exists_constituent_graph_approx [CompactSpace Q] (hn : 0 < n)
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) {H : Submodule ℂ (Lp ℂ 2 L.measure)}
    (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) (hH0 : H ≠ ⊥)
    (hHirr : ∀ T : Submodule ℂ (Lp ℂ 2 L.measure), T ≤ H →
      IsClosed (T : Set (Lp ℂ 2 L.measure)) →
      (∀ g f, f ∈ T → L.rightAction g f ∈ T) → T = ⊥ ∨ T = H)
    (hdense : H ≤ ((harrisUnitaryConstituent L H).map L.smoothEmbedding).topologicalClosure)
    {z : S∞} (hz : L.smoothEmbedding z ∈ H) {η : ℝ} (hη : 0 < η) :
    ∃ v ∈ harrisUnitaryConstituent L H,
      ‖L.smoothEmbedding z - L.smoothEmbedding v‖ ≤ η ∧
      ∑ k, ‖L.smoothEmbedding (harrisUnitaryRealRightAction Δ (Yf k) (z - v))‖ ^ 2 ≤
        η ^ 2 := by
  have happrox : ∀ x ∈ H, ∃ v ∈ harrisUnitaryConstituent L H, ‖x - L.smoothEmbedding v‖ < η := by
    intro x hx
    have hx' := hdense hx
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hx'
    obtain ⟨_, ⟨v, hv, rfl⟩, hd⟩ := hx' η hη
    exact ⟨v, hv, by rwa [← dist_eq_norm]⟩
  obtain ⟨v₁, hv₁, h₁⟩ := happrox _ hz
  obtain ⟨v₂, hv₂, h₂⟩ := happrox _ (squareSum_mem hn hπ L hHc hHi hz)
  obtain ⟨U₁, hU₁V, hU₁f, hU₁K, hv₁U⟩ := exists_finite_compact_stable L (le_refl _)
    (harrisUnitaryConstituent_compact L hHi) hv₁
  obtain ⟨U₂, hU₂V, hU₂f, hU₂K, hv₂U⟩ := exists_finite_compact_stable L (le_refl _)
    (harrisUnitaryConstituent_compact L hHi) hv₂
  have hUV : U₁ ⊔ U₂ ≤ harrisUnitaryConstituent L H := sup_le hU₁V hU₂V
  have hUK : ∀ k : harrisUnitaryCompact n I d, ∀ u ∈ U₁ ⊔ U₂, R∞ k u ∈ U₁ ⊔ U₂ := by
    intro k u hu
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
    rw [map_add]
    exact Submodule.add_mem_sup (hU₁K k a ha) (hU₂K k b hb)
  have hUD := squareSum_mem_of_compact_stable hn hπ L hHc hHi hH0 hHirr hUV hUK
  have hU'f : FiniteDimensional ℂ ((U₁ ⊔ U₂).map L.smoothEmbedding) := Module.Finite.map _ _
  obtain ⟨w, hwU, hw, hQD⟩ := exists_starProjection_map_symmetric L.smoothEmbedding Dsq
    (inner_smoothEmbedding_squareSum hπ L) (U₁ ⊔ U₂) hUD z
  have hn1 : ‖L.smoothEmbedding z - L.smoothEmbedding w‖ ≤ η := by
    rw [hw]
    exact (norm_sub_starProjection_le_of_mem ((U₁ ⊔ U₂).map L.smoothEmbedding) _
      (Submodule.mem_map_of_mem (Submodule.mem_sup_left hv₁U))).trans h₁.le
  have hn2 : ‖L.smoothEmbedding (Dsq z) - L.smoothEmbedding (Dsq w)‖ ≤ η := by
    rw [← hQD]
    exact (norm_sub_starProjection_le_of_mem ((U₁ ⊔ U₂).map L.smoothEmbedding) _
      (Submodule.mem_map_of_mem (Submodule.mem_sup_right hv₂U))).trans h₂.le
  refine ⟨w, hUV hwU, hn1, ?_⟩
  rw [← neg_neg (∑ k, _), ← re_inner_smoothEmbedding_squareSum_self hπ L]
  calc -(⟪L.smoothEmbedding (Dsq (z - w)), L.smoothEmbedding (z - w)⟫_ℂ).re
      ≤ ‖⟪L.smoothEmbedding (Dsq (z - w)), L.smoothEmbedding (z - w)⟫_ℂ‖ :=
        (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    _ ≤ ‖L.smoothEmbedding (Dsq (z - w))‖ * ‖L.smoothEmbedding (z - w)‖ := norm_inner_le_norm _ _
    _ ≤ η * η := by
        rw [map_sub, map_sub, map_sub]
        exact mul_le_mul hn2 hn1 (norm_nonneg _) hη.le
    _ = η ^ 2 := (sq η).symm

end Langlands.Shimura
