import Langlands.Representation.RealReductive.CoefficientAsymptoticsInputs
import Langlands.Representation.RealReductive.ZeroLeviCompactTranslateLimit

/-! # Compact relations for common face samples -/

noncomputable section

open Filter Langlands.Archimedean Langlands.FiniteVectors
open scoped InnerProductSpace Topology

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

universe u v w i

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private abbrev FaceParameters (P : ParabolicPair R) :=
  R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact

private theorem exists_finite_span_relations {A B : Type*} [AddCommGroup B] [Module ℂ B]
    [FiniteDimensional ℂ B] (a : A → B) :
    ∃ (n : ℕ) (k : Fin n → A) (c : A → Fin n → ℂ), ∀ l, a l = ∑ j, c l j • a (k j) := by
  classical
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range a)).mp
    (IsNoetherian.noetherian (Submodule.span ℂ (Set.range a)))
  let e : s ≃ Fin s.card := (Fintype.equivFin s).trans (finCongr (Fintype.card_coe s))
  choose k hk using fun j : s => hs j.property
  let b (j : Fin s.card) := k (e.symm j)
  have hrange : Set.range (a ∘ b) = (s : Set B) := by
    ext z
    constructor
    · rintro ⟨j, rfl⟩
      rw [Function.comp_apply, show a (b j) = (e.symm j).val from hk _]
      exact (e.symm j).property
    · intro hz
      let j : s := ⟨z, hz⟩
      refine ⟨e j, ?_⟩
      change a (k (e.symm (e j))) = z
      rw [e.symm_apply_apply, hk j]
  have hrep (l : A) : ∃ c : Fin s.card → ℂ, a l = ∑ j, c j • a (b j) := by
    have hmem : a l ∈ Submodule.span ℂ (Set.range (a ∘ b)) := by
      rw [hrange, ← hspan]
      exact Submodule.subset_span ⟨l, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
    exact ⟨c, hc.symm⟩
  choose c hc using hrep
  exact ⟨_, b, c, hc⟩

/-- Common weighted split samples preserve compact translation of the
matrix coefficients. They give a fixed finite set of left translation
relations for all source vectors, and compact bifiniteness on the zero Levi. -/
def FaceRayCompactCoefficientRelationsStatement : Prop :=
  ∀ (π : HilbertRepresentation.{v, w} G), π.IsUnitary →
    let V := harishChandraSpace R π.toFrechet
    ∀ (x : V),
      let f (y : V) (g : G) := @inner ℂ π.Space _ x.val (π.action g y.val)
      ∀ {ι : Type i} [Fintype ι] (shift : ℝ → ι → P.splitPart) (weight : ℝ → ι → ℂ)
        (L : V → FaceParameters P → ℂ),
        (∀ y (a : FaceParameters P), Tendsto (fun t : ℝ =>
          ∑ j, weight t j * f y ((a.1 : G) * ((P.splitPartExp (shift t j) : G) * (a.2.1 : G)) * (a.2.2 : G)))
          atTop (𝓝 (L y a))) →
        (∀ y b₁ b₂ (a b : P.zeroLevi.maximalCompact) m,
          L y (b₁ * P.zeroLeviCompactMap a, m, P.zeroLeviCompactMap b * b₂) =
            L y (b₁, (a : P.zeroLeviSubgroup) * m * b, b₂)) ∧
        ∀ (k₁ : R.maximalCompact),
          (∀ (k : P.zeroLevi.maximalCompact) y m,
            L (harishChandraKAction R π.toFrechet (P.zeroLeviCompactMap k) y) (k₁, m, 1) =
              L y (k₁, m * (k : P.zeroLeviSubgroup), 1)) ∧
          (∃ (n : ℕ) (k : Fin n → P.zeroLevi.maximalCompact)
            (c : P.zeroLevi.maximalCompact → Fin n → ℂ),
            ∀ (l : P.zeroLevi.maximalCompact) y m, L y (k₁, (l : P.zeroLeviSubgroup) * m, 1) =
              ∑ j, c l j * L y (k₁, ((k j : P.zeroLevi.maximalCompact) : P.zeroLeviSubgroup) * m, 1)) ∧
          ∀ y, IsKBifiniteFunction P.zeroLevi (fun m => L y (k₁, m, 1))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
theorem faceRayCompactCoefficientRelations : FaceRayCompactCoefficientRelationsStatement.{u, v, w, i} P := by
  intro π hu V x f ι _ shift weight L hlim
  let sample (y : V) (a : FaceParameters P) (t : ℝ) :=
    ∑ j, weight t j * f y ((a.1 : G) * ((P.splitPartExp (shift t j) : G) * (a.2.1 : G)) * (a.2.2 : G))
  have hcov (y : V) (b₁ b₂ : R.maximalCompact) (a b : P.zeroLevi.maximalCompact) (m : P.zeroLeviSubgroup) :
      L y (b₁ * P.zeroLeviCompactMap a, m, P.zeroLeviCompactMap b * b₂) =
        L y (b₁, (a : P.zeroLeviSubgroup) * m * b, b₂) := by
    apply tendsto_nhds_unique (hlim y _)
    refine (hlim y _).congr fun t => ?_
    change sample y _ t = sample y _ t
    refine Finset.sum_congr rfl fun j _ => ?_
    let e := P.splitPartExp (shift t j)
    let aG : P.leviSubgroup := ⟨((a : P.zeroLeviSubgroup) : G), a.val.property.1⟩
    have he : Commute (aG : G) (e : G) :=
      (P.commute_splitPartExp aG (shift t j)).map P.leviSubgroup.subtype
    have hg : (b₁ : G) * ((e : G) * ((aG : G) * (m : G) * ((b : P.zeroLeviSubgroup) : G))) * b₂ =
        ((b₁ : G) * (aG : G)) * ((e : G) * (m : G)) * (((b : P.zeroLeviSubgroup) : G) * b₂) := by
      rw [mul_assoc (b₁ : G) (aG : G), ← mul_assoc (aG : G) (e : G), he.eq]
      simp only [mul_assoc]
    exact congrArg (fun g => weight t j * f y g) hg
  refine ⟨hcov, fun k₁ => ⟨?_, ?_, ?_⟩⟩
  · intro k y m
    have he : L (harishChandraKAction R π.toFrechet (P.zeroLeviCompactMap k) y) (k₁, m, 1) =
        L y (k₁, m, P.zeroLeviCompactMap k) := by
      apply tendsto_nhds_unique (hlim _ _)
      refine (hlim y _).congr fun t => ?_
      change sample y _ t = sample (harishChandraKAction R π.toFrechet (P.zeroLeviCompactMap k) y) _ t
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [f, Subgroup.coe_one, mul_one, map_mul, mul_apply_eq_comp]
      rfl
    exact he.trans (by simpa using hcov y k₁ 1 1 k m)
  · let ρ := (linearRepresentation π.action).comp R.maximalCompact.subtype
    let A := orbitSpan ρ x.val
    let _ : FiniteDimensional ℂ A := HarishChandraSpace.kFinite (R := R) (π := π.toFrechet) x.property
    let K := P.zeroLevi.maximalCompact
    let a (l : K) : A :=
      ⟨π.action (((k₁ * P.zeroLeviCompactMap l)⁻¹ : R.maximalCompact) : G) x.val,
        action_mem_orbitSpan ρ (k₁ * P.zeroLeviCompactMap l)⁻¹ x.val⟩
    obtain ⟨n, k, c, hc⟩ := exists_finite_span_relations a
    have hmove (l : K) (z : π.Space) :
        @inner ℂ π.Space _ x.val (π.action ((k₁ * P.zeroLeviCompactMap l : R.maximalCompact) : G) z) =
          ⟪(a l : π.Space), z⟫_ℂ :=
      Archimedean.FormalAdjointCommutant.inner_map_right π.action hu _ x.val z
    have hrel (l : K) (y : V) (g : G) :
        f y (((k₁ * P.zeroLeviCompactMap l : R.maximalCompact) : G) * g) =
          ∑ j, star (c l j) * f y (((k₁ * P.zeroLeviCompactMap (k j) : R.maximalCompact) : G) * g) := by
      have ha' : (a l : π.Space) = ∑ j, c l j • (a (k j) : π.Space) := by
        change A.subtype (a l) = ∑ j, c l j • A.subtype (a (k j))
        simpa only [map_sum, map_smul] using congrArg A.subtype (hc l)
      simp only [f, map_mul, mul_apply_eq_comp, hmove]
      rw [ha', sum_inner]
      simp only [inner_smul_left]
      rfl
    refine ⟨n, k, fun l j => star (c l j), fun l y m => ?_⟩
    let p (l : K) : FaceParameters P := (k₁ * P.zeroLeviCompactMap l, m, 1)
    have hsum (t : ℝ) : sample y (p l) t = ∑ j, star (c l j) * sample y (p (k j)) t := by
      let g (u : ι) := (P.splitPartExp (shift t u) : G) * (m : G)
      simp only [sample, p, Subgroup.coe_one, mul_one]
      calc
        _ = ∑ u, weight t u * ∑ j, star (c l j) * f y
            (((k₁ * P.zeroLeviCompactMap (k j) : R.maximalCompact) : G) * g u) :=
          Finset.sum_congr rfl fun u _ => congrArg (fun z => weight t u * z) (hrel l y (g u))
        _ = _ := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ => by ring
    have ht := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun j _ =>
      (hlim y (p (k j))).const_mul (star (c l j))
    have hr := tendsto_nhds_unique (hlim y (p l)) (ht.congr fun t => (hsum t).symm)
    have hp (l : K) : L y (p l) = L y (k₁, (l : P.zeroLeviSubgroup) * m, 1) := by
      simpa only [p, map_one, one_mul, Subgroup.coe_one, mul_one] using hcov y k₁ 1 l 1 m
    simpa only [hp] using hr
  · intro y
    have hK : IsKBifiniteFunction R (f y) :=
      isKBifiniteFunction_coefficient π (fun g => hu g) x.val y.val
        (HarishChandraSpace.kFinite (R := R) (π := π.toFrechet) x.property)
        (HarishChandraSpace.kFinite (R := R) (π := π.toFrechet) y.property)
    obtain ⟨b, k, hb⟩ := exists_compactTranslateBasis (f y) hK
    obtain ⟨M, hM, hMK⟩ := P.zeroLeviCompactTranslateLimit (f y) b shift weight
      (fun j m => L y ((k j).1, m, (k j).2)) fun j m => (hlim y ((k j).1, m, (k j).2)).congr fun t =>
        Finset.sum_congr rfl fun s _ => by rw [hb]
    let v : compactTranslateSpace R (f y) :=
      ⟨biTranslate (k₁ : G) ((1 : R.maximalCompact) : G) (f y),
        biTranslate_mem_compactTranslateSpace (f y) (k₁, 1) (mem_compactTranslateSpace (f y))⟩
    have he : M v = fun m => L y (k₁, m, 1) := by
      funext m
      exact tendsto_nhds_unique (hM v m) (hlim y (k₁, m, 1))
    rw [← he]
    exact hMK v

end Langlands.RealReductive.CoefficientExpansion
