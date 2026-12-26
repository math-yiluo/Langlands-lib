import Langlands.Stabilization.Local.Weighted.ScaledRhoStatement
import Langlands.Stabilization.Local.Weighted.RootIntervals
import Langlands.Stabilization.Local.Weighted.RootScalingProof
import Langlands.Stabilization.Local.Weighted.ModifiedRhoProof

/-! # Locality and ray sums for the scaled coefficients

This file proves `ScaledRhoLaws`, the coefficient calculation of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.8(7)–(8). The proof uses
`RootIntervals` for the scaled roots, which form a root set with the same Levi flats by
`RootScalingLaws`, and the subtraction and locality clauses of `SplitRhoLaws`.

The lemmas on rays and projections that involve unions or erasures take `DecidableEq` as an
instance argument, so that they apply to the decidability instances elaborated in
`ScaledRhoLaws`. -/

open Classical Langlands.GMFamily Finset

universe u v w x y

namespace Langlands.Stabilization.Local.Weighted

namespace ScaledRhoProof

section Rays

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- `q` lies on the positive rational ray of `p`. -/
def OnRay (p q : A) : Prop := ∃ t : ℚ, 0 < t ∧ q = (t : ℝ) • p

theorem onRay_refl (p : A) : OnRay p p := ⟨1, one_pos, by simp⟩

theorem OnRay.trans {p q r : A} (h : OnRay p q) (h' : OnRay q r) : OnRay p r := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨t * s, mul_pos ht hs, by rw [Rat.cast_mul, mul_smul]⟩

theorem OnRay.symm {p q : A} (h : OnRay p q) : OnRay q p := by
  obtain ⟨t, ht, rfl⟩ := h
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  exact ⟨t⁻¹, inv_pos.mpr ht, by rw [Rat.cast_inv, inv_smul_smul₀ ht']⟩

theorem OnRay.ne_zero {p q : A} (h : OnRay p q) (hp : p ≠ 0) : q ≠ 0 := by
  obtain ⟨t, ht, rfl⟩ := h
  exact smul_ne_zero (by exact_mod_cast ht.ne') hp

theorem onRay_nsmul (p : A) {n : ℕ} (hn : 0 < n) : OnRay p (n • p) :=
  ⟨n, by exact_mod_cast hn, by rw [Rat.cast_natCast, Nat.cast_smul_eq_nsmul]⟩

theorem mem_rationalRay {S : Finset A} {p q : A} :
    q ∈ rationalRay S p ↔ q ∈ S ∧ OnRay p q := by
  simp only [rationalRay, mem_filter, OnRay]

theorem rationalRay_congr (S : Finset A) {p q : A} (h : OnRay p q) :
    rationalRay S p = rationalRay S q := by
  ext r
  simp only [mem_rationalRay]
  exact and_congr_right fun _ => ⟨fun hr => h.symm.trans hr, fun hr => h.trans hr⟩

variable {W : Type*} [AddCommMonoid W]

/-- Group a sum over the members of `V` satisfying `P` according to their positive rational
rays in a larger set `Z`. -/
theorem sum_filter_eq_sum_rays [DecidableEq A] (Z V : Finset A) (hV : V ⊆ Z) (F : A → W)
    (P : A → Prop) [DecidablePred P] :
    ∑ β ∈ V with P β, F β =
      ∑ C ∈ (Z.filter P).image (rationalRay Z),
        ∑ β ∈ V.filter P with rationalRay Z β = C, F β := by
  refine (sum_fiberwise_of_maps_to (fun β hβ => ?_) F).symm
  obtain ⟨hβV, hβP⟩ := mem_filter.1 hβ
  exact mem_image_of_mem _ (mem_filter.2 ⟨hV hβV, hβP⟩)

/-- If two finite sets have equal sums on all positive rational rays through their members,
then they have equal sums over any union of such rays. -/
theorem sum_filter_eq_of_raySums [DecidableEq A] {X Y : Finset A} {f g : A → W}
    (h : ∀ β ∈ X ∪ Y, ∑ γ ∈ rationalRay X β, f γ = ∑ γ ∈ rationalRay Y β, g γ)
    (P : A → Prop) [DecidablePred P] (hP : ∀ p q, OnRay p q → P p → P q) :
    ∑ β ∈ X with P β, f β = ∑ β ∈ Y with P β, g β := by
  have hfib : ∀ V ⊆ X ∪ Y, ∀ z ∈ (X ∪ Y).filter P,
      (V.filter P).filter (fun β => rationalRay (X ∪ Y) β = rationalRay (X ∪ Y) z) =
        rationalRay V z := by
    intro V hV z hz
    ext β
    simp only [mem_filter, mem_rationalRay]
    constructor
    · rintro ⟨⟨hβ, -⟩, he⟩
      have hself : β ∈ rationalRay (X ∪ Y) β := mem_rationalRay.2 ⟨hV hβ, onRay_refl β⟩
      rw [he, mem_rationalRay] at hself
      exact ⟨hβ, hself.2⟩
    · rintro ⟨hβ, hzβ⟩
      exact ⟨⟨hβ, hP z β hzβ (mem_filter.1 hz).2⟩, (rationalRay_congr _ hzβ).symm⟩
  rw [sum_filter_eq_sum_rays (X ∪ Y) X subset_union_left f P,
    sum_filter_eq_sum_rays (X ∪ Y) Y subset_union_right g P]
  refine sum_congr rfl fun C hC => ?_
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hC
  rw [hfib X subset_union_left z hz, hfib Y subset_union_right z hz]
  exact h z (mem_filter.1 hz).1

end Rays

section Projection

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  (b : Submodule ℝ A)

theorem restrict_smul (t : ℝ) (p : A) : restrictedRoot b (t • p) = t • restrictedRoot b p :=
  map_smul b.orthogonalProjectionOnto t p

theorem restrict_zsmul (n : ℤ) (p : A) : restrictedRoot b (n • p) = n • restrictedRoot b p :=
  map_zsmul b.orthogonalProjectionOnto n p

theorem restrict_nsmul (n : ℕ) (p : A) : restrictedRoot b (n • p) = n • restrictedRoot b p :=
  map_nsmul b.orthogonalProjectionOnto n p

theorem restrict_sum {ι : Type*} (s : Finset ι) (f : ι → A) :
    restrictedRoot b (∑ i ∈ s, f i) = ∑ i ∈ s, restrictedRoot b (f i) :=
  map_sum b.orthogonalProjectionOnto f s

theorem OnRay.restrict {p q : A} (h : OnRay p q) :
    OnRay (restrictedRoot b p) (restrictedRoot b q) := by
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, ht, restrict_smul b _ _⟩

/-- The sum of projected coefficients over a nonzero positive rational ray of `b` is the
projection of the sum of the coefficients over the roots whose projections lie on it. -/
theorem sum_rationalRay_projectedRho [DecidableEq A] (X : Finset A) (f : A → A) {α : b}
    (hα : α ≠ 0) :
    ∑ δ ∈ rationalRay ((restrictedRoots b X).erase 0) α, projectedRho b X f δ =
      restrictedRoot b (∑ β ∈ X with OnRay α (restrictedRoot b β), f β) := by
  have hmaps : ∀ β ∈ X.filter (fun β => OnRay α (restrictedRoot b β)),
      restrictedRoot b β ∈ rationalRay ((restrictedRoots b X).erase 0) α := by
    intro β hβ
    obtain ⟨hX, hr⟩ := mem_filter.1 hβ
    refine mem_rationalRay.2 ⟨mem_erase.2 ⟨hr.ne_zero hα, ?_⟩, hr⟩
    simp only [restrictedRoots, mem_image]
    exact ⟨β, hX, rfl⟩
  rw [restrict_sum, ← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun δ hδ => ?_
  unfold projectedRho
  refine sum_congr ?_ fun _ _ => rfl
  ext β
  simp only [mem_filter]
  constructor
  · rintro ⟨hX, rfl⟩
    exact ⟨⟨hX, (mem_rationalRay.1 hδ).2⟩, rfl⟩
  · rintro ⟨⟨hX, -⟩, he⟩
    exact ⟨hX, he⟩

end Projection

section Scaled

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {B : E → ℚ} {a : Submodule ℝ E}

theorem mem_restrictedRoots_erase {S : Finset E} {β : a} :
    β ∈ (restrictedRoots a S).erase 0 ↔ β ≠ 0 ∧ ∃ α ∈ S, restrictedRoot a α = β := by
  simp only [restrictedRoots, mem_erase, mem_image]

theorem mem_restrictedB {S : Finset E} {β : a} :
    β ∈ restrictedB S B a ↔ β ≠ 0 ∧ ∃ α ∈ S, restrictedRoot a (scaledRoot B α) = β := by
  simp only [restrictedB, restrictedRoots, scaledRoots, mem_erase, image_image, mem_image,
    Function.comp_apply]

/-- The restriction of a scaled root lies on the positive rational ray of the restriction of
the root. -/
theorem onRay_restrict_scaledRoot (hB : AdmissibleB R B) {α : E} (hα : α ∈ R) :
    OnRay (restrictedRoot a α) (restrictedRoot a (scaledRoot B α)) :=
  ⟨(B α)⁻¹, inv_pos.2 (hB.1 α hα).1, by rw [scaledRoot, restrict_smul, Rat.cast_inv]⟩

/-- `RootIntervals` for the scaled roots: the indivisible system and the integrality of the
members of `restrictedB R B a` on the positive rational ray of an indivisible one. -/
theorem scaled_intervals (hI : RootIntervals.{u}) (hS : RootScalingLaws.{u})
    (hR : IsRootSet R) (hB : AdmissibleB R B) (ha : IsLeviSpace R a) :
    IndivisibleSystem (restrictedB R B a) (indivisibleRoots (restrictedB R B a)) ∧
      ∀ β ∈ indivisibleRoots (restrictedB R B a), ∀ γ ∈ restrictedB R B a,
        OnRay β γ → ∃ n : ℕ, 0 < n ∧ γ = n • β := by
  obtain ⟨-, hR', -, -, hlevi, -, -⟩ := hS R B hR hB
  have ha' : IsLeviSpace (scaledRoots R B) a := by
    obtain ⟨h₀, rfl⟩ := ha
    exact ⟨h₀, ((hlevi h₀).1).symm⟩
  obtain ⟨-, hsys, hint, -⟩ := hI (scaledRoots R B) a hR' ha'
  refine ⟨hsys, fun β hβ γ hγ hr => ?_⟩
  obtain ⟨N, ⟨-, hN⟩, -⟩ := hint β hβ
  obtain ⟨t, ht, he⟩ := hr
  obtain ⟨n, hn, -, hγn⟩ := (hN γ).1 ⟨hγ, t, by exact_mod_cast ht, he⟩
  exact ⟨n, hn, hγn⟩

end Scaled

end ScaledRhoProof

open ScaledRhoProof

/-- `ScaledRhoLaws` from `RootIntervals`, `RootScalingLaws` and `SplitRhoLaws`. -/
theorem scaledRhoLaws_of_laws (hI : RootIntervals.{u}) (hS : RootScalingLaws.{u})
    (hRho : SplitRhoLaws.{u}) : ScaledRhoLaws.{u, v, w, x, y} := by
  intro E _ _ _ R B a b hR hB ha
  dsimp only
  obtain ⟨hsys, hint⟩ := scaled_intervals hI hS hR hB ha
  have h0T : (0 : a) ∉ restrictedB R B a := notMem_erase 0 _
  -- Clause (2): rays of indivisible scaled roots.
  have hray : ∀ β ∈ indivisibleRoots (restrictedB R B a),
      rationalRay (restrictedB R B a) β = positiveMultiples (restrictedB R B a) β := by
    intro β hβ
    ext γ
    simp only [mem_rationalRay, positiveMultiples, mem_filter]
    refine and_congr_right fun hγ => ⟨fun hr => hint β hβ γ hγ hr, ?_⟩
    rintro ⟨n, hn, rfl⟩
    exact onRay_nsmul β hn
  have hord : ∀ β ∈ indivisibleRoots (restrictedB R B a),
      rationalRay (ordinaryRootsAt R B a β) β =
        rationalRay ((restrictedRoots a R).erase 0) β := by
    intro β hβ
    have hβ0 : β ≠ 0 := (mem_erase.1 (hsys.2.1 hβ)).1
    ext γ
    simp only [mem_rationalRay]
    refine and_congr_left fun hr => ?_
    rw [ordinaryRootsAt, mem_restrictedRoots_erase, mem_restrictedRoots_erase]
    refine and_congr_right fun hγ0 => ⟨fun ⟨α, hα, he⟩ => ⟨α, (mem_filter.1 hα).1, he⟩,
      fun ⟨α, hα, he⟩ => ⟨α, mem_filter.2 ⟨hα, ?_⟩, he⟩⟩
    have hon : OnRay β (restrictedRoot a (scaledRoot B α)) := by
      refine hr.trans ?_
      rw [← he]
      exact onRay_restrict_scaledRoot hB hα
    have hmem : restrictedRoot a (scaledRoot B α) ∈ restrictedB R B a :=
      mem_restrictedB.2 ⟨hon.ne_zero hβ0, α, hα, rfl⟩
    obtain ⟨n, -, hn⟩ := hint β hβ _ hmem hon
    exact ⟨n, by rw [hn, natCast_zsmul]⟩
  refine ⟨fun α => ?_, fun β hβ => ⟨hray β hβ, hord β hβ⟩, ?_⟩
  · -- Clause (1): integral selection.
    have hsel : restrictedB (R.filter fun δ => ∃ n : ℤ,
          restrictedRoot b (restrictedRoot a (scaledRoot B δ)) = n • α) B a =
        (restrictedB R B a).filter (fun β => ∃ n : ℤ, restrictedRoot b β = n • α) := by
      ext β
      rw [mem_restrictedB, mem_filter, mem_restrictedB]
      constructor
      · rintro ⟨h0, δ, hδ, rfl⟩
        obtain ⟨hδR, n, hn⟩ := mem_filter.1 hδ
        exact ⟨⟨h0, δ, hδR, rfl⟩, n, hn⟩
      · rintro ⟨⟨h0, δ, hδR, rfl⟩, n, hn⟩
        exact ⟨h0, δ, mem_filter.2 ⟨hδR, n, hn⟩, rfl⟩
    refine ⟨hsel, ?_, ?_⟩
    · intro β hβ
      rw [hsel] at hβ
      obtain ⟨k, hk⟩ := (mem_filter.1 hβ).2
      ext δ
      simp only [multipleRootsB, mem_filter]
      constructor
      · rintro ⟨⟨hδ, -⟩, h⟩
        exact ⟨hδ, h⟩
      · rintro ⟨hδ, n, hn⟩
        exact ⟨⟨hδ, n * k, by rw [hn, restrict_zsmul, hk, smul_smul]⟩, n, hn⟩
    · intro c c' hcc'
      set T' := restrictedB (R.filter fun δ => ∃ n : ℤ,
          restrictedRoot b (restrictedRoot a (scaledRoot B δ)) = n • α) B a with hT'
      have hsub : T' ⊆ restrictedB R B a := by
        rw [hsel]
        exact filter_subset _ _
      have h0T' : (0 : a) ∉ T' := fun h => h0T (hsub h)
      have hpm : ∀ β ∈ T', positiveMultiples (restrictedB R B a) β = positiveMultiples T' β := by
        intro β hβ
        have hβ' := hβ
        rw [hsel] at hβ'
        obtain ⟨k, hk⟩ := (mem_filter.1 hβ').2
        ext γ
        simp only [positiveMultiples, mem_filter]
        constructor
        · rintro ⟨hγ, n, hn, rfl⟩
          refine ⟨?_, n, hn, rfl⟩
          rw [hsel, mem_filter]
          exact ⟨hγ, n * k, by rw [restrict_nsmul, hk, ← natCast_zsmul, smul_smul]⟩
        · rintro ⟨hγ, h⟩
          exact ⟨hsub hγ, h⟩
      obtain ⟨-, -, -, -, -, -, hloc⟩ := hRho (restrictedB R B a) c h0T
      have hval : ∀ β ∈ T', splitRho (restrictedB R B a) c β = splitRho T' c' β := by
        intro β hβ
        refine hloc T' c' h0T' β (hsub hβ) (hpm β hβ) fun γ hγ => hcc' γ ?_
        rw [hpm β hβ] at hγ
        exact (mem_filter.1 hγ).1
      refine ⟨hval, ?_⟩
      unfold projectedRho
      refine sum_congr ?_ fun β hβ => ?_
      ext β
      simp only [mem_filter]
      constructor
      · rintro ⟨hβ, he⟩
        refine ⟨?_, he⟩
        rw [hsel, mem_filter]
        exact ⟨hβ, 1, by rw [he, one_smul]⟩
      · rintro ⟨hβ, he⟩
        exact ⟨hsub hβ, he⟩
      · simp only [mem_filter] at hβ
        rw [hval β hβ.1]
  · -- Clause (3): ray sums.
    intro K _ M _ H _ V _ _ D u τ hτ
    have h3a : ∀ β ∈ restrictedB R B a ∪ (restrictedRoots a R).erase 0,
        ∑ γ ∈ rationalRay (restrictedB R B a) β, scaledRhoSplit R B a D u γ =
          ∑ γ ∈ rationalRay ((restrictedRoots a R).erase 0) β, τ γ := by
      intro β hβ
      obtain ⟨β₀, hβ₀I, hon⟩ : ∃ β₀ ∈ indivisibleRoots (restrictedB R B a), OnRay β₀ β := by
        obtain ⟨β', hβ'T, hββ'⟩ : ∃ β' ∈ restrictedB R B a, OnRay β β' := by
          rcases mem_union.1 hβ with h | h
          · exact ⟨β, h, onRay_refl β⟩
          · obtain ⟨h0, α₀, hα₀, rfl⟩ := mem_restrictedRoots_erase.1 h
            have hon := onRay_restrict_scaledRoot (a := a) hB hα₀
            exact ⟨_, mem_restrictedB.2 ⟨hon.ne_zero h0, α₀, hα₀, rfl⟩, hon⟩
        obtain ⟨β₀, ⟨hβ₀I, hmul⟩, -⟩ := hsys.2.2 β' hβ'T
        obtain ⟨n, hn, he⟩ := (mem_filter.1 hmul).2
        have h₀ : OnRay β₀ β' := by
          rw [he]
          exact onRay_nsmul β₀ hn
        exact ⟨β₀, hβ₀I, h₀.trans hββ'.symm⟩
      have hβ₀T : β₀ ∈ restrictedB R B a := hsys.2.1 hβ₀I
      rw [← rationalRay_congr (restrictedB R B a) hon,
        ← rationalRay_congr ((restrictedRoots a R).erase 0) hon, hray β₀ hβ₀I]
      obtain ⟨-, -, -, hsum, -, -, -⟩ := hRho (restrictedB R B a) (scaledLeading R B a D u) h0T
      rw [show scaledRhoSplit R B a D u =
          splitRho (restrictedB R B a) (scaledLeading R B a D u) from rfl, hsum β₀ hβ₀T,
        scaledLeading, dite_eq_left hβ₀T, hord β₀ hβ₀I]
      exact sum_congr rfl fun γ hγ => hτ ⟨β₀, hβ₀T⟩ hβ₀I γ hγ
    refine ⟨h3a, fun α hα => ?_⟩
    have hα0 : α ≠ 0 := by
      rcases mem_union.1 hα with h | h <;> exact (mem_erase.1 h).1
    unfold scaledRho
    rw [sum_rationalRay_projectedRho b _ _ hα0, sum_rationalRay_projectedRho b _ _ hα0]
    congr 1
    exact sum_filter_eq_of_raySums h3a _ fun p q hpq hp => hp.trans (hpq.restrict b)

/-- MW II.1.8(7)–(8): locality of the scaled coefficients under integral selection and
equality of the scaled and ordinary sums along positive rational rays. -/
theorem scaledRhoLaws : ScaledRhoLaws.{u, v, w, x, y} :=
  scaledRhoLaws_of_laws rootIntervals.{u} rootScalingLaws.{u} splitRhoLaws.{u}

end Langlands.Stabilization.Local.Weighted
