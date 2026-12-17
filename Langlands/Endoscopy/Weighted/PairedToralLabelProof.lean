import Langlands.Endoscopy.Weighted.ToralLabel
import Langlands.Ngo.Nonstandard.ReflectionComparisonProof
import Langlands.Ngo.Nonstandard.RootScalingProof

/-! # Transport of the graph of successive graded toral labels -/

noncomputable section
open scoped TensorProduct
open Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

variable {A B D : BasedDatum} {ψ : Isogeny A B} {K k : Type*} [Field K] [Field k]

/-- Evaluation on any integral pair lying on the graph of the rational pullback. -/
theorem toralTransport_eval (h : ToralUnits ψ K) (X : ToralPoint A K)
    {x : B.X} {y : A.X} (hx : ψ.pull (ratMap B.X x) = ratMap A.X y) :
    toralTransport ψ K h X x = X y := by
  let e := (characterComparison ψ K h.1 h.2.1).exists.choose
  have he : IdentifiesCharacters ψ e := (characterComparison ψ K h.1 h.2.1).exists.choose_spec
  change X.liftBaseChange K (e (1 ⊗ₜ[ℤ] x)) = _
  rw [he _ _ hx, LinearMap.liftBaseChange_one_tmul]

private theorem cancel_nat {n : ℕ} (h : IsUnit (n : K)) {x y : K}
    (he : n • x = n • y) : x = y := by
  rw [nsmul_eq_mul, nsmul_eq_mul] at he
  exact mul_left_cancel₀ h.ne_zero he

private theorem units_product (h : ToralUnits ψ K) :
    IsUnit ((↑(firstIndex ψ * secondIndex ψ) : K)) := by
  rw [Nat.cast_mul]
  exact h.1.mul h.2.1

private theorem clear_forward (h : ToralUnits ψ K) (X : ToralPoint A K)
    {x : B.X} {y : A.X} {n : ℕ} (hx : ratMap A.X y = n • ψ.pull (ratMap B.X x)) :
    n • toralTransport ψ K h X x = X y := by
  rw [← map_nsmul]
  exact toralTransport_eval h X (by rw [map_nsmul, map_nsmul, hx])

private theorem clear_backward (h : ToralUnits ψ K) (X : ToralPoint A K)
    {y : A.X} {x : B.X} {n : ℕ} (hx : ratMap B.X x = n • ψ.pull.symm (ratMap A.X y)) :
    n • X y = toralTransport ψ K h X x := by
  rw [← map_nsmul]
  exact (toralTransport_eval h X (by rw [hx, map_nsmul, LinearEquiv.apply_symm_apply,
    map_nsmul])).symm

private theorem piece_cancel (P : GradedField K k) (r : ℚ) {n : ℕ}
    (hn : IsUnit (n : k)) (x : K) (hx : n • x ∈ P.piece r) : x ∈ P.piece r := by
  rw [P.mem_piece]
  by_contra! hlt
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  rw [← hs] at hlt
  have hxs : x ∈ P.piece s := (P.mem_piece s x).mpr hs.le
  let u : P.piece s := ⟨x, hxs⟩
  have he : P.reduce s (n • u) = 0 := (P.ker_reduce s _).mpr
    (hlt.trans_le ((P.mem_piece r _).mp hx))
  rw [map_nsmul] at he
  have hu : P.reduce s u = 0 := cancel_nat hn (by rw [smul_zero, he])
  exact (lt_irrefl _ ((P.ker_reduce s u).mp hu |>.trans_eq hs.symm))

/-- All character coordinates satisfy the same depth bounds on the two sides. -/
theorem toralTransport_piece_iff (P : GradedField K k) (hK : ToralUnits ψ K)
    (hk : ToralUnits ψ k) (X : ToralPoint A K) (r : ℚ) :
    (∀ y, X y ∈ P.piece r) ↔ ∀ x, toralTransport ψ K hK X x ∈ P.piece r := by
  obtain ⟨f, g, hf, hg⟩ := clearedCharacterMaps ψ
  constructor
  · intro h x
    apply piece_cancel P r (units_product hk)
    rw [clear_forward hK X (hf x)]
    exact h _
  · intro h y
    apply piece_cancel P r (units_product hk)
    rw [clear_backward hK X (hg y)]
    exact h _

private theorem graded_cancel (P : GradedField K k) (r : ℚ) {n : ℕ}
    (hn : IsUnit (n : k)) (x : K) (z : k) (hx : n • x ∈ P.piece r)
    (hz : P.reduce r ⟨n • x, hx⟩ = n • z) :
    ∃ h : x ∈ P.piece r, P.reduce r ⟨x, h⟩ = z := by
  have h := piece_cancel P r hn x hx
  refine ⟨h, cancel_nat hn ?_⟩
  rw [← map_nsmul]
  exact hz

private theorem leading_iff (P : GradedField K k) (hK : ToralUnits ψ K)
    (hk : ToralUnits ψ k) (X : ToralPoint A K) (r : ℚ) (Z : ToralPoint A k) :
    ToralLeading P X r Z ↔
      ToralLeading P (toralTransport ψ K hK X) r (toralTransport ψ k hk Z) := by
  obtain ⟨f, g, hf, hg⟩ := clearedCharacterMaps ψ
  unfold ToralLeading
  rw [ne_eq, ne_eq, map_eq_zero_iff _ (toralTransport ψ k hk).injective]
  apply and_congr_right
  intro _
  constructor
  · intro h x
    obtain ⟨h₁, h₂⟩ := h (f x)
    apply graded_cancel P r (units_product hk) _ _ (by rw [clear_forward hK X (hf x)]; exact h₁)
    rw [clear_forward hk Z (hf x)]
    simpa only [clear_forward hK X (hf x)] using h₂
  · intro h y
    obtain ⟨h₁, h₂⟩ := h (g y)
    apply graded_cancel P r (units_product hk) _ _ (by rw [clear_backward hK X (hg y)]; exact h₁)
    rw [clear_backward hk Z (hg y)]
    simpa only [clear_backward hK X (hg y)] using h₂

private theorem rat_apply {L : Type*} [AddCommGroup L] (a : L ≃ₗ[ℤ] L) (x : L) :
    ratMap L (a x) = a.baseChange ℤ ℚ _ _ (ratMap L x) := by
  change (1 : ℚ) ⊗ₜ[ℤ] a x = a.baseChange ℤ ℚ _ _ ((1 : ℚ) ⊗ₜ[ℤ] x)
  rw [LinearEquiv.baseChange_tmul]

private theorem commute_forward (a : A.X ≃ₗ[ℤ] A.X) (b : B.X ≃ₗ[ℤ] B.X)
    (hab : ∀ x, a.baseChange ℤ ℚ _ _ (ψ.pull x) = ψ.pull (b.baseChange ℤ ℚ _ _ x))
    {n : ℕ} {f : B.X →ₗ[ℤ] A.X}
    (hf : ∀ x, ratMap A.X (f x) = n • ψ.pull (ratMap B.X x)) (x : B.X) :
    a (f x) = f (b x) := by
  apply characterRatMap_injective A
  rw [rat_apply, hf, hf, map_nsmul, hab, rat_apply]

private theorem commute_backward (a : A.X ≃ₗ[ℤ] A.X) (b : B.X ≃ₗ[ℤ] B.X)
    (hab : ∀ x, a.baseChange ℤ ℚ _ _ (ψ.pull x) = ψ.pull (b.baseChange ℤ ℚ _ _ x))
    {n : ℕ} {g : A.X →ₗ[ℤ] B.X}
    (hg : ∀ y, ratMap B.X (g y) = n • ψ.pull.symm (ratMap A.X y)) (y : A.X) :
    b (g y) = g (a y) := by
  apply characterRatMap_injective B
  apply ψ.pull.injective
  rw [rat_apply, hg, hg, rat_apply, map_nsmul, map_nsmul, map_nsmul,
    ← hab, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Integral automorphisms intertwining the rational pullback act compatibly on points. -/
theorem toralTransport_comp (h : ToralUnits ψ K) (X : ToralPoint A K)
    (a : A.X ≃ₗ[ℤ] A.X) (b : B.X ≃ₗ[ℤ] B.X)
    (hab : ∀ x, a.baseChange ℤ ℚ _ _ (ψ.pull x) = ψ.pull (b.baseChange ℤ ℚ _ _ x)) :
    toralTransport ψ K h (X.comp a.toLinearMap) =
      (toralTransport ψ K h X).comp b.toLinearMap := by
  obtain ⟨f, _, hf, _⟩ := clearedCharacterMaps ψ
  ext x
  apply cancel_nat (units_product h)
  change _ = _ • toralTransport ψ K h X (b x)
  rw [clear_forward h _ (hf x), clear_forward h X (hf (b x))]
  exact congrArg X (commute_forward a b hab hf x)

private theorem zero_root_iff (h : IsUnit (2 : K)) (X : ToralPoint D K) (i : D.I) :
    X (D.datum.root i) = 0 ↔ X.comp (D.datum.reflection i).toLinearMap = X := by
  constructor
  · intro hx
    ext x
    change X (D.datum.reflection i x) = X x
    rw [RootPairing.reflection_apply, map_sub, map_zsmul, hx, smul_zero, sub_zero]
  · intro hx
    have he : X (D.datum.reflection i (D.datum.root i)) = X (D.datum.root i) :=
      DFunLike.congr_fun hx _
    rw [RootPairing.reflection_apply_self, map_neg] at he
    apply mul_left_cancel₀ h.ne_zero
    rw [two_mul, mul_zero]
    exact neg_eq_iff_add_eq_zero.mp he

/-- A root bijection matching lines, without choosing signs in the comparison of reflections. -/
theorem exists_matching_lines (ψ : Isogeny A B) :
    ∃ σ : B.I ≃ A.I, ∀ j, MatchesRootLine ψ (σ j) j := by
  obtain ⟨σ, q, hq⟩ := rootScaling ψ
  refine ⟨σ, fun j => ?_⟩
  unfold MatchesRootLine
  rw [(hq j).1.2, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (hq j).1.1.ne')]

/-- Root hyperplanes correspond in every coefficient field satisfying the unit conditions. -/
theorem toralTransport_zero_iff (h : ToralUnits ψ K) (X : ToralPoint A K)
    {i : A.I} {j : B.I} (hij : MatchesRootLine ψ i j) :
    X (A.datum.root i) = 0 ↔ toralTransport ψ K h X (B.datum.root j) = 0 := by
  rw [zero_root_iff h.2.2, zero_root_iff h.2.2,
    ← toralTransport_comp h X _ _ (reflectionComparison ψ i j hij),
    (toralTransport ψ K h).injective.eq_iff]

variable (σ : B.I ≃ A.I) (hσ : ∀ j, MatchesRootLine ψ (σ j) j)

include hσ in
private theorem projection_iff (h : ToralUnits ψ K) (S : Set A.I) (X Y : ToralPoint A K) :
    ToralProjection S X Y ↔ ToralProjection (σ ⁻¹' S)
      (toralTransport ψ K h X) (toralTransport ψ K h Y) := by
  obtain ⟨f, g, hf, hg⟩ := clearedCharacterMaps ψ
  apply and_congr
  · rw [σ.surjective.forall]
    apply forall_congr'
    intro j
    apply forall_congr'
    intro _
    have he := toralTransport_zero_iff h (X - Y) (hσ j)
    rwa [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, sub_eq_zero, sub_eq_zero] at he
  · constructor
    · intro hy x hx
      apply cancel_nat (units_product h)
      rw [clear_forward h Y (hf x), smul_zero]
      apply hy
      intro i hi
      obtain ⟨j, rfl⟩ := σ.surjective i
      rw [commute_forward _ _ (reflectionComparison ψ _ _ (hσ j)) hf, hx j hi]
    · intro hy y hy'
      apply cancel_nat (units_product h)
      rw [clear_backward h Y (hg y), smul_zero]
      apply hy
      intro j hj
      rw [commute_backward _ _ (reflectionComparison ψ _ _ (hσ j)) hg, hy' (σ j) hj]

include hσ in
private theorem remaining_eq (h : ToralUnits ψ k) (S : Set A.I) (Z : ToralPoint A k) :
    remainingRoots (σ ⁻¹' S) (toralTransport ψ k h Z) = σ ⁻¹' remainingRoots S Z := by
  ext j
  exact and_congr Iff.rfl (toralTransport_zero_iff h Z (hσ j)).symm

include hσ in
private theorem steps_iff (P : GradedField K k) (hK : ToralUnits ψ K)
    (hk : ToralUnits ψ k) (S : Set A.I) (X : ToralPoint A K) (l : ToralLabel A k) :
    ToralSteps P S X l ↔ ToralSteps P (σ ⁻¹' S)
      (toralTransport ψ K hK X) (transportLabel ψ hk l) := by
  induction l generalizing S X with
  | nil =>
    change ToralSteps P S X [] ↔ ToralSteps P (σ ⁻¹' S) _ []
    rw [ToralSteps, ToralSteps, map_eq_zero_iff _ (toralTransport ψ K hK).injective]
    exact and_congr Iff.rfl (σ.surjective.preimage_injective.eq_iff (a := S) (b := ∅)).symm
  | cons p l ih =>
    obtain ⟨r, Z⟩ := p
    change ToralSteps P S X ((r, Z) :: l) ↔ ToralSteps P (σ ⁻¹' S) _
      ((r, toralTransport ψ k hk Z) :: transportLabel ψ hk l)
    rw [ToralSteps, ToralSteps, remaining_eq σ hσ, leading_iff P hK hk]
    apply and_congr_right
    intro _
    rw [(toralTransport ψ K hK).surjective.exists]
    exact exists_congr fun Y => and_congr (projection_iff σ hσ hK _ X Y) (ih _ Y)

-- Follow the universe order of `PairedToralLabelStatement`.
/-- The rational comparison identifies regular points and the full recursive label graph. -/
theorem pairedToralLabel.{u, v, yB, iA, xA, yA, iB, xB}
    {A : BasedDatum.{iA, xA, yA}} {B : BasedDatum.{iB, xB, yB}} (ψ : Isogeny A B)
    {K : Type u} {k : Type v} [Field K] [Field k] (P : GradedField K k)
    (hK : ToralUnits ψ K) (hk : ToralUnits ψ k) :
    PairedToralLabelStatement ψ P hK hk := by
  obtain ⟨σ, hσ⟩ := exists_matching_lines ψ
  intro X
  have hr : ToralRegular X ↔ ToralRegular (toralTransport ψ K hK X) := by
    unfold ToralRegular
    rw [σ.surjective.forall]
    exact forall_congr' fun j => not_congr (toralTransport_zero_iff hK X (hσ j))
  exact ⟨hr, fun l => and_congr hr (steps_iff σ hσ P hK hk Set.univ X l)⟩

end Langlands.Endoscopy.Weighted
