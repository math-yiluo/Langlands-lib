import Langlands.Endoscopy.Weighted.PairedToralLabelProof
import Langlands.Endoscopy.Weighted.ToralCentralizers
import Langlands.Ngo.ToralOrbitSum

/-! # Galois compatibility by uniqueness of the Levi Weyl twist -/

noncomputable section
open scoped TensorProduct
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard Submodule

namespace Langlands.Endoscopy.Weighted

variable {A B D : BasedDatum} {ψ : Isogeny A B} {Γ : Type*} [Group Γ] [Finite Γ]
  {ρ : CommonAction ψ Γ} {K k : Type*} [Field K] [Field k]

private theorem partner_closure {G H : Type*} [Group G] [Group H]
    (S : Set G) (T : Set H) (R : G → H → Prop)
    (hone : R 1 1)
    (hmul : ∀ {a b c d}, R a b → R c d → R (a * c) (b * d))
    (hinv : ∀ {a b}, R a b → R a⁻¹ b⁻¹)
    (hgen : ∀ a ∈ S, ∃ b ∈ T, R a b)
    (a : G) (ha : a ∈ Subgroup.closure S) : ∃ b ∈ Subgroup.closure T, R a b := by
  induction ha using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨b, hb, h⟩ := hgen a ha
    exact ⟨b, Subgroup.subset_closure hb, h⟩
  | one => exact ⟨1, one_mem _, hone⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨b, hb, hr⟩ := hx
    obtain ⟨d, hd, hs⟩ := hy
    exact ⟨b * d, mul_mem hb hd, hmul hr hs⟩
  | inv _ _ hx =>
    obtain ⟨b, hb, hr⟩ := hx
    exact ⟨b⁻¹, inv_mem hb, hinv hr⟩

private theorem compatible_one (ψ : Isogeny A B) (x : B.XQ) :
    (1 : A.X ≃ₗ[ℤ] A.X).baseChange ℤ ℚ _ _ (ψ.pull x) =
      ψ.pull ((1 : B.X ≃ₗ[ℤ] B.X).baseChange ℤ ℚ _ _ x) := by
  rw [LinearEquiv.baseChange_one, LinearEquiv.baseChange_one]
  rfl

private theorem compatible_mul {a c : A.X ≃ₗ[ℤ] A.X} {b d : B.X ≃ₗ[ℤ] B.X}
    (h : ∀ x, a.baseChange ℤ ℚ _ _ (ψ.pull x) = ψ.pull (b.baseChange ℤ ℚ _ _ x))
    (k : ∀ x, c.baseChange ℤ ℚ _ _ (ψ.pull x) = ψ.pull (d.baseChange ℤ ℚ _ _ x))
    (x : B.XQ) :
    (a * c).baseChange ℤ ℚ _ _ (ψ.pull x) = ψ.pull ((b * d).baseChange ℤ ℚ _ _ x) := by
  rw [LinearEquiv.baseChange_mul, LinearEquiv.baseChange_mul,
    LinearEquiv.mul_apply, LinearEquiv.mul_apply, k, h]

/-- If the rational pullback intertwines two automorphisms, it intertwines their inverses. -/
theorem compatible_inv {a : A.X ≃ₗ[ℤ] A.X} {b : B.X ≃ₗ[ℤ] B.X}
    (h : ∀ x, a.baseChange ℤ ℚ _ _ (ψ.pull x) = ψ.pull (b.baseChange ℤ ℚ _ _ x))
    (x : B.XQ) :
    (a⁻¹).baseChange ℤ ℚ _ _ (ψ.pull x) = ψ.pull ((b⁻¹).baseChange ℤ ℚ _ _ x) := by
  rw [LinearEquiv.baseChange_inv, LinearEquiv.baseChange_inv]
  apply (a.baseChange ℤ ℚ _ _).injective
  rw [h, ← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, mul_inv_cancel, mul_inv_cancel]
  rfl

/-- Every Weyl action on the first Levi's characters has a partner on the second side. -/
theorem leviPartnerRight (M : LeviPair ρ) (a : A.X ≃ₗ[ℤ] A.X)
    (ha : a ∈ Subgroup.closure (A.datum.reflection '' M.first)) :
    ∃ b ∈ Subgroup.closure (B.datum.reflection '' M.second),
      ∀ x, a.baseChange ℤ ℚ _ _ (ψ.pull x) = ψ.pull (b.baseChange ℤ ℚ _ _ x) := by
  refine partner_closure _ _ (fun (a : A.X ≃ₗ[ℤ] A.X) (b : B.X ≃ₗ[ℤ] B.X) =>
    ∀ x, a.baseChange ℤ ℚ _ _ (ψ.pull x) =
    ψ.pull (b.baseChange ℤ ℚ _ _ x)) (compatible_one ψ) compatible_mul compatible_inv ?_ a ha
  rintro _ ⟨i, hi, rfl⟩
  have h : ℚ ∙ ratMap A.X (A.datum.root i) ∈ (fun x => ℚ ∙ ψ.pull x) '' B.roots M.second := by
    rw [M.roots]
    exact ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  obtain ⟨_, ⟨j, hj, rfl⟩, hij⟩ := h
  exact ⟨_, ⟨j, hj, rfl⟩, reflectionComparison ψ i j hij⟩

/-- Every Weyl action on the second Levi's characters has a partner on the first side. -/
theorem leviPartnerLeft (M : LeviPair ρ) (b : B.X ≃ₗ[ℤ] B.X)
    (hb : b ∈ Subgroup.closure (B.datum.reflection '' M.second)) :
    ∃ a ∈ Subgroup.closure (A.datum.reflection '' M.first),
      ∀ x, a.baseChange ℤ ℚ _ _ (ψ.pull x) = ψ.pull (b.baseChange ℤ ℚ _ _ x) := by
  refine partner_closure _ _ (fun (b : B.X ≃ₗ[ℤ] B.X) (a : A.X ≃ₗ[ℤ] A.X) =>
    ∀ x, a.baseChange ℤ ℚ _ _ (ψ.pull x) =
    ψ.pull (b.baseChange ℤ ℚ _ _ x)) (compatible_one ψ)
    (fun h k => compatible_mul h k) (fun h => compatible_inv h) ?_ b hb
  rintro _ ⟨j, hj, rfl⟩
  have h : ℚ ∙ ψ.pull (ratMap B.X (B.datum.root j)) ∈ (fun x => ℚ ∙ x) '' A.roots M.first := by
    rw [← M.roots]
    exact ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  obtain ⟨_, ⟨i, hi, rfl⟩, hji⟩ := h
  exact ⟨_, ⟨i, hi, rfl⟩, reflectionComparison ψ i j hji.symm⟩

/-- Additive changes of values, in particular field automorphisms, commute with transport. -/
theorem toralTransport_postcomp (hK : ToralUnits ψ K) (hk : ToralUnits ψ k)
    (s : K →ₗ[ℤ] k) (X : ToralPoint A K) :
    toralTransport ψ k hk (s.comp X) = s.comp (toralTransport ψ K hK X) := by
  obtain ⟨f, _, hf, _⟩ := clearedCharacterMaps ψ
  ext x
  let n := firstIndex ψ * secondIndex ψ
  have hn : IsUnit (n : k) := by
    unfold n
    rw [Nat.cast_mul]
    exact hk.1.mul hk.2.1
  have he (Y : ToralPoint A K) : n • toralTransport ψ K hK Y x = Y (f x) := by
    rw [← map_nsmul]
    exact toralTransport_eval hK Y (by rw [map_nsmul, map_nsmul, hf])
  apply mul_left_cancel₀ hn.ne_zero
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, LinearMap.comp_apply, ← map_nsmul s, he,
    ← map_nsmul]
  exact toralTransport_eval hk (s.comp X) (by rw [map_nsmul, map_nsmul, hf])

/-- A regular point has trivial stabilizer even for the subgroup generated
by the reflections in an arbitrary subset of ambient roots. -/
theorem toralRegular_free (X : ToralPoint D K) (hX : ToralRegular X)
    (hW : IsUnit (Nat.card D.datum.weylGroup : K))
    {S : Set D.I} (w : D.X ≃ₗ[ℤ] D.X)
    (hw : w ∈ Subgroup.closure (D.datum.reflection '' S))
    (hfix : ∀ x, X (w x) = X x) : w = 1 := by
  have hmem : w ∈ ((RootPairing.Equiv.weightHom D.datum).domRestrict D.datum.weylGroup).range := by
    rw [RootPairing.range_weylGroup_weightHom]
    exact Subgroup.closure_mono (Set.image_subset_range _ _) hw
  obtain ⟨g, rfl⟩ := hmem
  by_cases hg : g = 1
  · rw [hg, map_one]
  obtain ⟨i, hi⟩ := Langlands.Ngo.exists_root_sum_pow_smul_eq_zero D.datum g hg
  have hinv (n : ℕ) (x : D.X) : X (g ^ n • x) = X x := by
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih =>
      rw [pow_succ', mul_smul]
      exact (hfix _).trans ih
  have he := congrArg X hi
  simp only [map_sum, hinv, Finset.sum_const, Finset.card_range, map_zero, nsmul_eq_mul] at he
  have hu : IsUnit (orderOf g : K) :=
    isUnit_of_dvd_unit (map_dvd (Nat.castRingHom K) (orderOf_dvd_natCard g)) hW
  exact (hX i ((mul_eq_zero.mp he).resolve_left hu.ne_zero)).elim

private theorem unique_twist (X : ToralPoint D K) (hX : ToralRegular X)
    (hW : IsUnit (Nat.card D.datum.weylGroup : K))
    {S : Set D.I} {a b : D.X ≃ₗ[ℤ] D.X}
    (ha : a ∈ Subgroup.closure (D.datum.reflection '' S))
    (hb : b ∈ Subgroup.closure (D.datum.reflection '' S))
    (r : D.X ≃ₗ[ℤ] D.X) (he : ∀ x, X ((a * r) x) = X ((b * r) x)) : a = b := by
  apply mul_inv_eq_one.mp
  apply toralRegular_free X hX hW _ (mul_mem ha (inv_mem hb))
  intro x
  obtain ⟨y, rfl⟩ := (b * r).surjective x
  rw [← LinearEquiv.mul_apply, ← mul_assoc, mul_assoc a b⁻¹ b, inv_mul_cancel, mul_one]
  exact he y

/-- Corresponding integral character automorphisms give equivalent rationality tests. -/
theorem toralTransport_twist_iff (h : ToralUnits ψ K) (X : ToralPoint A K)
    (a : A.X ≃ₗ[ℤ] A.X) (b : B.X ≃ₗ[ℤ] B.X)
    (hab : ∀ x, a.baseChange ℤ ℚ _ _ (ψ.pull x) = ψ.pull (b.baseChange ℤ ℚ _ _ x))
    (s : K →ₗ[ℤ] K) :
    (∀ x, X (a x) = s (X x)) ↔
      ∀ x, toralTransport ψ K h X (b x) = s (toralTransport ψ K h X x) := by
  change (∀ x, (X.comp a.toLinearMap) x = (s.comp X) x) ↔
    ∀ x, ((toralTransport ψ K h X).comp b.toLinearMap) x =
      (s.comp (toralTransport ψ K h X)) x
  rw [← LinearMap.ext_iff, ← LinearMap.ext_iff, ← toralTransport_comp h X a b hab,
    ← toralTransport_postcomp h h s X, (toralTransport ψ K h).injective.eq_iff]

/-- The two independent character charts satisfy the rational Galois comparison. -/
theorem toralCentralizers {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] (ρ : CommonAction ψ Γ) (M : LeviPair ρ)
    {F : Type*} [Field F] (π : (SeparableClosure F ≃ₐ[F] SeparableClosure F) →* Γ)
    (h : ToralUnits ψ (SeparableClosure F))
    (X : ToralPoint A (SeparableClosure F))
    {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (e : A.X ≃ₗ[ℤ] geometricCharacters T) (d : B.X ≃ₗ[ℤ] geometricCharacters U) :
    ToralCentralizersStatement ρ M π h X e d := by
  intro hW hX he hd σ
  obtain ⟨⟨a, ha, ea⟩, hx⟩ := he σ
  obtain ⟨⟨b, hb, eb⟩, hy⟩ := hd σ
  obtain ⟨c, hc, hcb⟩ := leviPartnerLeft M b hb
  have hr := compatible_mul hcb (ρ.compat (π σ)).2.2.1
  rw [ea] at hx
  rw [eb] at hy
  let s := σ.toAddEquiv.toAddMonoidHom.toIntLinearMap
  have hz := (toralTransport_twist_iff h X _ _ hr s).mpr hy
  have hac : a = c := unique_twist X hX hW ha hc (ρ.first (π σ)).weightEquiv
    (fun x => (hx x).trans (hz x).symm)
  rw [ea, eb, hac]
  exact hr

end Langlands.Endoscopy.Weighted
