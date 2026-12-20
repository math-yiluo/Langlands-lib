import Langlands.Endoscopy.Weighted.StandardLocal

/-! # Integral models for rational Levis and induced families -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.AlgebraicGeometry GroupScheme Nonstandard

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

/-- Two invariant cocharacters, written as integral functionals on characters.
The first cuts out the Levi and the second gives a chamber inside it. -/
def LeviDirections {Γ : Type*} [Group Γ] {D : BasedDatum} (σ : Γ →* D.datum.Aut)
    (M : Set D.I) : Prop :=
  (∃ z : D.X →ₗ[ℤ] ℤ, (∀ g x, z ((σ g).weightEquiv x) = z x) ∧
    ∀ i, i ∈ M ↔ z (D.datum.root i) = 0) ∧
  ∃ y : D.X →ₗ[ℤ] ℤ, (∀ g x, y ((σ g).weightEquiv x) = y x) ∧
    ∀ i ∈ M, y (D.datum.root i) ≠ 0

/-- Realization of the unramified root data with an integral pinning and all
rational parabolics of this Levi, in equal characteristic. -/
def LocalModelStatement {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
    (π : UnramifiedQuotient F Γ) (σ : Γ →* D.datum.Aut) (M : Set D.I)
    (p : ℕ) [Fact p.Prime] [CharP F p] : Prop :=
  (¬ p ∣ Nat.card D.datum.weylGroup) → (¬ p ∣ Nat.card Γ) →
    IsLevi D σ M → LeviDirections σ M →
    ∃ C : LocalLevi π σ M, IsQuasiSplit C.G ∧ IsQuasiSplit C.M ∧ C.Integral

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {p : ℕ} [Fact p.Prime] [CharP F p]

namespace RootInduction

omit [Finite Γ]
variable (E : RootInduction ρ σ S M) (A : InducedDiagram E)

include E in
/-- An ordinary Levi cut is fixed also by the twisted action. -/
theorem fixed_cut (z : D.X →ₗ[ℤ] ℤ) (hz : ∀ g x, z ((σ g).weightEquiv x) = z x)
    (hm : ∀ i, i ∈ M ↔ z (D.datum.root i) = 0) (g : Γ) (x : D.X) :
    z ((ρ g).weightEquiv x) = z x := by
  have hf (w : D.X ≃ₗ[ℤ] D.X) (hw : w ∈ leviWeyl D M) : ∀ v, z (w v) = z v := by
    induction hw using Subgroup.closure_induction with
    | mem w hw =>
      obtain ⟨i, hi, rfl⟩ := hw
      intro v
      rw [RootPairing.reflection_apply, map_sub, map_smul, (hm i).mp hi, smul_zero, sub_zero]
    | one => exact fun _ => rfl
    | mul a b _ _ ha hb => exact fun v => (ha (b v)).trans (hb v)
    | inv a _ ha =>
      intro v
      simpa using (ha (a.symm v)).symm
  have h := hf _ (E.weight_twist g) ((σ g).weightEquiv x)
  change z ((ρ g).weightEquiv ((σ g).weightEquiv.symm ((σ g).weightEquiv x))) =
    z ((σ g).weightEquiv x) at h
  rwa [LinearEquiv.symm_apply_apply, hz] at h

/-- The same cut and the chamber of the endoscopic Levi work in every
reachable induced root system. -/
theorem directions (h : LeviDirections σ M) (hch : E.HasChamber) (i : E.Row) :
    LeviDirections (A i).η (A i).T := by
  obtain ⟨⟨z, hz, hm⟩, _⟩ := h
  obtain ⟨y, hy, hs⟩ := hch
  let B := A i
  refine ⟨⟨z.comp B.restrict.e.toLinearMap, ?_, ?_⟩,
    ⟨(D.datum.flip.toLinearMap y).comp B.restrict.e.toLinearMap, ?_, ?_⟩⟩
  · intro g x
    change z (B.restrict.e ((B.η g).weightEquiv x)) = z (B.restrict.e x)
    rw [B.action, E.fixed_cut z hz hm]
  · intro j
    change j ∈ B.T ↔ z (B.restrict.e (B.H.datum.root j)) = 0
    rw [B.roots, B.root, ← hm]
    refine ⟨fun h => E.subset h, fun h => ?_⟩
    have ht : (B.index j).val ∈ i.val.val ∩ M := ⟨(B.index j).property, h⟩
    rwa [E.row_inter i] at ht
  · intro g x
    change D.datum.toLinearMap (B.restrict.e ((B.η g).weightEquiv x)) y =
      D.datum.toLinearMap (B.restrict.e x) y
    rw [B.action, RootPairing.Equiv.toLinearMap_weightEquiv, hy]
  · intro j hj
    change D.datum.toLinearMap (B.restrict.e (B.H.datum.root j)) y ≠ 0
    rw [B.root]
    exact hs _ ((B.roots j).mp hj)

/-- The Weyl order at an induced node divides the original Weyl order. -/
theorem weyl_dvd (i : E.Row) : Nat.card (A i).H.datum.weylGroup ∣ Nat.card D.datum.weylGroup := by
  let B := A i
  let e := B.restrict.e
  let f : (B.H.X ≃ₗ[ℤ] B.H.X) →* (D.X ≃ₗ[ℤ] D.X) :=
    { toFun := fun w => (e.symm.trans w).trans e
      map_one' := by ext x; exact e.apply_symm_apply x
      map_mul' := by
        intro w v
        ext x
        change e (w (v (e.symm x))) = e (w (e.symm (e (v (e.symm x)))))
        rw [LinearEquiv.symm_apply_apply] }
  have hf (w : B.H.X ≃ₗ[ℤ] B.H.X) (x : B.H.X) : f w (e x) = e (w x) := by
    change e (w (e.symm (e x))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hl : leviWeyl B.H Set.univ ≤ (leviWeyl D Set.univ).comap f := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨j, _, rfl⟩
    refine Subgroup.subset_closure ⟨(B.index j).val, Set.mem_univ _, ?_⟩
    ext x
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [hf, RootPairing.reflection_apply, RootPairing.reflection_apply, map_sub, map_smul]
    change _ = e x - B.H.datum.toLinearMap x (B.H.datum.coroot j) • B.restrict.e (B.H.datum.root j)
    rw [B.root, B.pairing]
    rfl
  let W := (RootPairing.Equiv.weightHom B.H.datum).domRestrict B.H.datum.weylGroup
  let φ := (f.comp W).codRestrict (leviWeyl D Set.univ) (fun w =>
    hl (by rw [leviWeyl_univ]; exact ⟨w, rfl⟩ : W w ∈ leviWeyl B.H Set.univ))
  have hi : Function.Injective φ := by
    intro w v hw
    have h : f (W w) = f (W v) := congrArg Subtype.val hw
    refine Subtype.ext (RootPairing.Equiv.weightHom_injective B.H.datum ?_)
    change W w = W v
    ext x
    exact e.injective (by rw [← hf, ← hf, h])
  refine dvd_trans (Subgroup.card_dvd_of_injective φ hi) ?_
  rw [leviWeyl_univ]
  exact Subgroup.card_range_dvd _

end RootInduction

/-- The geometric realization, rational pinned representatives, height
coordinates and normalized orbit measures needed at one node. -/
def LocalModelInputs (π : UnramifiedQuotient F Γ) (σ : Γ →* D.datum.Aut) (M : Set D.I)
    (e : V ≃ₗ[ℝ] RealCocharacters D) (p : ℕ) [Fact p.Prime] [CharP F p] : Prop :=
  LocalModelStatement π σ M p ∧
  ∀ C : LocalLevi π σ M, RationalPinnedStatement π σ M C.M C.P C.L ∧
    LeviHeightStatement π σ M C.M C.P C.L e ∧ LocalLieFamilyStatement C e

theorem LocalModelInputs.family (h : LocalModelInputs π σ M e p)
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ)
    (hm : IsLevi D σ M) (hd : LeviDirections σ M) :
    ∃ C : LocalLevi π σ M, ∃ U : LocalLieFamily C e, U.Normalized := by
  obtain ⟨C, hG, hM, hi⟩ := h.1 hw hg hm hd
  obtain ⟨hp, he, hf⟩ := h.2 C
  obtain ⟨U, hu, hs⟩ := hf.unit C e hp he hi
  exact ⟨C, U, hG, hM, hu, hs⟩

/-- Assemble all the local models for a prescribed diagram and Euclidean frame. -/
theorem RootInduction.normalized_data (E : RootInduction ρ σ S M) (A : InducedDiagram E)
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ)
    (hd : LeviDirections σ M) (hch : E.HasChamber)
    (h : LocalModelInputs π σ M e p)
    (hi : ∀ i, LocalModelInputs π (A i).η (A i).T ((A i).frame e) p)
    (hc : ∀ (C : LocalLevi π σ M) (U : LocalLieFamily C e), InducedCharacterStatement E U) :
    ∃ L : E.LocalData A π e, L.U.Normalized ∧ ∀ i, (L.Ui i).Normalized := by
  obtain ⟨C, U, hU⟩ := h.family hw hg E.levi hd
  choose Ci Ui hUi using fun i => (hi i).family
    (fun hdvd => hw (dvd_trans hdvd (E.weyl_dvd A i))) hg (A i).levi (E.directions A hd hch i)
  exact ⟨RootInduction.LocalData.ofFamilies U hU.levi (hc C U) Ui, hU, hUi⟩

end Langlands.Endoscopy.Weighted
