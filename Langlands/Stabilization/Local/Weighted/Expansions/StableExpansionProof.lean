import Langlands.Stabilization.Local.Weighted.Expansions.StableExpansion
import Langlands.Stabilization.Local.Weighted.LeviRegroupingProof
import Langlands.Endoscopy.Weighted.LogGerm.LeviRecursionProof

/-! # The stable expansion from subtraction over endoscopic parameters

Proof of `StableExpansionStatement`, following Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.3.7, pp. 289–292. -/

noncomputable section

open Classical Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Endoscopy.Weighted.LogGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w x y z t a

variable {A B : Tests.{u,v}} {p : Filter A.Index} {s : A.Index → A.Index →₀ ℂ}
  {F : Type y} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {N : ℕ} {I : Type} [Fintype I]
  {W : Type w} [Group W] [TopologicalSpace W]

namespace StableRow

variable (R : StableRow.{u,v,w,x,y,z} p s F N I W) (δ : stableFibre p s)
  (w : Module.Dual ℂ (geometricAt A p ⧸ orbitalAnn p R.r))

private def factor (i : R.U) : ℂ :=
  endoscopicFactor (R.E i).datum.IsElliptic 1 (matrixCenterIndex (R.E i).datum)

private lemma sigma_at (J : Submodule ℤ (I → ℤ)) :
    R.evaluate J w (R.rho J δ) - ∑ i, R.factor i • R.evaluate J w (R.projected i J δ) =
      R.evaluate J w (R.sigma J δ) := by
  let P := contributes R.E R.S' R.n J
  let g := fun i => R.factor i • R.evaluate J w (R.projected i J δ)
  have hz : ∑ i : {i // ¬P i}, g i.val = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [g, projected, show ¬contributes R.E R.S' R.n J i.val from i.property]
  rw [← Fintype.sum_subtype_add_sum_subtype P g, hz, add_zero]
  simp only [rho, sigma, sigmaJ, LinearMap.add_apply, map_add, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [g, factor, projected, dite_eq_left (show contributes R.E R.S' R.n J i.val from i.property)]
  rfl

private lemma sum_sigma (hs : ∀ i, (R.E i).datum.IsElliptic →
    R.indices (some i) ⊆ R.indices none) :
    (∑ J ∈ R.indices none, R.evaluate J w (R.rho J δ)) -
      ∑ i, R.factor i • ∑ J ∈ R.indices (some i), R.evaluate J w (R.projected i J δ) =
    ∑ J ∈ R.indices none, R.evaluate J w (R.sigma J δ) := by
  simp_rw [← R.sigma_at δ w]
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm (s := R.indices none)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : (R.E i).datum.IsElliptic
  · rw [Finset.smul_sum]
    refine Finset.sum_subset (hs i hi) fun J _ hJ => ?_
    have hn : ¬contributes R.E R.S' R.n J i := fun h => hJ h.2
    simp [projected, hn]
  · simp [factor, endoscopicFactor, hi]

private lemma evaluate_stable (J : Submodule ℤ (I → ℤ))
    (q : rationalU F N R.S R.n J ⊗[ℂ] (stableFibre p s ⧸ stableAnn p s R.r)) :
    R.evaluate J w (stableCoefficient p s R.r (rationalU F N R.S R.n J) q) =
      R.evaluate J (w.comp (stableInclusion p s R.r)) q := by
  induction q using TensorProduct.inductionOn with
  | tmul v x => rfl
  | add _ _ h k => simp only [map_add, h, k]

end StableRow

section Errors

variable {S : Finset (I → ℤ)} {d : Torus F I → ℝ}

omit [CharZero F] in
private lemma sum_representatives {T : Type a} (hd : IsRadius d) (U : Finset T)
    (f : T → Torus F I → ℂ) (Y : T → Germ (atOne F I) ℂ)
    (h : ∀ i, ∃ g, Equivalent S d (f i) g ∧ germ F I g = Y i) :
    ∃ g, Equivalent S d (∑ i ∈ U, f i) g ∧ germ F I g = ∑ i ∈ U, Y i := by
  induction U using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ⟨0, Equivalent.refl S hd _, map_zero _⟩
  | @insert i U hi ih =>
    obtain ⟨g, hg, eg⟩ := h i
    obtain ⟨k, hk, ek⟩ := ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨g + k, hg.add hd hk, by rw [map_add, eg, ek]⟩

variable {T : Type a} [Fintype T] {L : Type t} [Fintype L]
  (E : T → WeightedTransfer B W) (rows : L → StableRow.{u,v,w,x,y,z} p s F N I W)
  (π : ∀ l, T → Option (rows l).U)

private lemma transfer_expansion (hd : IsRadius d) (f : B.Q) (γ : Torus F I → Dist A)
    (Q : ∀ i, Dist A →ₗ[ℂ] Dist (E i).target) (Y : T → L → Germ (atOne F I) ℂ)
    (h : ∀ i, (E i).datum.IsElliptic → ∃ g, Equivalent S d
      (fun a => Q i (γ a) ((E i).transfer f)) g ∧
      germ F I g = ∑ l, if (StableRow.projection E rows π).leviElliptic l (π l i) then Y i l else 0) :
    ∃ g, Equivalent S d (fun a => endoscopicWeighted E 1 Q (γ a) f) g ∧
      germ F I g = ∑ i, (StableRow.projection E rows π).column 1 Y i := by
  let c := fun i => endoscopicFactor (E i).datum.IsElliptic 1 (matrixCenterIndex (E i).datum)
  let h' := fun i a => Q i (γ a) ((E i).transfer f)
  have he : (fun a => endoscopicWeighted E 1 Q (γ a) f) = ∑ i, c i • h' i := by
    funext a
    simp only [endoscopicWeighted, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, LinearMap.comp_apply, c, h']
    rfl
  rw [he]
  apply sum_representatives hd
  intro i
  change ∃ g, Equivalent S d (c i • h' i) g ∧ germ F I g = c i •
    ∑ l, if (StableRow.projection E rows π).leviElliptic l (π l i) then Y i l else 0
  by_cases hi : (E i).datum.IsElliptic
  · obtain ⟨g, hg, eg⟩ := h i hi
    exact ⟨c i • g, hg.smul (c i), by rw [map_smul, eg]⟩
  · have hz : c i = 0 := by simp [c, endoscopicFactor, hi]
    rw [hz, zero_smul, zero_smul]
    exact ⟨0, Equivalent.refl S hd _, map_zero _⟩

end Errors

section Regroup

variable {T : Type a} [Fintype T] {L : Type t} [Fintype L]
  (E : T → WeightedTransfer B W) (R : L → StableRow.{u,v,w,x,y,z} p s F N I W)
  (π : ∀ l, T → Option (R l).U)
  (X : T → L → Submodule ℤ (I → ℤ) → Germ (atOne F I) ℂ)

omit [Fintype L] in
private lemma fiber_indices (l : L) (u : Option (R l).U) :
    (StableRow.projection E R π).fiber
      (fun i k => ∑ J ∈ (R k).indices (π k i), X i k J) l u =
      ∑ J ∈ (R l).indices u, (StableRow.projection E R π).fiber (fun i k => X i k J) l u := by
  simp only [LeviProjection.fiber]
  rw [Finset.sum_comm (s := (R l).indices u)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : π l i = u := (Finset.mem_filter.mp hi).2
  rw [h, Finset.smul_sum]

omit [Fintype L] in
private lemma subtract_row (δ : stableFibre p s) (l : L)
    (w : Module.Dual ℂ (geometricAt A p ⧸ orbitalAnn p (R l).r))
    (hs : ∀ i, ((R l).E i).datum.IsElliptic → (R l).indices (some i) ⊆ (R l).indices none)
    (hf : ∀ i, ((R l).E i).datum.IsElliptic → ∀ J ∈ (R l).indices (some i),
      (StableRow.projection E R π).fiber (fun j k => X j k J) l (some i) =
        (R l).evaluate J w ((R l).projected i J δ)) :
    let D := StableRow.projection E R π
    let Y := fun i k => ∑ J ∈ (R k).indices (π k i), X i k J
    (∑ J ∈ (R l).indices none, (R l).evaluate J w ((R l).rho J δ)) -
        D.lower 1 l (D.fiber Y l) =
      ∑ J ∈ (R l).indices none,
        ((R l).evaluate J w ((R l).sigma J δ) - D.fiber (fun j k => X j k J) l none) := by
  intro D Y
  have he : D.lower 1 l (D.fiber Y l) = D.fiber Y l none +
      ∑ i, (R l).factor i • ∑ J ∈ (R l).indices (some i),
        (R l).evaluate J w ((R l).projected i J δ) := by
    rw [LeviProjection.lower, Fintype.sum_option]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
    · change endoscopicFactor True 1 1 • _ = _
      simp [endoscopicFactor]
    · change (R l).factor i • D.fiber Y l (some i) = _
      by_cases hi : ((R l).E i).datum.IsElliptic
      · have hi' : D.fiber Y l (some i) = _ := fiber_indices E R π X l (some i)
        rw [hi']
        exact congrArg ((R l).factor i • ·) (Finset.sum_congr rfl (hf i hi))
      · simp [StableRow.factor, endoscopicFactor, hi]
  have hi : D.fiber Y l none = _ := fiber_indices E R π X l none
  rw [he, add_comm (D.fiber Y l none), ← sub_sub, (R l).sum_sigma δ w hs, hi,
    Finset.sum_sub_distrib]

end Regroup

set_option maxHeartbeats 2500000 in
theorem stableExpansion : StableExpansionStatement.{u,v,w,x,y,z,t,a} := by
  intro A B p s δ f F _ _ _ _ _ N I _ S d hd W _ _ T _ E L _ G R π D hn hG hs
    γ P Q w v τ X image lift ordinary top stable Y ho hq hf hp
  obtain ⟨g, hg, eg⟩ := ho
  obtain ⟨k, hk, ek⟩ := transfer_expansion E R π hd f γ Q Y hq
  have e : Equivalent S d (fun a => stableWeighted E P Q (γ a) f) (g - k) := by
    have he := hg.add hd (hk.smul (-1))
    rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at he
    exact he
  have er (l : L) :
      (∑ J ∈ (R l).indices none, ordinary l J) - D.lower 1 l (D.fiber Y l) =
        ∑ J ∈ (R l).indices none, (top l J - D.fiber (fun j k => X j k J) l none) :=
    subtract_row E R π X δ l (w l) (hs l) (hf l)
  have et (J : Submodule ℤ (I → ℤ)) : D.fiber (fun j k => X j k J) G none = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have h := (@Finset.mem_filter T (fun j => D.project G j = none)
      (fun _ => Classical.propDecidable _) Finset.univ i).mp hi
    exact (hG i h.2).elim
  have e₁ : germ F I (g - k) = (∑ J ∈ (R G).indices none, top G J) +
      ∑ l ∈ Finset.univ.erase G, ∑ J ∈ (R l).indices none, stable l J := by
    rw [map_sub, eg, ek, D.sum_column 1 Y hn, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ G)]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun l hl => ?_)
    · rw [er]
      simp only [et, sub_zero]
    · rw [er]
      refine Finset.sum_congr rfl fun J hJ => ?_
      obtain ⟨hi, he⟩ := hp l (Finset.mem_erase.mp hl).1 J hJ
      change image l J = _ at hi
      rw [he, hi]
  refine ⟨g - k, e, e₁, ?_⟩
  intro htop hv
  rw [e₁, ← Finset.add_sum_erase Finset.univ
    (fun l => ∑ J ∈ (R l).indices none, stable l J) (Finset.mem_univ G)]
  refine congrArg (· + _) (Finset.sum_congr rfl fun J hJ => ?_)
  change (R G).evaluate J (w G) ((R G).sigma J δ) = (R G).evaluate J (v G) (τ G J)
  have hi : image G J = _ := htop J hJ
  rw [← hi, hv]
  exact (R G).evaluate_stable (w G) J (τ G J)

end Langlands.Stabilization.Local.Weighted.Expansions
