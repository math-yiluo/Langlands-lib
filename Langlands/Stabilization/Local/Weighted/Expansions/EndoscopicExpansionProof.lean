import Langlands.Stabilization.Local.Weighted.Expansions.EndoscopicExpansion
import Langlands.Stabilization.Local.Weighted.Expansions.EndoscopicLawsProof
import Langlands.Stabilization.Local.Weighted.WeightedQuotientProof
import Langlands.Stabilization.Local.Weighted.LeviRegroupingProof
import Langlands.Endoscopy.Weighted.LogGerm.LeviRecursionProof
import Langlands.Endoscopy.Weighted.LogGerm.ErrorPullbackProof

/-! # Regrouping the endoscopic expansion -/

noncomputable section
open Classical Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Endoscopy.Weighted.LogGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w x y z a b

variable {A B : Tests.{u,v}} {W : Type w} [Group W] [TopologicalSpace W]
  {F : Type y} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {I K : Type} [Fintype I] [Fintype K]
  {p : Filter A.Index} {L : WeightedTransfer A W} {T : Type a} [Fintype T]
  {X : CoefficientTransfer p L F I K} {N : ℕ} {E : T → WeightedTransfer B W}

namespace EndoscopicLevi

set_option maxHeartbeats 1000000

variable (D : EndoscopicLevi.{u,v,w,x,y,a} X N E)

omit [Fintype T] in
private lemma induce_transfer (i : D.R.U)
    (q : stableFibre X.p' X.s ⧸ stableAnn X.p' X.s (D.R.r' i)) :
    evaluateQuotient (orbitalTest p D.R.r)
        (X.quotient D.R.r (D.R.E i) (D.R.r' i) (D.R.square i) q) =
      (D.R.E i).transfer.dualMap (D.R.induce i q) := by
  induction q using Submodule.Quotient.induction_on with
  | _ δ =>
    apply LinearMap.ext
    intro g
    change δ.val (L.transfer (D.R.r g)) = δ.val (D.R.r' i ((D.R.E i).transfer g))
    have hmem : δ.val ∈ (vanishing L.target X.p' ⊔ stableKernel L.target X.s).dualAnnihilator := by
      rw [Submodule.dualAnnihilator_sup_eq]
      exact δ.property
    have he := (Submodule.mem_dualAnnihilator _).mp hmem _ (D.R.square i g)
    rwa [map_sub, sub_eq_zero] at he

lemma w_quotient (h : D.Factors) (i : D.R.U) (f : B.Q)
    (q : stableFibre X.p' X.s ⧸ stableAnn X.p' X.s (D.R.r' i)) :
    (D.w f).comp (X.quotient D.R.r (D.R.E i) (D.R.r' i) (D.R.square i)) q =
      ∑ t with D.π t = some i, endoscopicFactor (E t).datum.IsElliptic
        (matrixCenterIndex (D.R.E i).datum) (matrixCenterIndex (E t).datum) • D.v i t f q := by
  let η : D.V i := ⟨D.R.induce i q, D.induced i q⟩
  have he := endoscopicIntegral_transfer D.R.E D.V D.individual h (Pi.single i η)
  rw [leviTransferSum, weightedFamilySum_single, weightedFamilySum_single] at he
  change endoscopicIntegral D.R.E D.V D.individual (evaluateQuotient (orbitalTest p D.R.r)
    (X.quotient D.R.r (D.R.E i) (D.R.r' i) (D.R.square i) q)) f = _
  rw [D.induce_transfer, he, individual, endoscopicWeighted, LinearMap.sum_apply,
    LinearMap.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : D.π t = some i
  · rw [LinearMap.smul_apply, LinearMap.comp_apply, ite_eq_left ht, ite_eq_left ht]
    rfl
  · simp [ht]

omit [Fintype T] in
private lemma pair_sum {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    {U : Type*} {l : Filter U} {V : Submodule ℂ (Germ l ℂ)}
    (s : Finset T) (c : T → ℂ) (w : Module.Dual ℂ Q) (v : T → Module.Dual ℂ Q)
    (h : ∀ q, w q = ∑ t ∈ s, c t • v t q) (x : V ⊗[ℂ] Q) :
    pairGerm w x = ∑ t ∈ s, c t • pairGerm (v t) x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]
  | tmul g q =>
    change w q • g.val = ∑ t ∈ s, c t • v t q • g.val
    simp only [h, Finset.sum_smul, smul_assoc]

lemma sum_lifts (h : D.Factors) (i : D.R.U) (δ : stableFibre X.p' X.s) (f : B.Q) :
    (∑ t with D.π t = some i, endoscopicFactor (E t).datum.IsElliptic
      (matrixCenterIndex (D.R.E i).datum) (matrixCenterIndex (E t).datum) •
        X.e (D.stableSum t δ f)) =
      ∑ J' ∈ classes (D.R.S' i) D.R.n, D.R.value i J' δ (D.w f) := by
  let c := fun t => endoscopicFactor (E t).datum.IsElliptic
    (matrixCenterIndex (D.R.E i).datum) (matrixCenterIndex (E t).datum)
  calc
    _ = ∑ t with D.π t = some i, ∑ J' ∈ classes (D.R.S' i) D.R.n,
          c t • X.e (D.R.stableValue i J' δ (D.v i t f)) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [stableSum, (Finset.mem_filter.mp ht).2, Option.elim_some, map_sum, Finset.smul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J' hJ => ?_
      simp only [EndoscopicRow.value, EndoscopicRow.stableValue, dite_eq_left hJ]
      rw [pair_sum _ c _ (fun t => D.v i t f) (D.w_quotient h i f), map_sum]
      simp only [map_smul]

variable {H : Type b} [Fintype H] (rows : H → EndoscopicLevi.{u,v,w,x,y,a} X N E)

lemma regroup (δ : stableFibre X.p' X.s) (f : B.Q) (h : ∀ l, (rows l).Factors) :
    (∑ t, endoscopicFactor (E t).datum.IsElliptic (matrixCenterIndex L.datum)
      (matrixCenterIndex (E t).datum) • X.e (∑ l, (rows l).stableSum t δ f)) =
      ∑ l, ∑ J ∈ classes (rows l).R.S (rows l).R.n,
        pairGerm ((rows l).w f) (rhoEndoscopicJ (rows l).R J δ) := by
  let Z := projection rows
  let Y := fun t l => X.e ((rows l).stableSum t δ f)
  have hn : ∀ l i, Z.leviElliptic l i → Z.leviIndex l i ≠ 0 := by
    rintro l (_ | i) _
    · exact one_ne_zero
    · exact (rows l).index_ne i
  have hc : ∀ t l, (if Z.leviElliptic l (Z.project l t) then Y t l else 0) = Y t l := by
    intro t l
    change (if ((rows l).π t).elim False (fun j => ((rows l).R.E j).datum.IsElliptic)
      then Y t l else 0) = Y t l
    cases hπ : (rows l).π t with
    | none => simp [Y, stableSum, hπ]
    | some i => exact ite_eq_left ((rows l).R.elliptic i)
  calc
    _ = ∑ t, Z.column (matrixCenterIndex L.datum) Y t := by
      simp only [LeviProjection.column, hc, map_sum]
      rfl
    _ = _ := by
      rw [Z.sum_column _ _ hn]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [(rows l).R.pair_classes, LeviProjection.lower, Fintype.sum_option]
      have hz : endoscopicFactor (Z.leviElliptic l none) (matrixCenterIndex L.datum)
          (Z.leviIndex l none) = 0 := ite_eq_right (id : ¬False)
      rw [hz, zero_smul, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (rows l).sum_lifts (h l) i δ f]
      refine congrArg (matrixEndoscopicFactor L.datum ((rows l).R.E i).datum • ·) ?_
      rw [LeviProjection.fiber]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext t
      simp only [Finset.mem_filter]
      rfl

end EndoscopicLevi

variable {S : Finset (I → ℤ)} {d : Torus F I → ℝ}

omit [CharZero F] [Fintype T] in
private lemma sum_equivalent (hd : IsRadius d) (s : Finset T) (f g : T → Torus F I → ℂ)
    (h : ∀ t, Equivalent S d (f t) (g t)) :
    Equivalent S d (∑ t ∈ s, f t) (∑ t ∈ s, g t) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Equivalent.refl S hd _
  | @insert t s ht ih =>
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    exact (h t).add hd ih

set_option maxHeartbeats 1000000 in
private lemma pulled_expansion (X : CoefficientTransfer p L F I K) (hd : IsRadius d)
    (f : B.Q) (γ : Torus F K → Dist L.target) (E : T → WeightedTransfer B W)
    (Q : ∀ t, Dist L.target →ₗ[ℂ] Dist (E t).target) (Y : T → Germ (atOne F K) ℂ)
    (S' : T → Finset (K → ℤ)) (d' : Torus F K → ℝ) (hd' : IsRadius d')
    (hc : ∀ t, (E t).datum.IsElliptic → Controls S (S' t) (torusMap X.M) d d')
    (h : ∀ t, (E t).datum.IsElliptic → ∃ g, Equivalent (S' t) d'
        (fun a' => Q t (γ a') ((E t).transfer f)) g ∧ germ F K g = Y t) :
    ∃ g, Equivalent S d
      (fun a => endoscopicWeighted E (matrixCenterIndex L.datum) Q (γ (torusMap X.M a)) f) g ∧
      germ F I g = ∑ t, endoscopicFactor (E t).datum.IsElliptic (matrixCenterIndex L.datum)
        (matrixCenterIndex (E t).datum) • X.e (Y t) := by
  let ξ : Torus F I →* Torus F K := torusMap X.M
  have hξ : Continuous ξ := by
    apply continuous_pi
    intro k
    change Continuous (fun a : Torus F I => ∏ i, a i ^ X.M k i)
    fun_prop
  let c := fun t => endoscopicFactor (E t).datum.IsElliptic (matrixCenterIndex L.datum)
    (matrixCenterIndex (E t).datum)
  let u := fun t a' => Q t (γ a') ((E t).transfer f)
  have he : ∀ t, ∃ g, Equivalent S d (c t • (u t ∘ ξ)) g ∧ germ F I g = c t • X.e (Y t) := by
    intro t
    by_cases ht : (E t).datum.IsElliptic
    · obtain ⟨g, ⟨r, hr, hg⟩, eg⟩ := h t ht
      have hv : Equivalent S d (u t ∘ ξ) (g ∘ ξ) :=
        ⟨r, hr, errorPullback F I K S (S' t) ξ d d' hξ hd hd' (hc t ht) r hr (u t - g) hg⟩
      exact ⟨c t • (g ∘ ξ), hv.smul (c t), by rw [map_smul, ← eg, X.pull]⟩
    · have hz : c t = 0 := by simp [c, endoscopicFactor, ht]
      rw [hz, zero_smul, zero_smul]
      exact ⟨0, Equivalent.refl S hd 0, map_zero _⟩
  choose g hg eg using he
  refine ⟨∑ t, g t, ?_, by rw [map_sum]; exact Finset.sum_congr rfl fun t _ => eg t⟩
  have hsum : (fun a => endoscopicWeighted E (matrixCenterIndex L.datum) Q (γ (torusMap X.M a)) f) =
      ∑ t, c t • (u t ∘ ξ) := by
    funext a
    simp only [endoscopicWeighted, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, LinearMap.comp_apply]
    rfl
  rw [hsum]
  exact sum_equivalent hd _ _ _ hg

set_option maxHeartbeats 1600000 in
theorem endoscopicExpansion : EndoscopicExpansionStatement.{u,v,w,x,y,z,a,b} := by
  intro A B p f F _ _ _ _ _ N I _ S d hd W _ _ H _
  constructor
  · intro s δ R γ P w h
    simpa only [rhoIdentityJ_eq] using h
  intro K _ L X δ γ T _ E Q D S' d' hD hd' hc h
  obtain ⟨g, hg, eg⟩ := pulled_expansion X hd f γ E Q
    (fun t => ∑ l, (D l).stableSum t δ f) S' d' hd' hc h
  exact ⟨g, hg, eg.trans (EndoscopicLevi.regroup D δ f hD)⟩

end Langlands.Stabilization.Local.Weighted.Expansions
