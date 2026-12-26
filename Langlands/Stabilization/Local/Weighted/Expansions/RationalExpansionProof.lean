import Langlands.Stabilization.Local.Weighted.Expansions.RationalExpansion
import Langlands.Stabilization.Local.Weighted.Expansions.OrbitalExpansionProof
import Langlands.Stabilization.Local.Weighted.Expansions.RationalSpaceLawsProof

/-! # Descent of the signed orbital expansion and removal of inactive roots -/

noncomputable section

open Classical Filter Topology Langlands.GMFamily Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.LogGerm Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions
namespace RationalRows

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {I : Type} [Fintype I] {N : ℕ}

private lemma left_inverse (hN : 0 < N) :
    ∃ Q : Torus F I → Torus F I, ∀ᶠ t in 𝓝 1, Q (t ^ N) = t := by
  let m := fun i j : I => if j = i then (1 : ℤ) else 0
  let g := fun t : Torus F I => fun i : I => rationalEval F (fun j => (m i j : ℚ) / N) t
  let unit := fun x : F => if h : x ≠ 0 then Units.mk0 x h else 1
  have he := (powerChart F I N hN).2.2.2.1
  refine ⟨fun t i => unit (g t i), ?_⟩
  filter_upwards [eventually_all.mpr (fun i => he (m i))] with t ht
  funext i
  have hi : g (t ^ N) i = (t i : F) := by
    change rationalEval F _ _ = _
    rw [ht i]
    simp [eval, m]
  change unit (g (t ^ N) i) = t i
  rw [hi]
  simp [unit, Units.ne_zero]

omit [CharZero F] in
private lemma replace_right {S : Finset (I → ℤ)} {d : Torus F I → ℝ} {f g h : Torus F I → ℂ}
    (hfg : Equivalent S d f g) (he : g =ᶠ[𝓝 1] h) : Equivalent S d f h := by
  obtain ⟨r, hr, hs⟩ := hfg
  refine ⟨r, hr, fun c hc => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hs c hc
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, he] with t ht heq
  simpa only [Pi.sub_apply, heq] using ht

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {R : Finset E} {a : Submodule ℝ E}

private lemma induced_eq (χ : a → I → ℤ) (t : Torus F I)
    (ht : ∀ α ∈ restrictedRoots a R,
        rationalEval F (fun j => (χ α j : ℚ) / N) (t ^ N) = (eval (χ α) t : F))
    (K : Finset E) (hK : K ⊆ R) (L : Submodule ℝ E) (ρ : a → a) :
    inducedFamily K L a (rationalCorrection F a ρ (fun α j => (χ α j : ℚ) / N) (t ^ N)) =
      inducedFamily K L a (correctionFamily a ρ (perturbationBase a F χ t)) := by
  funext D Λ
  unfold inducedFamily
  split
  · rename_i h
    have hs : h.choose ⊆ K := Finset.mem_powerset.mp (Finset.mem_filter.mp h.choose_spec.1).1
    unfold rationalCorrection correctionFamily
    refine Finset.prod_congr rfl fun α hα => ?_
    have hr : α ∈ restrictedRoots a R := Finset.image_mono (restrictedRoot a) (hs.trans hK) hα
    unfold rootCorrection rationalBase perturbationBase
    simp only [ht α hr]
  · rfl

omit [CharZero F] in
private lemma active_sum (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (S active : Finset (I → ℤ)) (n : ℕ)
    (b : Finset (I → ℤ) → ℝ)
    (hb : ∀ D ⊆ S, ∀ β ∈ D, β ∉ active → b D = 0) :
    basisSum F S n b = basisSum F (S ∩ active) n b := by
  unfold basisSum
  symm
  apply Finset.sum_subset
  · intro D hD
    obtain ⟨m, ⟨hm, hi⟩, he⟩ := mem_rootBases.mp hD
    exact mem_rootBases.mpr ⟨m, ⟨fun i => (Finset.mem_inter.mp (hm i)).1, hi⟩, he⟩
  · intro D hD hnot
    have hs := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
    have hn : ¬ D ⊆ active := by
      intro ha
      obtain ⟨m, ⟨hm, hi⟩, he⟩ := mem_rootBases.mp hD
      apply hnot
      refine mem_rootBases.mpr ⟨m, ⟨fun i => Finset.mem_inter.mpr ⟨hm i, ha ?_⟩, hi⟩, he⟩
      exact show m i ∈ (D : Set (I → ℤ)) from he ▸ Set.mem_range_self i
    obtain ⟨β, hd, hn⟩ := Finset.not_subset.mp hn
    simp [hb D hs β hd hn]

variable {A : Tests} (p : Filter A.Index) {T : Type*} [AddCommGroup T] [Module ℂ T]
  (r : T →ₗ[ℂ] A.Q) (w : Module.Dual ℂ (geometricAt A p ⧸ orbitalAnn p r))
  {ι : Type*} (B : Module.Basis ι ℂ (geometricAt A p))

set_option maxHeartbeats 700000 in
private lemma transport (e : Germ (atOne F I) ℂ ≃ₗ[ℂ] Germ (atOne F I) ℂ)
    (S active : Finset (I → ℤ)) (n : ℕ) (b : ι → Finset (I → ℤ) → ℝ)
    (hz : ∀ i, ∀ D ⊆ S, ∀ β ∈ D, β ∉ active → b i D = 0)
    (he : ∀ J i, e (germ F I (rationalClassSum F N (S ∩ active) n J (b i))) =
      germ F I (classSum F (S ∩ active) n J (b i)))
    (hb : ∀ J i, germ F I (classSum F S n J (b i)) ∈ U F S n J)
    (hc : ∀ J i, germ F I (rationalClassSum F N (S ∩ active) n J (b i)) ∈
      rationalU F N (S ∩ active) n J) (γ : geometricAt A p) :
    (∑ J ∈ classes S n,
      let V := U F S n J
      let ρ := inverseRhoJ p r B F S n J b (hb J)
      (TensorProduct.rid ℂ V (w.lTensor V (ρ γ))).val) =
    e (∑ J ∈ classes (S ∩ active) n,
      let V := rationalU F N (S ∩ active) n J
      let ρ := ((-1 : ℂ) ^ n) • rationalRhoJ F N p r B (S ∩ active) n J b (hc J)
      (TensorProduct.rid ℂ V (w.lTensor V (ρ γ))).val) := by
  have hγ : γ ∈ Submodule.span ℂ (Set.range B) := by rw [B.span_eq]; trivial
  induction hγ using Submodule.span_induction with
  | mem γ hγ =>
    obtain ⟨i,rfl⟩ := hγ
    simp only [inverseRhoJ, rhoJ, rationalRhoJ, LinearMap.smul_apply,
      Module.Basis.constr_basis, map_smul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      Submodule.coe_smul_of_tower, map_sum, he]
    rw [← Finset.smul_sum, ← Finset.smul_sum, ← map_sum, sum_classSum,
      ← Finset.smul_sum, ← Finset.smul_sum, ← map_sum, sum_classSum, active_sum F S active n _ (hz i)]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, Submodule.coe_add, Finset.sum_add_distrib, hx, hy]
  | smul z x _ hx =>
    simp only [map_smul, Submodule.coe_smul_of_tower, ← Finset.smul_sum, hx]

end RationalRows

open RationalRows

universe u v w z s y

set_option maxHeartbeats 1600000 in
/-- Use numerator coordinates for inversion and descend along a single power map. -/
theorem rationalExpansion : RationalExpansionStatement.{u,v,w,z,s,y} := by
  intro A p ι B F _ _ _ _ _ I _ N hN S active d hd E _ _ _ R a hR ha q χ e X hχ hq
    T _ _ r w f c roots C n b h
  let P := fun t : Torus F I => t ^ N
  obtain ⟨_, _, _, heval, _, hs⟩ := powerChart F I N hN
  obtain ⟨hd', hsave⟩ := hs d hd
  obtain ⟨Q, hQ⟩ := left_inverse (F := F) (I := I) hN
  obtain ⟨u, hu, hclass⟩ := rationalSpaceLaws F I N hN
  let f' := fun L => (LinearMap.funLeft ℂ ℂ P).comp (f L)
  have hroot : ∀ᶠ t in 𝓝 (1 : Torus F I), ∀ α ∈ restrictedRoots a R,
      rationalEval F (fun j => (χ α j : ℚ) / N) (t ^ N) = (eval (χ α) t : F) :=
    (eventually_all_finset _).mpr (fun α _ => heval (χ α))
  let c' := fun i t => correctionFamily a (fun α => q i α • α) (perturbationBase a F χ t)
  have hh (i : ι) (L : Submodule ℝ E) (hL : L ∈ leviSpaces R a) :
      Equivalent S (d ∘ P) (fun _ => w L ((orbitalAnn p (r L)).mkQ (B i))) (fun t =>
        ∑ K ∈ leviSpaces R L,
          familyZeroValue (roots K) L (inducedFamily (roots K) L a (c' i t)) * f' K (B i) t) := by
    refine replace_right ((hsave S _ _).mp (h i L hL)) ?_
    filter_upwards [hroot] with t ht
    refine Finset.sum_congr rfl fun K _ => ?_
    have he := induced_eq χ t ht (roots K) (Finset.filter_subset _ _) L (fun α => q i α • α)
    exact congrArg (fun z => familyZeroValue (roots K) L z * f K (B i) (P t)) he
  obtain ⟨hb', hγ⟩ := orbitalExpansion A p ι B F I S (d ∘ P) hd' R a hR ha q χ e hχ T r w f' hh
  let hb := fun L J i => ((hclass (C L) (n L) J).2.1 (b L i)).1
  refine ⟨hb, fun γ => ?_⟩
  obtain ⟨g, hg, eg⟩ := hγ γ
  refine ⟨g ∘ Q, (hsave S _ _).mpr ?_, u.injective ?_⟩
  · refine replace_right hg ?_
    filter_upwards [hQ] with t ht
    exact congrArg g ht.symm
  · rw [hu]
    have he : germ F I (fun t => (g ∘ Q) (t ^ N)) = germ F I g := by
      apply Germ.coe_eq.mpr
      apply mem_inf_of_left
      filter_upwards [hQ] with t ht
      exact congrArg g ht
    rw [he, eg, map_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    let D := ((restrictedRoots a (roots L)).erase 0).image χ
    refine transport p (r L) (w L) B u D active (n L) (b L) ?_
      (fun J i => ((hclass (C L) (n L) J).2.1 (b L i)).2) (hb' L) (hb L) γ
    intro i Y hY β hβ hnot
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp (hY hβ)
    have hm : α ∈ (restrictedRoots a R).erase 0 :=
      Finset.erase_subset_erase _ (Finset.image_mono (restrictedRoot a)
        (Finset.filter_subset (fun δ => restrictedRoot L δ = 0) R)) hα
    have hz : q i (X (χ α)) • X (χ α) = 0 := by rw [(hχ α hm).2, hq i α hm hnot, zero_smul]
    exact mul_eq_zero_of_right _ ((basisWeight_laws I a _ _).2.1 Y (χ α) hβ hz)

end Langlands.Stabilization.Local.Weighted.Expansions
