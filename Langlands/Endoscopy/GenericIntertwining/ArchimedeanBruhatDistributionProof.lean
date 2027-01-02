import Langlands.Endoscopy.GenericIntertwining.ArchimedeanBruhatDistributionStatement
import Langlands.Analysis.LinearFieldDistributionProof
import Langlands.Analysis.FixedSupportTestDerivative
import Langlands.Representation.RealReductive.GenericStabilizerProof
import Langlands.Representation.RealReductive.SubgroupCharacterDifferentialProof
import Langlands.Representation.RealReductive.NilradicalConjugationHaar
import Langlands.Representation.RealReductive.SmoothVectorsLie

/-! # Eliminating distributions on the locus of nonzero nilradical intersections -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.LinearLieGroup Langlands.Analysis
open TopologicalSpace Set Module Filter
open scoped Distributions ContDiff

universe u v

private theorem flow_eigen {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Opens E} (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ)
    (k : ℝ × E → E) (D : E → E) (ξ : ℝ → ℂ) (z : ℂ)
    (hk : ContDiff ℝ ∞ k) (hkΩ : ∀ t x, x ∈ Ω → k (t, x) ∈ Ω)
    (hi : ∀ t x, k (-t, k (t, x)) = x) (h0 : ∀ x, k (0, x) = x)
    (hd : ∀ x, HasDerivAt (fun t => k (t, x)) (D x) 0) (hξ : HasDerivAt ξ z 0)
    (he : ∀ t (a b : 𝓓(Ω, ℂ)), (∀ x, b x = a (k (t, x))) → T b = ξ t * T a)
    (a b : 𝓓(Ω, ℂ)) (hb : ∀ x, b x = fderiv ℝ a x (D x)) : T b = z * T a := by
  classical
  let s := Ioo (-1 : ℝ) 1
  let K : Compacts E := ⟨k '' (Icc (-1 : ℝ) 1 ×ˢ tsupport a) ∪ tsupport b,
    ((isCompact_Icc.prod a.hasCompactSupport).image hk.continuous).union b.hasCompactSupport⟩
  have hK : (K : Set E) ⊆ Ω := by
    refine union_subset ?_ b.tsupport_subset
    rintro _ ⟨⟨t, x⟩, ⟨_, hx⟩, rfl⟩
    exact hkΩ t x (a.tsupport_subset hx)
  let inc : 𝓓_{K}(E, ℂ) →L[ℂ] 𝓓(Ω, ℂ) := TestFunction.ofSupportedInCLM ℂ hK
  let H := a ∘ k
  have hH : ContDiff ℝ ∞ H := a.contDiff.comp hk
  have hsup (t) (ht : t ∈ s) : EqOn (fun x => H (t, x)) 0 (K : Set E)ᶜ := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport (f := (a : E → ℂ))
    intro h
    apply hx
    exact Or.inl ⟨(-t, k (t, x)), ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, h⟩, hi t x⟩
  let F (t : ℝ) : 𝓓_{K}(E, ℂ) := if ht : t ∈ s then
      ⟨fun x => H (t, x), hH.comp (contDiff_const.prodMk contDiff_id), hsup t ht⟩ else 0
  have hF (t) (ht : t ∈ s) (x) : F t x = H (t, x) := by simp only [F, dite_eq_left ht]; rfl
  let g : 𝓓_{K}(E, ℂ) := ⟨b, b.contDiff, fun _ hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (Or.inr h))⟩
  have hg (x) : g x = fderiv ℝ H (0, x) (1, 0) := by
    have hline : HasDerivAt (fun t : ℝ => (t, x)) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ _)
    have h₁ := (a.contDiff.differentiable (by simp) (k (0, x))).hasFDerivAt.comp_hasDerivAt 0 (hd x)
    rw [h0, ← hb] at h₁
    exact h₁.unique ((hH.differentiable (by simp) (0, x)).hasFDerivAt.comp_hasDerivAt 0 hline)
  have hs : (0 : ℝ) ∈ s := ⟨by norm_num, by norm_num⟩
  have hh := hasDerivAt_fixedSupportTestFamily isOpen_Ioo hs hH F hF g hg
    ((T ∘L inc).restrictScalars ℝ)
  apply hh.unique
  refine (hξ.mul_const (T a)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  exact he t a (inc (F t)) (hF t ht)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {B P : ParabolicPair R} {Ω : Opens 𝔸}

private theorem graded_generators (P : ParabolicPair R) (hp : P.IsMinimal) :
    ∃ (d : 𝔸) (n : ℕ) (X : Fin n → R.lieAlgebra),
      (∀ i, (X i : 𝔸) ∈ P.nilradical ∧ ∃ w : ℝ, 1 ≤ w ∧
        d * (X i : 𝔸) - (X i : 𝔸) * d = w • (X i : 𝔸)) ∧
      ∀ Z : R.lieAlgebra, (Z : 𝔸) ∈ P.nilradical → ∃ c : Fin n → ℝ, ∑ i, c i • X i = Z := by
  obtain ⟨D, hd⟩ := (P.simpleRootCoordinates hp).surjective (fun _ => 1)
  have hd' (i : P.simpleRestrictedRoots) : i.val D.val = 1 := congrFun hd i
  let d := (D.val : 𝔸)
  let S := {X : R.lieAlgebra | (X : 𝔸) ∈ P.nilradical ∧ ∃ w : ℝ, 1 ≤ w ∧
    d * (X : 𝔸) - (X : 𝔸) * d = w • (X : 𝔸)}
  obtain ⟨X, hx, hs, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  refine ⟨d, _, X, hx, fun Z hz => (Submodule.mem_span_range_iff_exists_fun ℝ).mp ?_⟩
  rw [hs]
  have hsub : P.nilradical ≤ (Submodule.span ℝ S).map R.lieAlgebra.toSubmodule.subtype := by
    refine iSup₂_le fun α ha Y hy => ?_
    obtain ⟨hl, he⟩ := P.mem_rootSpace.mp hy
    refine ⟨⟨Y, hl⟩, Submodule.subset_span ⟨P.rootSpace_le_nilradical ha hy, α D.val, ?_,
      he D.val⟩, rfl⟩
    have hD : D.val ∈ P.openPositiveChamber :=
      P.mem_openPositiveChamber_iff_simpleRestrictedRoots.mpr fun i => by rw [hd']; norm_num
    obtain ⟨n, hn⟩ := P.exists_sum_simpleRestrictedRoots ha
    have ha' : α D.val = ((∑ i, n i : ℕ) : ℝ) := by
      rw [hn]
      simp only [LinearMap.sum_apply, ← Nat.cast_smul_eq_nsmul ℝ, LinearMap.smul_apply,
        hd', smul_eq_mul, mul_one, Nat.cast_sum]
    have hpos := hD α ha
    rw [ha'] at hpos ⊢
    exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)
  obtain ⟨Y, hy, he⟩ := hsub hz
  exact (show Y = Z from Subtype.ext he) ▸ hy

private theorem flow_smooth (X : R.lieAlgebra) :
    ContDiff ℝ ∞ (fun t : ℝ => (R.toUnits (R.exp (t • X)) : 𝔸)) := by
  simp_rw [R.coe_toUnits_exp]
  exact (Langlands.LinearLieGroup.contDiff_exp 𝔸).comp
    (contDiff_id.smul (contDiff_const (c := (X : 𝔸))))

private theorem flow_speed (X : R.lieAlgebra) :
    HasDerivAt (fun t : ℝ => (R.toUnits (R.exp (t • X)) : 𝔸)) (X : 𝔸) 0 := by
  simp_rw [R.coe_toUnits_exp]
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (X : 𝔸) 0
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact h

private theorem right_eigen (hΩ : (Ω : Set 𝔸) = range (Units.val : 𝔸ˣ → 𝔸))
    (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ)
    (hr : ∀ m ∈ P.nilradicalSubgroup, ∀ a b : 𝓓(Ω, ℂ),
      (∀ x, b x = a (x * (R.toUnits m : 𝔸))) → T b = T a)
    (Y : R.lieAlgebra) (hy : (Y : 𝔸) ∈ P.nilradical) (a b : 𝓓(Ω, ℂ))
    (hb : ∀ x, b x = fderiv ℝ a x (x * (Y : 𝔸))) : T b = 0 * T a := by
  refine flow_eigen T (fun p => p.2 * (R.toUnits (R.exp (p.1 • Y)) : 𝔸))
    (fun x => x * (Y : 𝔸)) (fun _ => 1) 0
    (contDiff_snd.mul ((flow_smooth Y).comp contDiff_fst)) ?_ ?_ ?_
    (fun x => (flow_speed Y).const_mul x) (hasDerivAt_const _ _) ?_ a b hb
  · intro t x hx
    rw [SetLike.mem_coe.symm, hΩ] at hx ⊢
    obtain ⟨u, rfl⟩ := hx
    exact ⟨u * R.toUnits (R.exp (t • Y)), rfl⟩
  · intro t x
    rw [neg_smul, R.exp_neg, map_inv, mul_assoc, Units.mul_inv, mul_one]
  · intro x
    rw [zero_smul, R.exp_zero, map_one, Units.val_one, mul_one]
  · intro t p q h
    rw [one_mul]
    exact hr (R.exp (t • Y)) (P.exp_mem_nilradicalSubgroup (P.nilradical.smul_mem t hy)) p q h

variable [MeasurableSpace G] {U : Subgroup G} {c : JacquetCell U} {χ : U →* ℂˣ}

private theorem left_eigen (hΩ : (Ω : Set 𝔸) = range (Units.val : 𝔸ˣ → 𝔸))
    (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ)
    (hl : ∀ (m : G) (n : U), (n : G) = c.long * m * c.long⁻¹ → ∀ a b : 𝓓(Ω, ℂ),
      (∀ x, b x = a ((R.toUnits m⁻¹ : 𝔸) * x)) → T b = (χ n : ℂ) * T a)
    (X : R.lieAlgebra) (n : ℝ → U) (z : ℂ)
    (hn : ∀ t, (n t : G) = c.long * R.exp (t • X) * c.long⁻¹)
    (hz : HasDerivAt (fun t => (χ (n t) : ℂ)) z 0) (a b : 𝓓(Ω, ℂ))
    (hb : ∀ x, b x = fderiv ℝ a x (-(X : 𝔸) * x)) : T b = z * T a := by
  refine flow_eigen T (fun p => (R.toUnits (R.exp (p.1 • -X)) : 𝔸) * p.2)
    (fun x => -(X : 𝔸) * x) _ z
    (((flow_smooth (-X)).comp contDiff_fst).mul contDiff_snd) ?_ ?_ ?_
    (fun x => (flow_speed (-X)).mul_const x) hz ?_ a b hb
  · intro t x hx
    rw [SetLike.mem_coe.symm, hΩ] at hx ⊢
    obtain ⟨u, rfl⟩ := hx
    exact ⟨R.toUnits (R.exp (t • -X)) * u, rfl⟩
  · intro t x
    rw [neg_smul, R.exp_neg, map_inv, ← mul_assoc, Units.inv_mul, one_mul]
  · intro x
    rw [zero_smul, R.exp_zero, map_one, Units.val_one, one_mul]
  · intro t p q h
    apply hl _ _ (hn t) p q
    simpa only [smul_neg, R.exp_neg] using h

private theorem cell_frequency (hc : GenericCell B P c χ) :
    ∃ F : R.lieAlgebra →ₗ[ℝ] ℝ,
      (∀ i : B.simpleRestrictedRoots, ∃ X : R.lieAlgebra, (X : 𝔸) ∈ B.rootSpace i.val ∧
        F X ≠ 0) ∧
      (∀ X Y : R.lieAlgebra, (X : 𝔸) ∈ B.nilradical → (Y : 𝔸) ∈ B.nilradical →
        F ⁅X, Y⁆ = 0) ∧
      ∀ X : R.lieAlgebra, (X : 𝔸) ∈ B.nilradical → ∃ n : ℝ → U,
        (∀ t, (n t : G) = c.long * R.exp (t • X) * c.long⁻¹) ∧
        HasDerivAt (fun t => (χ (n t) : ℂ)) (F X * Complex.I) 0 := by
  have hclosed : IsClosed (U : Set G) := by
    have he : (U : Set G) = (fun g => c.long⁻¹ * g * c.long) ⁻¹'
        (B.nilradicalSubgroup : Set G) := by
      ext g
      change g ∈ U ↔ c.long⁻¹ * g * c.long ∈ B.nilradicalSubgroup
      rw [← hc.radical, show c.long * (c.long⁻¹ * g * c.long) * c.long⁻¹ = g by group]
    rw [he]
    exact B.isClosed_nilradicalSubgroup.preimage (by fun_prop)
  obtain ⟨f, hf, hb⟩ := R.subgroupCharacterDifferential U χ hclosed hc.continuous hc.unitary
  let A := R.adjoint c.long
  have hpath (X : R.lieAlgebra) (hx : (X : 𝔸) ∈ B.nilradical) (t : ℝ) :
      R.exp (t • A X) ∈ U := by
    unfold A
    rw [← map_smul, R.exp_adjoint_apply, hc.radical]
    exact B.exp_mem_nilradicalSubgroup (B.nilradical.smul_mem t hx)
  let n (X) (hx) (t) : U := ⟨_, hpath X hx t⟩
  have hn (X) (hx) (t) : (n X hx t : G) = c.long * R.exp (t • X) * c.long⁻¹ := by
    change R.exp (t • R.adjoint c.long X) = _
    rw [← map_smul, R.exp_adjoint_apply]
  refine ⟨f.comp A.toLinearMap, ?_, ?_, fun X hx =>
    ⟨n X hx, hn X hx, (hf (A X) (n X hx) (fun _ => rfl)).2⟩⟩
  · intro i
    obtain ⟨X, hx, m, hm, hne⟩ := hc.generic _ i.property
    refine ⟨X, hx, fun h => hne (Units.ext ?_)⟩
    change f (A X) = 0 at h
    have hy := B.rootSpace_le_nilradical i.property.1 hx
    have e : n X hy 1 = m := Subtype.ext (by rw [hn X hy, one_smul, hm])
    simpa only [e, h, Complex.ofReal_zero, zero_mul, mul_zero, Complex.exp_zero, Units.val_one]
      using (hf (A X) (n X hy) (fun _ => rfl)).1 1
  · intro X Y hx hy
    change f (R.adjoint c.long ⁅X,Y⁆) = 0
    rw [R.adjoint_lie]
    exact hb _ _ (hpath X hx) (hpath Y hy)

set_option maxHeartbeats 800000 in
/-- Differentiate both translation laws and apply graded field vanishing using
an infinitesimal stabilizer detected by the Whittaker character. -/
theorem bruhatDistributionVanishing : BruhatDistributionVanishing.{u,v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ R B P U c χ hc hp Ω hΩ T hl hr hs
  obtain ⟨F, hg, hb, hf⟩ := cell_frequency hc
  obtain ⟨d, n, X, hx, hX⟩ := graded_generators B hc.minimal
  obtain ⟨e, m, Y, hy, hY⟩ := graded_generators P hp
  let L : Fin n ⊕ Fin m → End ℝ 𝔸 := Sum.elim
    (fun i => LinearMap.mulLeft ℝ (-(X i : 𝔸))) (fun j => LinearMap.mulRight ℝ (Y j : 𝔸))
  let z : Fin n ⊕ Fin m → ℂ := Sum.elim (fun i => F (X i) * Complex.I) (fun _ => 0)
  refine linearFieldDistributionVanishing L z T ?_ ?_ ?_
  · refine ⟨LinearMap.mulLeft ℝ d - LinearMap.mulRight ℝ e, ?_⟩
    rintro (i|j)
    · obtain ⟨w, hw, he⟩ := (hx i).2
      refine ⟨w, hw, LinearMap.ext fun a => ?_⟩
      change d * (-(X i : 𝔸) * a) - (-(X i : 𝔸) * a) * e -
        -(X i : 𝔸) * (d * a - a * e) = w • (-(X i : 𝔸) * a)
      rw [neg_mul, smul_neg, ← smul_mul_assoc, ← he]
      noncomm_ring
    · obtain ⟨w, hw, he⟩ := (hy j).2
      refine ⟨w, hw, LinearMap.ext fun a => ?_⟩
      change d * (a * (Y j : 𝔸)) - a * (Y j : 𝔸) * e -
        (d * a - a * e) * (Y j : 𝔸) = w • (a * (Y j : 𝔸))
      rw [← mul_smul_comm, ← he]
      noncomm_ring
  · rintro (i|j) a b h
    · obtain ⟨q, hq, hz⟩ := hf (X i) (hx i).1
      exact left_eigen hΩ T hl (X i) q _ hq hz a b h
    · exact right_eigen hΩ T hr (Y j) (hy j).1 a b h
  · intro x hxΩ hxt
    obtain ⟨g, rfl, h⟩ := hs x hxΩ hxt
    obtain ⟨Z, hz, hw, hne⟩ := ParabolicPair.genericStabilizer B P g hc.minimal F hg hb h
    let W : R.lieAlgebra := ⟨R.ad g⁻¹ Z, R.ad_mem_lieAlgebra_of_mem _ Z.property⟩
    obtain ⟨p, hp⟩ := hX Z hz
    obtain ⟨q, hq⟩ := hY W hw
    refine ⟨Sum.elim p q, ?_, ?_⟩
    · let a := (R.toUnits g : 𝔸)
      let l : R.lieAlgebra →ₗ[ℝ] 𝔸 :=
        -(LinearMap.mulRight ℝ a).comp R.lieAlgebra.toSubmodule.subtype
      let r : R.lieAlgebra →ₗ[ℝ] 𝔸 :=
        (LinearMap.mulLeft ℝ a).comp R.lieAlgebra.toSubmodule.subtype
      have leq (i) : L (.inl i) a = l (X i) := neg_mul _ _
      have req (j) : L (.inr j) a = r (Y j) := rfl
      change ∑ i, Sum.elim p q i • L i a = 0
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, leq, req]
      simp only [← map_smul, ← map_sum, hp, hq]
      change -((Z : 𝔸) * (R.toUnits g : 𝔸)) + (R.toUnits g : 𝔸) * R.ad g⁻¹ Z = 0
      rw [R.ad_apply, map_inv, inv_inv, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul,
        neg_add_cancel]
    · have he := congrArg F hp
      simp only [map_sum, map_smul, smul_eq_mul] at he
      simpa only [Fintype.sum_sum_type, z, Sum.elim_inl, Sum.elim_inr, Complex.mul_I_im,
        Complex.ofReal_re, Complex.zero_im, mul_zero, Finset.sum_const_zero, add_zero, he]
        using hne

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
