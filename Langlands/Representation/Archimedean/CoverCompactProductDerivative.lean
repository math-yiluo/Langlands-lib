import Langlands.Analysis.CompactTranslationDerivative
import Langlands.Geometry.Manifold.LinearLieGroup.ProductCoordinates
import Langlands.Representation.Archimedean.FiniteCoverExponential
import Langlands.Representation.RealReductive.IwasawaLieAlgebra

/-!
# Products of compact one-parameter subgroups

Coordinates of the second kind near the compact identity give the
linearity of infinitesimal right translation on a finite central cover.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Filter Function Set NormedSpace Langlands.Analysis Langlands.LinearLieGroup
open scoped ContDiff Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p)

/-- Identify the compact subalgebra inside the full Lie algebra with
its image in the ambient real algebra. -/
def compactLieAlgebraLinearEquiv : R.realKAlgebra ≃ₗ[ℝ] R.compactLieAlgebra := by
  let f : R.realKAlgebra →ₗ[ℝ] 𝔸 :=
    R.lieAlgebra.toSubmodule.subtype.comp R.realKAlgebra.toSubmodule.subtype
  let l := f.codRestrict R.compactLieAlgebra fun X => by
    rw [R.compactLieAlgebra_eq_map_realKAlgebra]
    exact ⟨X.1, X.2, rfl⟩
  refine LinearEquiv.ofBijective l ⟨?_, ?_⟩
  · intro X Y h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : R.compactLieAlgebra => (z : 𝔸)) h))
  · intro X
    have hX : (X : 𝔸) ∈ R.realKAlgebra.toSubmodule.map R.lieAlgebra.toSubmodule.subtype := by
      simpa only [R.compactLieAlgebra_eq_map_realKAlgebra] using X.property
    obtain ⟨Y, hY, he⟩ := hX
    exact ⟨⟨Y, hY⟩, Subtype.ext he⟩

@[simp] theorem coe_compactLieAlgebraLinearEquiv (X : R.realKAlgebra) :
    (R.compactLieAlgebraLinearEquiv X : 𝔸) = ((X : R.lieAlgebra) : 𝔸) := rfl

local notation "K" => R.coverMaximalCompact p
local notation "γ" => R.compactOneParameter p

include hp

/-- Compact one-parameter subgroups are continuous on a finite central cover. -/
theorem continuous_compactOneParameter (X : R.realKAlgebra) : Continuous (γ X) := by
  apply continuous_induced_rng.2
  have h (t : Multiplicative ℝ) :
      ((γ X t : K) : E) = R.coverExp p (t.toAdd • (X : R.lieAlgebra)) := by
    rw [← R.coverOneParameter_apply p hp]
    exact R.coe_compactOneParameter p hp X t.toAdd
  exact ((R.continuous_coverExp p hp).comp (continuous_toAdd.smul continuous_const)).congr
    fun t => (h t).symm

/-- A compact one-parameter subgroup locally factors as an ordered product
of lifted basis subgroups. The derivatives of the time coordinates at zero
are the basis coordinates of the original direction. -/
theorem exists_coverCompactOneParameter_factorization {d : ℕ}
    (b : Module.Basis (Fin d) ℝ R.realKAlgebra) (X : R.realKAlgebra) :
    ∃ c : ℝ → Fin d → ℝ, c 0 = 0 ∧ HasDerivAt c (b.equivFun X) 0 ∧
      (fun t : ℝ => γ X (Multiplicative.ofAdd t)) =ᶠ[𝓝 0]
        fun t => (List.ofFn fun i => γ (b i) (Multiplicative.ofAdd (c t i))).prod := by
  let e := R.compactLieAlgebraLinearEquiv
  let b' := b.map e
  let h : IsExpLieAlgebra R.compactToUnits.range R.compactLieAlgebra :=
    isExpLieAlgebra_of_isClosed _ R.isClosed_compactToUnits_range
  obtain ⟨S, T, ψ, hS, hT, hS₀, hΦT, hψS, hleft, hright, hψ, hN⟩ :=
    h.exists_prodExp_coord b'
  have hT₀ : (0 : Fin d → ℝ) ∈ T := by
    simpa only [prodExpCoord_zero] using hΦT hS₀
  have hψ₀ : ψ 0 = 0 := by simpa only [prodExpCoord_zero] using hleft 0 hS₀
  have hψd : HasFDerivAt ψ (1 : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) 0 := by
    have hd := ((hψ.contDiffAt (hT.mem_nhds hT₀)).differentiableAt (by simp)).hasFDerivAt
    have hd' : HasFDerivAt ψ (fderiv ℝ ψ 0) (prodExpCoord b' 0) := by
      simpa only [prodExpCoord_zero] using hd
    have hcomp := hd'.comp 0 (hasFDerivAt_prodExpCoord_zero b')
    have heq : id =ᶠ[𝓝 (0 : Fin d → ℝ)] ψ ∘ prodExpCoord b' :=
      Filter.mem_of_superset (hS.mem_nhds hS₀) fun t ht => (hleft t ht).symm
    have hid := hcomp.congr_of_eventuallyEq heq
    apply hd.congr_fderiv
    simpa only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.one_def] using
      hid.fderiv.symm.trans (hasFDerivAt_id (0 : Fin d → ℝ)).fderiv
  let w (t : ℝ) := t • b'.equivFun (e X)
  have hw₀ : w 0 = 0 := zero_smul _ _
  have hwd : HasDerivAt w (b'.equivFun (e X)) 0 := by
    simpa only [w, id_eq, one_smul] using
      (hasDerivAt_id (0 : ℝ)).smul_const (b'.equivFun (e X))
  let c (t : ℝ) := ψ (w t)
  have hc₀ : c 0 = 0 := by
    change ψ (w 0) = 0
    rw [hw₀, hψ₀]
  have hc : HasDerivAt c (b.equivFun X) 0 := by
    have hc' := hψd.comp_hasDerivAt_of_eq 0 hwd hw₀.symm
    simpa [c, comp_def, b'] using hc'
  refine ⟨c, hc₀, hc, ?_⟩
  let l (t : ℝ) : K := γ X (Multiplicative.ofAdd t)
  let r (t : ℝ) : K := (List.ofFn fun i => γ (b i) (Multiplicative.ofAdd (c t i))).prod
  let f : K →* 𝔸 :=
    (Units.coeHom 𝔸).comp (R.toUnits.comp (p.comp (R.coverMaximalCompact p).subtype))
  have hf (Y : R.realKAlgebra) (t : ℝ) :
      f (γ Y (Multiplicative.ofAdd t)) =
        NormedSpace.exp (t • ((Y : R.lieAlgebra) : 𝔸)) := by
    change (R.toUnits (p ((γ Y (Multiplicative.ofAdd t) : K) : E)) : 𝔸) = _
    rw [R.coe_compactOneParameter p hp, R.coverOneParameter_apply p hp, R.project_coverExp p hp]
    exact R.coe_toUnits_exp _
  let y (t : ℝ) : R.compactToUnits.range :=
    ⟨R.compactToUnits ⟨p (l t), (l t).property⟩, ⟨_, rfl⟩⟩
  have hy (t : ℝ) : ((y t : 𝔸ˣ) : 𝔸) = NormedSpace.exp (t • (e X : 𝔸)) := hf X t
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ((y t : 𝔸ˣ) : 𝔸) ∈ h.nhdOne := by
    have hcont : Continuous fun t : ℝ => ((y t : 𝔸ˣ) : 𝔸) :=
      ((contDiff_exp 𝔸 (n := ∞)).continuous.comp (continuous_id.smul continuous_const)).congr
        fun t => (hy t).symm
    apply hcont.continuousAt.eventually_mem
    simpa [hy] using h.isOpen_nhdOne.mem_nhds h.one_mem_nhdOne
  have hlog : ∀ᶠ t : ℝ in 𝓝 0, logCoord b' ((y t : 𝔸ˣ) : 𝔸) = w t := by
    have ht : ∀ᶠ t : ℝ in 𝓝 0, t • (e X : 𝔸) ∈ (expPartialHomeomorph 𝔸).source := by
      apply (continuous_id.smul continuous_const).continuousAt.eventually_mem
      simpa using (expPartialHomeomorph 𝔸).open_source.mem_nhds
        (zero_mem_expPartialHomeomorph_source 𝔸)
    filter_upwards [ht] with t ht
    rw [hy, ← coe_expPartialHomeomorph, logCoord, (expPartialHomeomorph 𝔸).left_inv ht]
    have ht' : t • (e X : 𝔸) ∈ R.compactLieAlgebra :=
      R.compactLieAlgebra.smul_mem t (e X).property
    have hproj' : subspaceProj R.compactLieAlgebra (t • (e X : 𝔸)) = t • e X :=
      Subtype.ext (subspaceProj_of_mem ht')
    rw [hproj']
    change b'.equivFun (t • e X) = w t
    exact map_smul b'.equivFun t (e X)
  have hproj : ∀ᶠ t : ℝ in 𝓝 0, p (r t) = p (l t) := by
    have hwT := hwd.continuousAt.eventually_mem (s := T) (by
      rw [hw₀]
      exact hT.mem_nhds hT₀)
    filter_upwards [hnear, hlog, hwT] with t ht hlogt hwt
    have hyt : logCoord b' ((y t : 𝔸ˣ) : 𝔸) ∈ T := by rwa [hlogt]
    have hprod := h.prodExp_coord_eq b' hright
      (fun z hz => hN (ψ z) (hψS hz)) ht hyt
    rw [hlogt] at hprod
    have hval := congrArg (fun z : R.compactToUnits.range => ((z : 𝔸ˣ) : 𝔸)) hprod
    rw [h.val_prodExp] at hval
    apply R.toUnits_injective
    apply Units.ext
    change f (r t) = f (l t)
    change _ = f (l t) at hval
    rw [← hval]
    simp only [r, map_list_prod, List.map_ofFn, comp_def, hf, prodExpVal, b', Module.Basis.map_apply,
      e, R.coe_compactLieAlgebraLinearEquiv, c]
  have hl₀ : l 0 = 1 := map_one (γ X)
  have hr₀ : r 0 = 1 := by simp [r, hc₀]
  have hlc : ContinuousAt l 0 := ((R.continuous_compactOneParameter p hp X).comp
    continuous_ofAdd).continuousAt
  have hrc : ContinuousAt r 0 := by
    have hcProd : Continuous (fun z : Fin d → ℝ =>
        (List.ofFn fun i => γ (b i) (Multiplicative.ofAdd (z i))).prod) := by
      simpa only [List.map_ofFn, comp_def, id_eq] using
        (continuous_list_prod (f := fun (i : Fin d) (z : Fin d → ℝ) =>
          γ (b i) (Multiplicative.ofAdd (z i)))
          (List.ofFn id) fun i _ => (R.continuous_compactOneParameter p hp (b i)).comp
            (continuous_ofAdd.comp (continuous_apply i)))
    exact hcProd.continuousAt.comp hc.continuousAt
  obtain ⟨U, hU, hUp⟩ := hp.isCoveringMap.isLocalHomeomorph (1 : E)
  have hlU : ∀ᶠ t : ℝ in 𝓝 0, (l t : E) ∈ U.source :=
    (continuous_subtype_val.continuousAt.comp hlc).eventually_mem
      (by simpa only [comp_def, hl₀, Subgroup.coe_one] using U.open_source.mem_nhds hU)
  have hrU : ∀ᶠ t : ℝ in 𝓝 0, (r t : E) ∈ U.source :=
    (continuous_subtype_val.continuousAt.comp hrc).eventually_mem
      (by simpa only [comp_def, hr₀, Subgroup.coe_one] using U.open_source.mem_nhds hU)
  filter_upwards [hproj, hlU, hrU] with t htp hlt hrt
  exact Subtype.ext (U.injOn hlt hrt (by simpa only [← hUp] using htp.symm))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompactSpace (R.coverMaximalCompact p)]

/-- The supremum-norm derivative of compact right translation in an arbitrary
Lie direction is the linear combination of derivatives in basis directions. -/
theorem hasDerivAt_coverCompactRightTranslate_basis {d : ℕ}
    (b : Module.Basis (Fin d) ℝ R.realKAlgebra) (X : R.realKAlgebra)
    (u : C(K, V)) (du : Fin d → C(K, V))
    (hdu : ∀ i k, HasDerivAt (fun t : ℝ => u (k * γ (b i) (Multiplicative.ofAdd t))) (du i k) 0) :
    HasDerivAt (fun t : ℝ => compactRightTranslate (γ X (Multiplicative.ofAdd t)) u)
      (∑ i, b.equivFun X i • du i) 0 := by
  obtain ⟨c, hc₀, hcd, hprod⟩ := R.exists_coverCompactOneParameter_factorization p hp b X
  let g (i : Fin d) (t : ℝ) := γ (b i) (Multiplicative.ofAdd (c t i))
  have hg₀ (i : Fin d) : g i 0 = 1 := by simp [g, hc₀]
  have hgc (i : Fin d) : ContinuousAt (g i) 0 := ((R.continuous_compactOneParameter p hp (b i)).comp
    continuous_ofAdd).continuousAt.comp ((continuous_apply i).continuousAt.comp hcd.continuousAt)
  have hgd (i : Fin d) : HasDerivAt (fun t => compactRightTranslate (g i t) u)
      (b.equivFun X i • du i) 0 := by
    have h := hasDerivAt_compactRightTranslate (γ (b i))
      (R.continuous_compactOneParameter p hp (b i)) u (du i) (hdu i)
    have hi : HasDerivAt (fun t => c t i) (b.equivFun X i) 0 := by
      simpa only [comp_def, ContinuousLinearMap.proj_apply] using
        (hasFDerivAt_apply (𝕜 := ℝ) i (c 0)).comp_hasDerivAt 0 hcd
    exact h.scomp_of_eq 0 hi (by simp [hc₀])
  exact (hasDerivAt_compactRightTranslate_prod g u _ hg₀ hgc hgd).congr_of_eventuallyEq
    (hprod.mono fun _ h => congrArg (fun k => compactRightTranslate k u) h)

end Langlands.RealReductive.RealReductiveGroup
