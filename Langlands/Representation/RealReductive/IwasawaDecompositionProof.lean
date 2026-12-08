import Langlands.Representation.RealReductive.IwasawaProduct

/-! # The Iwasawa decomposition with its exponential charts -/

set_option autoImplicit false

noncomputable section

open Filter
open scoped ContDiff Manifold Topology

universe u v

namespace Langlands.RealReductive

open Langlands.LinearLieGroup

namespace RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

set_option maxHeartbeats 600000 in
private def iwasawaDiffeomorph {a : LieSubalgebra ℝ R.lieAlgebra}
    (ha : R.IsMaximalAbelianSubspace a) (H : a) (hreg : R.IsRestrictedRegular a H) :
    let n := R.iwasawaNilpotentSpace (H : R.lieAlgebra)
    letI := R.expChartedSpace
    letI := R.compactChartedSpace
    Diffeomorph (𝓘(ℝ, a).prod (𝓘(ℝ, n).prod 𝓘(ℝ, R.compactLieAlgebra)))
      𝓘(ℝ, R.lieAlgebra) (a × n × R.maximalCompact) G ∞ := by
  let n := R.iwasawaNilpotentSpace (H : R.lieAlgebra)
  let := R.expChartedSpace
  let := R.compactChartedSpace
  let := R.rangeChartedSpace
  let I := 𝓘(ℝ, R.lieAlgebra)
  let J := 𝓘(ℝ, R.compactLieAlgebra)
  let M := 𝓘(ℝ, a).prod (𝓘(ℝ, n).prod J)
  let B := 𝓘(ℝ, 𝔸)
  let D := a × n × R.maximalCompact
  let valG : G → 𝔸 := fun g => (R.toUnits g : 𝔸)
  obtain ⟨hG, hGsymm⟩ := R.contMDiff_rangeEquiv_and_symm ∞
  have hvalG : ContMDiff I B ∞ valG := (R.isExpLieAlgebra.contMDiff_val ∞).comp hG
  let Φ := (cartanDecomposition 𝔸 G R).2.choose
  have hΦ : ⇑Φ = R.cartanMap := (cartanDecomposition 𝔸 G R).2.choose_spec
  have hΦk (k : R.maximalCompact) : Φ (k, (0 : R.pSpace)) = (k : G) := by
    rw [hΦ, cartanMap_apply]
    change (k : G) * R.exp 0 = (k : G)
    rw [R.exp_zero, mul_one]
  have hKsub : ContMDiff J I ∞ (fun k : R.maximalCompact => (k : G)) := by
    have hzero : ContMDiff J 𝓘(ℝ, R.pSpace) ∞ (fun _ : R.maximalCompact => (0 : R.pSpace)) :=
      contMDiff_const
    have h := Φ.contMDiff.comp (contMDiff_id.prodMk hzero)
    change ContMDiff J I ∞ (fun k : R.maximalCompact => Φ (k, 0)) at h
    simpa only [hΦk] using h
  let e := Equiv.ofBijective (R.iwasawaMap a H) (R.bijective_iwasawaMap ha H hreg)
  refine ⟨e, ?_, ?_⟩
  · change ContMDiff M I ∞ (R.iwasawaMap a H)
    let : LieGroup I ∞ G := R.lieGroup ∞
    have hExp : ContMDiff I I ∞ R.exp :=
      hGsymm.comp R.isExpLieAlgebra.contMDiff_expG
    have hA : ContMDiff M I ∞ (fun x : D => R.exp (x.1 : R.lieAlgebra)) :=
      hExp.comp (a.toSubmodule.subtypeL.contDiff.contMDiff.comp contMDiff_fst)
    have hN : ContMDiff M I ∞ (fun x : D => R.exp (x.2.1 : R.lieAlgebra)) :=
      hExp.comp (n.subtypeL.contDiff.contMDiff.comp (contMDiff_fst.comp contMDiff_snd))
    have hK : ContMDiff M I ∞ (fun x : D => (x.2.2 : G)) :=
      hKsub.comp (contMDiff_snd.comp contMDiff_snd)
    exact (hA.mul hN).mul hK
  · let Acoord : G → a := fun g => (e.symm g).1
    let Ncoord : G → n := fun g => (e.symm g).2.1
    let Kcoord : G → R.maximalCompact := fun g => (e.symm g).2.2
    let Agroup : G → G := fun g => R.exp (Acoord g : R.lieAlgebra)
    let uA : G → 𝔸ˣ := R.toUnits ∘ Agroup
    let uN : G → 𝔸ˣ := fun g => R.toUnits (R.exp (Ncoord g : R.lieAlgebra))
    let uAN : G → 𝔸ˣ := fun g => uA g * uN g
    let uK : G → 𝔸ˣ := R.compactToUnits ∘ Kcoord
    let S := R.iwasawaAN ha H
    let K := R.compactToUnits.range
    have haMem (g : G) : uA g ∈ R.iwasawaA ha := by
      simpa only [uA, Function.comp_apply, Agroup, R.toUnits_exp] using
        R.expUnit_mem_iwasawaA ha (Acoord g)
    have hnMem (g : G) : uN g ∈ R.iwasawaN H := by
      simpa only [uN, R.toUnits_exp] using R.expUnit_mem_iwasawaN ha H (Ncoord g)
    have hsMem (g : G) : uAN g ∈ S :=
      S.mul_mem ((show R.iwasawaA ha ≤ S from le_sup_left) (haMem g))
        ((show R.iwasawaN H ≤ S from le_sup_right) (hnMem g))
    have hkMem (g : G) : uK g ∈ K := ⟨Kcoord g, rfl⟩
    have hprod (g : G) : uAN g * uK g = R.toUnits g := by
      have he : R.iwasawaMap a H (e.symm g) = g := e.apply_symm_apply g
      simpa only [iwasawaMap, map_mul, uAN, uA, uN, uK, Agroup, Acoord, Ncoord, Kcoord,
        Function.comp_apply, R.compactToUnits_apply] using congrArg R.toUnits he
    have hsections (g₀ : G) : ContMDiffAt I B ∞ (fun g => (uAN g : 𝔸)) g₀ ∧
        ContMDiffAt I B ∞ (fun g => (uK g : 𝔸)) g₀ := by
      obtain ⟨U, σ, τ, hU, h₀, hσ, hτ, hsec⟩ := exists_local_mul_sections R.isClosed_range
        (R.isClosed_iwasawaAN ha H) R.isClosed_compactToUnits_range (R.iwasawaAN_le_range ha H)
        R.compactToUnits_range_le (fun _ hg => R.exists_iwasawaAN_mul_compact ha H hreg hg)
        (g₀ := R.toUnits g₀) ⟨g₀, rfl⟩
      have heq : ∀ᶠ g in 𝓝 g₀,
          (uAN g : 𝔸) = σ (valG g) ∧ (uK g : 𝔸) = τ (valG g) := by
        filter_upwards [(hU.preimage hvalG.continuous).mem_nhds h₀] with g hg
        obtain ⟨s, hs, k, hk, hsσ, hkτ, hsk⟩ := hsec (R.toUnits g) ⟨g, rfl⟩ hg
        have he : ((⟨uAN g, hsMem g⟩, ⟨uK g, hkMem g⟩) : S × K) = (⟨s, hs⟩, ⟨k, hk⟩) :=
          Subgroup.mul_injective_of_disjoint (R.disjoint_iwasawaAN_compact ha H)
            ((hprod g).trans hsk.symm)
        exact ⟨(congrArg (fun z : S × K => ((z.1 : 𝔸ˣ) : 𝔸)) he).trans hsσ,
          (congrArg (fun z : S × K => ((z.2 : 𝔸ˣ) : 𝔸)) he).trans hkτ⟩
      have h₀' : valG g₀ ∈ U := h₀
      have hσ' := (hσ.contDiffAt (hU.mem_nhds h₀')).comp_contMDiffAt (f := valG) (hvalG g₀)
      have hτ' := (hτ.contDiffAt (hU.mem_nhds h₀')).comp_contMDiffAt (f := valG) (hvalG g₀)
      exact ⟨hσ'.congr_of_eventuallyEq (heq.mono fun _ h => h.1),
        hτ'.congr_of_eventuallyEq (heq.mono fun _ h => h.2)⟩
    have hsVal : ContMDiff I B ∞ (fun g => (uAN g : 𝔸)) := fun g => (hsections g).1
    obtain ⟨P, hP, hW⟩ := R.exists_iwasawa_projection ha H
    have haVal : ContMDiff I B ∞ (fun g => (uA g : 𝔸)) := by
      have he : (fun g => P (uAN g : 𝔸)) = (fun g => (uA g : 𝔸)) :=
        funext fun g => R.iwasawa_projection_mul ha H P hP hW (haMem g) (hnMem g)
      rw [← he]
      exact P.toContinuousLinearMap.contDiff.comp_contMDiff hsVal
    have hAcont : Continuous Agroup :=
      (Units.isOpenEmbedding_val.isEmbedding.comp R.isEmbedding).continuous_iff.mpr haVal.continuous
    let projLie := subspaceProj R.lieAlgebra.toSubmodule
    let toA : R.lieAlgebra →L[ℝ] a :=
      (a.toSubmodule.projectionOnto _ a.toSubmodule.exists_isCompl.choose_spec).toContinuousLinearMap
    let projA := toA.comp projLie
    have hprojA (X : a) : projA ((X : R.lieAlgebra) : 𝔸) = X := by
      change toA (subspaceProj R.lieAlgebra.toSubmodule ((X : R.lieAlgebra) : 𝔸)) = X
      rw [subspaceProj_coe]
      exact Submodule.projectionOnto_apply_left _ (X : a.toSubmodule)
    have hAcoord : ContMDiff I 𝓘(ℝ, a) ∞ Acoord := by
      intro g
      obtain ⟨f, hf, he⟩ := R.exists_logGram_extension (Agroup g)
      have hF := ((2 : ℝ)⁻¹ • projA).contDiff.contDiffAt.comp _ hf
      refine (hF.comp_contMDiffAt (f := fun y : G => (uA y : 𝔸)) (haVal g)).congr_of_eventuallyEq ?_
      filter_upwards [(hAcont.tendsto g).eventually he] with y hy
      change Acoord y = (2 : ℝ)⁻¹ • projA (f (R.toUnits (Agroup y) : 𝔸))
      rw [hy, show Agroup y = R.exp (Acoord y : R.lieAlgebra) from rfl,
        R.logGram_exp_iwasawaA ha, map_smul, hprojA, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    let incA := R.lieAlgebra.toSubmodule.subtypeL.comp a.toSubmodule.subtypeL
    have hnVal : ContMDiff I B ∞ (fun g => (uN g : 𝔸)) := by
      have he : (fun g => NormedSpace.exp (-incA (Acoord g)) * (uAN g : 𝔸)) =
          (fun g => (uN g : 𝔸)) := by
        funext g
        have hu : (uA g)⁻¹ * uAN g = uN g := inv_mul_cancel_left _ _
        calc
          _ = (((uA g)⁻¹ * uAN g : 𝔸ˣ) : 𝔸) := by
            rw [Units.val_mul]
            change _ = (((R.toUnits (R.exp (Acoord g : R.lieAlgebra)))⁻¹ : 𝔸ˣ) : 𝔸) * (uAN g : 𝔸)
            rw [R.toUnits_exp, coe_expUnit_inv]
            rfl
          _ = _ := congrArg Units.val hu
      rw [← he]
      have hneg : ContDiff ℝ ∞ (fun X : a => NormedSpace.exp (-incA X)) :=
        (contDiff_exp 𝔸).comp incA.contDiff.neg
      exact contDiff_mul.comp_contMDiff ((hneg.comp_contMDiff hAcoord).prodMk_space hsVal)
    let toN : R.lieAlgebra →L[ℝ] n :=
      (n.projectionOnto _ n.exists_isCompl.choose_spec).toContinuousLinearMap
    let projN := toN.comp projLie
    have hNcoord : ContMDiff I 𝓘(ℝ, n) ∞ Ncoord := by
      intro g
      obtain ⟨U, f, hU, hg, hf, he⟩ := R.exists_iwasawaN_log_extension ha H (hnMem g)
      have hF := projN.contDiff.contDiffAt.comp _ (hf.contDiffAt (hU.mem_nhds hg))
      refine (hF.comp_contMDiffAt (f := fun y : G => (uN y : 𝔸)) (hnVal g)).congr_of_eventuallyEq ?_
      filter_upwards [(hU.preimage hnVal.continuous).mem_nhds hg] with y hy
      obtain ⟨hfy, heq⟩ := he (uN y) (hnMem y) hy
      have hu : expUnit 𝔸 ((Ncoord y : R.lieAlgebra) : 𝔸) = uN y := (R.toUnits_exp _).symm
      have hz := (R.bijOn_expUnit_iwasawaN ha H).injOn
        ⟨(Ncoord y : R.lieAlgebra), (Ncoord y).property, rfl⟩ hfy (hu.trans heq.symm)
      change Ncoord y = toN (subspaceProj R.lieAlgebra.toSubmodule (f (uN y : 𝔸)))
      rw [← hz]
      change Ncoord y = toN (subspaceProj R.lieAlgebra.toSubmodule
        ((Ncoord y : R.lieAlgebra) : 𝔸))
      rw [subspaceProj_coe]
      exact (Submodule.projectionOnto_apply_left _ (Ncoord y)).symm
    have hKg : ContMDiff I I ∞ (fun g => (Kcoord g : G)) := by
      have hkRange : ContMDiff I I ∞ (fun g => R.rangeEquiv (Kcoord g : G)) := by
        intro g
        exact R.isExpLieAlgebra.contMDiffAt_of_val ((hsections g).2)
      have h := hGsymm.comp hkRange
      change ContMDiff I I ∞ (fun g => R.rangeEquiv.symm (R.rangeEquiv (Kcoord g : G))) at h
      simpa only [R.rangeEquiv.symm_apply_apply] using h
    have hKcoord : ContMDiff I J ∞ Kcoord := by
      have h := contMDiff_fst.comp (Φ.symm.contMDiff.comp hKg)
      change ContMDiff I J ∞ (fun g => (Φ.symm (Kcoord g : G)).1) at h
      have hback (k : R.maximalCompact) : (Φ.symm (k : G)).1 = k := by
        rw [← hΦk k, Φ.symm_apply_apply]
      simpa only [hback] using h
    exact hAcoord.prodMk (hNcoord.prodMk hKcoord)

end RealReductiveGroup

/-- Iwasawa multiplication is a homeomorphism and a smooth diffeomorphism in the specified charts
(Wallach 1988, §§2.1.6–2.1.7 and Theorem 2.1.8(2)). -/
theorem iwasawaDecomposition : IwasawaDecompositionStatement.{u,v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R a ha H hreg
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  let := R.compactChartedSpace
  exact ⟨⟨(R.iwasawaDiffeomorph ha H hreg).toHomeomorph, rfl⟩,
    ⟨R.iwasawaDiffeomorph ha H hreg, rfl⟩⟩

end Langlands.RealReductive
