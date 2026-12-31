import Langlands.Stabilization.Local.WeightedPadic.FaceEvaluation
import Langlands.Stabilization.Local.WeightedPadic.PointwiseTraceProof
import Langlands.Stabilization.Local.WeightedPadic.StageCompressionProof
import Langlands.Stabilization.Local.WeightedPadic.IntertwiningHeight
import Langlands.Stabilization.Local.WeightedPadic.RationalHeightsProof
import Langlands.Stabilization.Local.WeightedPadic.InducedTempered
import Langlands.Representation.Exponents.NormalizedExponentAnalyticTemperedProof

/-! # Factoring compact evaluation through fixed sections of the inner induction -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u w

open private Langlands.Stabilization.Local.WeightedPadic.StageNormalization.unpack_mem from
  Langlands.Stabilization.Local.WeightedPadic.TwistedStagesProof
open private Langlands.Stabilization.Local.WeightedPadic.StageNormalization.at_levi from
  Langlands.Stabilization.Local.WeightedPadic.TwistedStagesProof
open private Langlands.Stabilization.Local.WeightedPadic.StageCompression.mem_range from
  Langlands.Stabilization.Local.WeightedPadic.StageCompressionProof

namespace FaceEvaluation

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}
  {L : SourceLevi X M} {P : SourceLevi X N} {Q : SourceLevi M N}
  {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
  {e : Weighted.HeightImage M.α ≃+ Λ} {d : Weighted.HeightImage N.α ≃+ Γ}
  {τ : TemperedOmega.{u} N} {π : TemperedOmega.{u} M}
  {K : OpenSubgroup (rationalPoints X.G)} {K' : OpenSubgroup (rationalPoints M.G)}
  {H V : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {i : H →ₗ[ℂ] sections P d τ 0} {j : V →ₗ[ℂ] sections Q d τ 0}

private theorem inner_level (L : SourceLevi X M) (K : OpenSubgroup (rationalPoints X.G)) :
    ∃ J : OpenSubgroup (rationalPoints M.G), ∀ y ∈ J, L.L.chart.root y = L.L.chart.root 1 ∧
      ∀ k : L.L.chart.K, k.val⁻¹ * L.L.chart.i y * k.val ∈ K := by
  let S := {z : rationalPoints X.G × rationalPoints M.G |
    z.1⁻¹ * L.L.chart.i z.2 * z.1 ∈ K}
  have ho : IsOpen S := K.isOpen.preimage
    ((continuous_fst.inv.mul (L.L.chart.i.continuous.comp continuous_snd)).mul continuous_fst)
  have hs : (L.L.chart.K : Set _) ×ˢ ({1} : Set (rationalPoints M.G)) ⊆ S := by
    rintro ⟨k, y⟩ ⟨_, hy⟩
    change y = 1 at hy
    change k⁻¹ * L.L.chart.i y * k ∈ K
    rw [hy, map_one, mul_one, inv_mul_cancel]
    exact K.one_mem
  obtain ⟨U,W,_,hw,hU,hW,hu⟩ := generalized_tube_lemma L.L.chart.compact isCompact_singleton ho hs
  have hn := Filter.inter_mem (hw.mem_nhds (hW rfl)) (L.L.chart.smooth.eventually_eq 1)
  obtain ⟨J, -, hJ⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig
    (rationalPoints M.G)).mp Langlands.Topology.isLocallyProfinite_of_mathlib).2 _ hn
  exact ⟨J, fun y hy => ⟨(hJ hy).2, fun k => hu (a := (k.val, y)) ⟨hU k.property, (hJ hy).1⟩⟩⟩

private theorem factor_zero (L : SourceLevi X M) (e : Weighted.HeightImage M.α ≃+ Λ)
    (y : rationalPoints M.G) : inducingFactor L e 0 y =
      (L.L.chart.root y : ℂ) / (L.L.chart.root 1 : ℂ) := by
  have hz (x : Λ) : phase x 0 = 1 := by
    change phase x (QuotientAddGroup.mk (0 : E →ₗ[ℝ] ℝ)) = 1
    rw [phase_mk, LinearMap.zero_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  rw [inducingFactor, hz, mul_one]

set_option maxHeartbeats 900000 in
private theorem maps (hc : SameComposite P L Q) (hr : RadicalProduct P L Q)
    (hn : StageNormalization P L Q e d 0 0 0)
    (hk : ∀ y ∈ K', L.L.chart.root y = L.L.chart.root 1 ∧
      ∀ k : L.L.chart.K, k.val⁻¹ * L.L.chart.i y * k.val ∈ K)
    (hi : FixedBlock P d τ K i) (hj : FixedBlock Q d τ K' j) :
    ∃ q, FaceEvaluation L i j q := by
  let p (k : L.L.chart.K) : H →ₗ[ℂ] sections Q d τ 0 :=
    { toFun := fun x => ⟨_, Langlands.Stabilization.Local.WeightedPadic.StageNormalization.unpack_mem
        hc hr hn (i x) k.val⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        funext m
        rw [map_add]
        exact smul_add _ _ _
      map_smul' := by
        intro c x
        apply Subtype.ext
        funext m
        rw [map_smul]
        exact smul_comm _ _ _ }
  have hp (k : L.L.chart.K) (x : H) : p k x ∈ LinearMap.range j := by
    rw [hj.2]
    intro y t
    obtain ⟨ht, ht'⟩ := hk t.val t.property
    let a : K := ⟨_, ht' k⟩
    have ha : L.L.chart.i (y * t.val) * k.val = L.L.chart.i y * k.val * a.val := by
      change _ = _ * (k.val⁻¹ * L.L.chart.i t.val * k.val)
      rw [map_mul, mul_assoc, mul_assoc (L.L.chart.i y), ← mul_assoc k.val,
        mul_inv_cancel_left]
    have hf : inducingFactor L e 0 t.val = 1 := by
      rw [factor_zero L e, ht, ← factor_zero L e, hn.one]
    change (inducingFactor L e 0 (y * t.val))⁻¹ • (i x).val (L.L.chart.i (y * t.val) * k.val) =
      (inducingFactor L e 0 y)⁻¹ • (i x).val (L.L.chart.i y * k.val)
    rw [ha, (hi.2 (i x)).mp ⟨x, rfl⟩ _ a, hn.mul, hf, mul_one]
  refine ⟨fun k => j.leftInverse.comp (p k), ?_⟩
  intro k x y
  have he : j (j.leftInverse (p k x)) = p k x := by
    obtain ⟨v, hv⟩ := hp k x
    rw [← hv, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hj.1)]
  rw [LinearMap.comp_apply, he, ← factor_zero L e]
  rfl

private theorem pull_fixed [CharZero F] {s : RealTorus Γ} (hi : FixedBlock P d τ K i)
    (hK : K.toSubgroup ≤ P.L.chart.K) (hΓ : FullLattice Γ) (hX : AdmissibleCharacter X)
    {R₁ I₁ R₂ I₂} (hR₁ : SameRestriction L e π R₁) (hI₁ : Induces L e π R₁ I₁)
    (hR₂ : SameRestriction P d τ R₂) (hI₂ : Induces P d τ R₂ I₂)
    (J : sections L e π 0 ≃ₗ[ℂ] sections P d τ 0)
    (ht : ∀ g f, J (I₁.ρ 0 g f) = I₂.ρ s g (J f)) :
    FixedBlock L e π K (J.symm.toLinearMap.comp i) := by
  refine ⟨J.symm.injective.comp hi.1, ?_⟩
  intro f
  have hm : f ∈ LinearMap.range (J.symm.toLinearMap.comp i) ↔ J f ∈ LinearMap.range i := by
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, (J.apply_symm_apply _).symm⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, (congrArg J.symm hx).trans (J.symm_apply_apply f)⟩
  rw [hm, Langlands.Stabilization.Local.WeightedPadic.StageCompression.mem_range
    hi hK hΓ hX hR₂ hI₂ s]
  have hz (g : sections L e π 0) : R₁ 0 g = g := StandardChart.extK L e π (hR₁ 0 g)
  have ha (n : K) (x) : (I₁.ρ 0 n.val f).val x = f.val (x * n.val) := by
    simpa only [hz] using hI₁.1 0 n.val f x
  simp only [← ht, J.injective.eq_iff]
  constructor
  · intro h x n
    rw [← ha, h]
  · intro h n
    exact Subtype.ext (funext fun x => (ha n x).trans (h x n))

set_option maxHeartbeats 1100000 in
private theorem compact_values {s : RealTorus Γ} (m : InnerModel Q d τ s π)
    (hn : StageNormalization P L Q e d 0 s s) (hK : P.L.chart.K = L.L.chart.K)
    (hM : ∀ y ∈ Q.L.chart.K, L.L.chart.i y ∈ L.L.chart.K)
    {R₁ R₂} (hR₁ : SameRestriction L e π R₁) (hR₂ : SameRestriction P d τ R₂)
    (J : sections L e π 0 ≃ₗ[ℂ] sections P d τ 0)
    (hJ : ∀ f x, (R₂ s (J f)).val x = (m.T ((R₁ 0 f).val x)).val 1)
    {q} (hq : FaceEvaluation L i j q) (k : L.L.chart.K) (x : H)
    (y : rationalPoints M.G) (hy : y ∈ Q.L.chart.K) :
    (m.T ((J.symm (i x)).val k.val)).val y = (j (q k x)).val y := by
  have hk : L.L.chart.i y * k.val ∈ L.L.chart.K := L.L.chart.K.mul_mem (hM y hy) k.property
  have he := hJ (J.symm (i x)) (L.L.chart.i y * k.val)
  rw [J.apply_symm_apply, hR₂ s _ _ (hK.symm ▸ hk), hR₁ 0 _ _ hk,
    Langlands.Stabilization.Local.WeightedPadic.StageNormalization.at_levi m, one_mul] at he
  rw [hq, ← factor_zero L e, he, inv_smul_smul₀ (hn.nonzero _)]
end FaceEvaluation

open FaceEvaluation

set_option maxHeartbeats 2400000 in
/-- Evaluation at compact translates gives the trace identity for the inner fixed space. -/
theorem faceEvaluation : FaceEvaluationStatement.{u,w} := by
  intro F _ _ _ _ _ X M N L f
  obtain ⟨J, hJ⟩ := pointwiseTrace.{u} L f
  obtain ⟨hΛ, ⟨e⟩⟩ := (rationalHeights.{0,0} L).1.2.2
  refine ⟨J, fun K => ?_⟩
  obtain ⟨J', hJ'⟩ := inner_level L K
  refine ⟨J', ?_⟩
  intro K' hk P Q D _ _ Γ d τ hc hr H V _ _ _ _ _ _ i j hi hj
  obtain ⟨hu, hp⟩ := (compositeRadical hc hr).2
  have hn := StageNormalization.of_roots e d 0 hu hp
  obtain ⟨q, hq⟩ := maps hc hr hn (fun y hy => hJ' y (hk hy)) hi hj
  refine ⟨q, hq, ?_⟩
  intro hK hKP hKL hKM hΓ hX hM s g hg U W hU hW T T' ht
  obtain ⟨r, hind⟩ := twistedInduction.{u,w,0} Q d τ hM hΓ
  obtain ⟨R, hR⟩ := r.exists
  obtain ⟨I, hI⟩ := (hind _ hR).1.exists
  have ha := ((hind _ hR).2 I hI)
  obtain ⟨hl, hform, htemp⟩ := inducedTemperedConstituents Q d τ R I hM hI s
    normalizedExponentAnalyticTempered
  let π : TemperedOmega.{u} M :=
    ⟨SmoothRep.of (I.ρ s) (I.admissible s).1, I.admissible s, hl,
      LinearEquiv.ofBijective (I.origin s) (ha.1 s), ha.2.1 s, hform, htemp⟩
  let m : InnerModel Q d τ s π :=
    { T := R s
      translate := fun y v z => hI.1 s y v z
      twisted := by
        intro v
        have he := hI.2 s (Q.L.chart.j 1) v 1 1 1 (by
          rw [one_mul, (rationalTwist M.α).right_one])
        simpa only [map_one, Units.val_one, one_mul, Module.End.one_apply, twistedFactor] using! he }
  obtain ⟨r₁, a₁⟩ := twistedInduction.{u,0,0} L e π hX hΛ
  obtain ⟨R₁, hR₁⟩ := r₁.exists
  obtain ⟨I₁, hI₁⟩ := (a₁ _ hR₁).1.exists
  obtain ⟨r₂, a₂⟩ := twistedInduction.{u,w,0} P d τ hX hΓ
  obtain ⟨R₂, hR₂⟩ := r₂.exists
  obtain ⟨I₂, hI₂⟩ := (a₂ _ hR₂).1.exists
  have hn' := StageNormalization.of_roots e d s hu hp
  obtain ⟨A, he, hρ, -, hf⟩ := twistedStages m hc hr hn' R₁ I₁ R₂ I₂ hI₁ hI₂
  let i' := A.symm.toLinearMap.comp i
  let U' := U.comp A.toLinearMap
  have hi' : FixedBlock L e π K i' := pull_fixed hi hKP hΓ hX hR₁ hI₁ hR₂ hI₂ A hρ
  have hU' : (I₁.integrated X.D.dg 0 f).val = i'.comp U' := by
    apply LinearMap.ext
    intro x
    have h := DFunLike.congr_fun (hf f) (A x)
    rw [hU R₂ I₂ hR₂ hI₂] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, A.symm_apply_apply] at h
    exact A.eq_symm_apply.mpr h.symm
  have he' (k : L.L.chart.K) (x : H) : (i' x).val k.val = j (q k x) := by
    apply StandardChart.extK Q d τ
    intro y hy
    exact (hR s _ y hy).symm.trans (compact_values m hn' hKL hKM hR₁ hR₂ A he hq k x y hy)
  have htr := hJ K hK e π R₁ I₁ hΛ hX hR₁ hI₁ g hg i' U' j W hi' hU' hj.1
    (hW R I hR hI) T T' q he' ht
  have hcomp : U'.comp i' = U.comp i := by
    apply LinearMap.ext
    intro x
    change U (A (A.symm (i x))) = U (i x)
    rw [A.apply_symm_apply]
  rwa [hcomp] at htr

end Langlands.Stabilization.Local.WeightedPadic
