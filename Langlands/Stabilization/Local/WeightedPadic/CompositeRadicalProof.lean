import Langlands.Stabilization.Local.WeightedPadic.CompositeRadical
import Langlands.Stabilization.Local.WeightedPadic.TwistedStagesProof
import Langlands.Endoscopy.Weighted.RaoTerminalProof
import Langlands.GroupScheme.Rational.ReductiveParabolicContraction
import Langlands.BruhatTits.Unipotent.CocharacterContraction
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Haar measure and scalar normalization in radical coordinates -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj ENNReal NNReal

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}
  {P : SourceLevi X N} {L : SourceLevi X M} {Q : SourceLevi M N}

namespace CompositeRadical

private theorem root_conj (L : SourceLevi X M) (x y : rationalPoints M.G) :
    L.L.chart.root (x * y * x⁻¹) = L.L.chart.root y := by
  have hswap (a b : rationalPoints M.G) : L.L.chart.root (a * b) = L.L.chart.root (b * a) := by
    apply mul_right_cancel₀ (L.L.chart.positive 1).ne'
    rw [StageNormalization.root_mul, StageNormalization.root_mul, mul_comm]
  rw [hswap, inv_mul_cancel_left]

open GroupScheme.Dynamic BruhatTits.DynamicUnipotentContainment in
private theorem root_radical (L : SourceLevi X M) (P : LeviCoordinates M.α N.α) :
    ∀ a ∈ P.chart.U, L.L.chart.root a = L.L.chart.root 1 := by
  obtain ⟨ψ, _, _, hp⟩ := P.exists_invariantCocharacter
  let χ := ψ ≫ P.levi ≫ P.incl
  have h := range_comp_radical_eq_unipotent_of_reductive P.reductive χ P.incl hp
    P.radical P.unipotent.1
  have hu : P.chart.U = unipotentPoints χ := P.range.trans
    (congrArg (fun H : SubgroupFunctor M.G => H.carrier (Over.mk (𝟙 _))) h)
  rw [hu]
  intro a ha
  obtain ⟨t, ht⟩ := exists_unit_tendsto_pow_zero (F := F)
  have hlim := (tendsto_cocharPoint_pow_conj χ t ht ⟨a, ha⟩).comp
    (tendsto_id.prodMk (tendsto_const_nhds (x := (⟨a, ha⟩ : unipotentPoints χ))))
  have hc : Tendsto (fun _ : ℕ => L.L.chart.root a) atTop (𝓝 (L.L.chart.root 1)) := by
    refine ((L.L.chart.smooth.continuous.tendsto 1).comp hlim).congr fun n => ?_
    exact root_conj L (cocharPoint χ t ^ n) a
  exact tendsto_nhds_unique tendsto_const_nhds hc

/-- Move the origin back to the identity after undoing its adjoint action on the radical. -/
private theorem closedProduct (X N : SourceSpace F) (P : LeviCoordinates X.α N.α) :
    IsClosedEmbedding (fun q : rationalPoints N.G × P.chart.U => P.chart.i q.1 * q.2.val) := by
  let e := (Homeomorph.refl (rationalPoints N.G)).prodCongr (P.chart.adU 1).symm.toHomeomorph
  let f := Homeomorph.mulRight (P.chart.j 1)⁻¹
  let g := fun q : rationalPoints N.G × P.chart.U =>
    (rationalTwist X.α).right (P.chart.j q.1) q.2.val
  have h : (fun q : rationalPoints N.G × P.chart.U => P.chart.i q.1 * q.2.val) =
      f ∘ g ∘ e := by
    funext ⟨m, a⟩
    change P.chart.i m * a.val = (rationalTwist X.α).right (P.chart.j m)
      ((P.chart.adU 1).symm a).val * (P.chart.j 1)⁻¹
    have hm := P.chart.left m 1
    change P.chart.j (m * 1) = _ at hm
    rw [mul_one] at hm
    rw [hm, (rationalTwist X.α).commute, (rationalTwist X.α).right_eq_left_ad,
      ← P.chart.restrict, ContinuousMulEquiv.apply_symm_apply]
    change P.chart.i m * a.val = P.chart.i m * (a.val * P.chart.j 1) * (P.chart.j 1)⁻¹
    rw [← mul_assoc, mul_inv_cancel_right]
  rw [h]
  exact f.isClosedEmbedding.comp (P.chart.product.comp e.isClosedEmbedding)

set_option maxHeartbeats 500000 in
private theorem coordinates (hr : RadicalProduct P L Q) :
    ∃ c : (Q.L.chart.U × L.L.chart.U) ≃ₜ P.L.chart.U,
      ∀ v u, (c (v,u)).val = L.L.chart.i v.val * u.val := by
  let f : Q.L.chart.U × L.L.chart.U → P.L.chart.U := fun p =>
    ⟨L.L.chart.i p.1.val * p.2.val, (hr _).mpr
      ⟨_, L.L.chart.levi_conj_mem p.1.val p.2, _, p.1.property,
        (inv_mul_cancel_right _ _).symm⟩⟩
  have hf : IsEmbedding f := by
    apply (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
    have hv : IsEmbedding (fun a : Q.L.chart.U => a.val) := IsEmbedding.subtypeVal
    have hi : IsEmbedding (@id L.L.chart.U) := IsEmbedding.id
    have ht := (closedProduct X M L.L).isEmbedding.comp (hv.prodMap hi)
    have heq : Subtype.val ∘ f =
        (fun q : rationalPoints M.G × L.L.chart.U => L.L.chart.i q.1 * q.2.val) ∘
          Prod.map (fun a : Q.L.chart.U => a.val) (@id L.L.chart.U) := by
      funext x
      rfl
    rw [heq]
    exact ht
  have hs : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := (hr x).mp hx
    refine ⟨(⟨b,hb⟩, L.L.chart.leviConjU b⁻¹ ⟨a, ha⟩), Subtype.ext ?_⟩
    change L.L.chart.i b * (L.L.chart.leviConjU b⁻¹ ⟨a, ha⟩).val = a * L.L.chart.i b
    rw [L.L.chart.leviConjU_inv_val, ← mul_assoc, mul_inv_cancel_left]
  let c := Equiv.ofBijective f ⟨hf.injective, hs⟩
  have hc : Continuous c.symm := hf.continuous_iff.mpr (by
    rw [show f ∘ c.symm = id from funext c.apply_symm_apply]
    exact continuous_id)
  exact ⟨⟨c, hf.continuous, hc⟩, fun _ _ => rfl⟩

variable (c : (Q.L.chart.U × L.L.chart.U) ≃ₜ P.L.chart.U)
    (hc : ∀ v u, (c (v,u)).val = L.L.chart.i v.val * u.val)

include hc in
private theorem equivariant (h : SameComposite P L Q) (n : rationalPoints N.G)
    (v : Q.L.chart.U) (u : L.L.chart.U) :
    P.L.chart.adU n (c (v,u)) = c (Q.L.chart.adU n v, L.L.chart.adU (Q.L.chart.j n) u) := by
  have hact (m x : rationalPoints M.G) :
      (rationalTwist X.α).ad (L.L.chart.j m) (L.L.chart.i x) =
        L.L.chart.i ((rationalTwist M.α).ad m x) := by
    apply ((rationalTwist X.α).left_bijective (L.L.chart.j m)).injective
    change (rationalTwist X.α).left _ _ = (rationalTwist X.α).left _ _
    rw [← TwistedSpace.right_eq_left_ad, ← L.L.chart.left, ← L.L.chart.right,
      TwistedSpace.right_eq_left_ad]
  apply Subtype.ext
  rw [P.L.chart.restrict, hc, hc, h.2, map_mul, Q.L.chart.restrict, L.L.chart.restrict, hact]

include hc in
private theorem left_mul (v : Q.L.chart.U) (u : L.L.chart.U) (x : Q.L.chart.U × L.L.chart.U) :
    c.symm (c (v,u) * c x) = (v * x.1, L.L.chart.leviConjU x.1.val⁻¹ u * x.2) := by
  apply c.injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  rcases x with ⟨a,b⟩
  rw [Subgroup.coe_mul, hc, hc, hc, Subgroup.coe_mul, Subgroup.coe_mul,
    L.L.chart.leviConjU_inv_val, map_mul]
  group

open MeasureTheory.Measure in
set_option maxHeartbeats 600000 in
include hc in
private theorem haar [LocallyCompactSpace Q.L.chart.U] [LocallyCompactSpace L.L.chart.U] :
    ((Q.L.chart.du.prod L.L.chart.du).map c).IsHaarMeasure := by
  let : SecondCountableTopology Q.L.chart.U := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology L.L.chart.U := IsEmbedding.subtypeVal.secondCountableTopology
  let : BorelSpace (Q.L.chart.U × L.L.chart.U) := Prod.borelSpace
  let d := Q.L.chart.du.prod L.L.chart.du
  have he : Measurable c := c.continuous.measurable
  have : IsFiniteMeasureOnCompacts (d.map c) := IsFiniteMeasureOnCompacts.map d c
  have : IsOpenPosMeasure (d.map c) := c.continuous.isOpenPosMeasure_map c.surjective
  change (d.map c).IsHaarMeasure
  refine { map_mul_left_eq_self := fun p => ?_ }
  obtain ⟨⟨v,u⟩, rfl⟩ := c.surjective p
  let g := fun x : Q.L.chart.U × L.L.chart.U => L.L.chart.leviConjU x.1.val⁻¹ u * x.2
  have hg : Continuous g := by
    have hb : Continuous (fun a : Q.L.chart.U => L.L.chart.leviConjU a.val⁻¹ u) := by
      apply continuous_induced_rng.mpr
      change Continuous (fun a : Q.L.chart.U =>
        L.L.chart.i a.val⁻¹ * u.val * (L.L.chart.i a.val⁻¹)⁻¹)
      have hval : Continuous (fun a : Q.L.chart.U => a.val) := continuous_subtype_val
      have hcont := L.L.chart.i.continuous.comp hval.inv
      exact (hcont.mul continuous_const).mul hcont.inv
    exact (hb.comp continuous_fst).mul continuous_snd
  have ht := (measurePreserving_mul_left Q.L.chart.du v).skew_product hg.measurable
    (Eventually.of_forall fun a =>
      (measurePreserving_mul_left L.L.chart.du (L.L.chart.leviConjU a.val⁻¹ u)).map_eq)
  have hm : Measurable (fun q : P.L.chart.U => c (v,u) * q) :=
    (continuous_const.mul continuous_id).measurable
  have hcomp : (fun q : P.L.chart.U => c (v,u) * q) ∘ c =
      c ∘ (fun x => (v * x.1, g x)) := by
    funext x
    exact (c.symm_apply_eq.mp (left_mul c hc v u x))
  rw [Measure.map_map hm he, hcomp, ← Measure.map_map he ht.measurable, ht.map_eq]

set_option maxHeartbeats 600000 in
include hc in
private theorem root_product (h : SameComposite P L Q) (n : rationalPoints N.G) :
    P.L.chart.root n = L.L.chart.root (Q.L.chart.j n) * Q.L.chart.root n := by
  let : LocallyCompactSpace P.L.chart.U := P.L.chart.closed.locallyCompactSpace
  let : LocallyCompactSpace Q.L.chart.U := Q.L.chart.closed.locallyCompactSpace
  let : LocallyCompactSpace L.L.chart.U := L.L.chart.closed.locallyCompactSpace
  let : SecondCountableTopology P.L.chart.U := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology Q.L.chart.U := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology L.L.chart.U := IsEmbedding.subtypeVal.secondCountableTopology
  let : BorelSpace (Q.L.chart.U × L.L.chart.U) := Prod.borelSpace
  let δ := (Q.L.chart.du.prod L.L.chart.du).map c
  have : δ.IsHaarMeasure := haar c hc
  have he : Measurable c := c.continuous.measurable
  have hp : Measurable (⇑(P.L.chart.adU n)) := (P.L.chart.adU n).continuous.measurable
  have hq : Measurable (⇑(Q.L.chart.adU n)) := (Q.L.chart.adU n).continuous.measurable
  have hl : Measurable (⇑(L.L.chart.adU (Q.L.chart.j n))) :=
    (L.L.chart.adU _).continuous.measurable
  have ha : P.L.chart.adU n ∘ c =
      c ∘ Prod.map (Q.L.chart.adU n) (L.L.chart.adU (Q.L.chart.j n)) :=
    funext fun x => equivariant c hc h n x.1 x.2
  apply (sq_eq_sq₀ zero_le zero_le).mp
  apply ParabolicChart.scale_unique δ
  rw [ENNReal.coe_pow, ← ParabolicChart.change_haar P.L.chart.du δ hp (P.L.chart.modulus n)]
  unfold δ
  rw [Measure.map_map hp he, ha, ← Measure.map_map he (hq.prodMap hl),
    ← Measure.map_prod_map _ _ hq hl, Q.L.chart.modulus, L.L.chart.modulus,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    Measure.map_smul _ he.aemeasurable, mul_comm (L.L.chart.root _), mul_pow, ENNReal.coe_mul,
    ENNReal.mul_inv (Or.inr ENNReal.coe_ne_top) (Or.inl ENNReal.coe_ne_top),
    ENNReal.coe_pow, ENNReal.coe_pow]

end CompositeRadical

open CompositeRadical in
theorem compositeRadical : CompositeRadicalStatement := by
  intro F _ _ _ _ X M N P L Q h hr
  let : LocallyCompactSpace Q.L.chart.U := Q.L.chart.closed.locallyCompactSpace
  let : LocallyCompactSpace L.L.chart.U := L.L.chart.closed.locallyCompactSpace
  obtain ⟨c,hc⟩ := coordinates hr
  exact ⟨⟨c,hc,haar c hc,equivariant c hc h⟩, fun u => root_radical L Q.L _ u.property,
    root_product c hc h⟩

end Langlands.Stabilization.Local.WeightedPadic
