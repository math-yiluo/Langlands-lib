import Langlands.Covering.KazhdanPatterson.KPOutsideScalarMultiplicityStatement

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula
open Langlands.Analysis Langlands.Global.RestrictionSplitCentre _root_.MeasureTheory

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable (K : Type) [Field K] [NumberField K] (n : ℕ)
set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)
open Filter
local notation "A" => AdelicGroupPoints K GLₙ
local notation "μ" => canonicalMeasure K GLₙ
local notation "L₂" => Lp ℂ 2 μ
local notation "X" => CanonicalQuotient K GLₙ
local notation "Γ" => canonicalRationalSubgroup K GLₙ
variable (hG : IsConnectedReductive GLₙ)
local notation "R" => canonicalL2RightAction K GLₙ centralSplitTorusCharacter hG
local instance : DecidableEq (Place K) := Classical.decEq _

/-- A closed condition containing the rational points and preserved by outside
right translations holds everywhere. -/
theorem kpOutside_closed (s : Finset (Place K)) (P : A → Prop) (hc : IsClosed {g | P g})
    (hr : ∀ q : RationalGroupPoints K GLₙ, P (rational K GLₙ q))
    (hout : ∀ i : Place K, i ∉ s → ∀ a : PlaceGroupPoints K GLₙ i, ∀ x : A, P x →
      P (x * ofPlace K GLₙ i a)) (g : A) : P g := by
  refine hc.mem_of_tendsto (tendsto_truncate K GLₙ g) ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  refine kpMixedApproximation K n t P hc ?_ g
  intro q
  let x := rational K GLₙ q
  let z := x⁻¹ * truncate K GLₙ t x
  have hz (i : Place K) (hi : i ∈ s) : atPlace K GLₙ i z = 1 := by
    simp [z, ht hi]
  have h (u : Finset (Place K)) : ∀ y : A, P y → P (y * truncate K GLₙ u z) := by
    induction u using Finset.induction_on with
    | empty => simpa only [truncate_empty, mul_one] using fun (y : A) (hy : P y) => hy
    | @insert i u hi ih =>
      intro y hy
      rw [truncate_insert K GLₙ u z i hi, ← mul_assoc]
      apply ih
      by_cases his : i ∈ s
      · rwa [hz i his, map_one, mul_one]
      exact hout i his _ y hy
  have hlim : P (x * z) := hc.mem_of_tendsto ((tendsto_truncate K GLₙ z).const_mul x)
    (.of_forall fun u => h u x (hr q))
  rwa [show x * z = truncate K GLₙ t x from mul_inv_cancel_left _ _] at hlim

private theorem scalar_representative (w : L₂) (f : C(A, ℂ))
    (hi : ∀ c ∈ Γ, ∀ x : A, f (c * x) = f x) (hw : w =ᵐ[μ] fun q => f q.out)
    (g : A) (c : ℂ) (he : R g w = c • w) (x : A) : f (x * g) = c * f x := by
  have ht : (R g w : X → ℂ) =ᵐ[μ] fun q => f (q.out * g) :=
    canonicalL2RightAction_ae_eq hG hi g hw
  rw [he] at ht
  have hf : (fun x => f (x * g)) = fun x => c * f x := eq_of_ae_eq_out hG
    (f.continuous.comp (continuous_id.mul continuous_const)) (continuous_const.mul f.continuous)
    (fun a ha x => by rw [mul_assoc, hi a ha]) (fun a ha x => by rw [hi a ha])
    (ht.symm.trans ((Lp.coeFn_smul c w).trans (hw.const_smul c)))
  exact congrFun hf x

private theorem nonzero_representative (V : Submodule ℂ L₂)
    (hV : IsIrreducibleSubrepresentation R V) :
    ∃ w ∈ V, w ≠ 0 ∧ ∃ f : C(A, ℂ), (∀ c ∈ Γ, ∀ x : A, f (c * x) = f x) ∧
      w =ᵐ[μ] fun q => f q.out := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV.2.1
  have hpos := norm_pos_iff.mpr hv0
  obtain ⟨w, hw, hclose, hf⟩ := exists_canonicalL2ContinuousRepresentative_close hG V hV.1
    hV.2.2.1 v hv (‖v‖ / 2) (half_pos hpos)
  refine ⟨w, hw, ?_, hf⟩
  rintro rfl
  rw [zero_sub, norm_neg] at hclose
  exact (half_lt_self hpos).not_ge hclose

private theorem rational_mem (q : RationalGroupPoints K GLₙ) : rational K GLₙ q ∈ Γ :=
  (show AdelicGroupPoints.rationalSubgroup K GLₙ ≤ Γ from le_sup_right)
    (show rational K GLₙ q ∈ AdelicGroupPoints.rationalSubgroup K GLₙ from ⟨q, rfl⟩)

/-- Common scalar translations and mixed weak approximation make continuous
representatives proportional, forcing a nonzero intersection. -/
theorem kpOutsideScalarMultiplicity : KPOutsideScalarMultiplicityStatement := by
  intro K _ _ n G hG s π V W hV hW hout
  obtain ⟨x, hx, hx0, f, hf, hfx⟩ := nonzero_representative K n hG V hV
  obtain ⟨y, hy, hy0, g, hg, hgy⟩ := nonzero_representative K n hG W hW
  have h1 : f 1 ≠ 0 := by
    intro h0
    have hz := kpOutside_closed K n s (fun a => f a = 0)
      (isClosed_eq f.continuous continuous_const)
      (fun q => by simpa only [mul_one, h0] using hf _ (rational_mem K n q) 1) (by
        intro i hi a z hz
        obtain ⟨c, hc, _⟩ := hout i hi a
        rw [scalar_representative K n hG x f hf hfx _ c (hc x hx) z, hz, mul_zero])
    apply hx0
    apply Lp.ext
    refine hfx.trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 _).symm)
    exact .of_forall fun q => hz q.out
  let b := g 1 / f 1
  have hb : g 1 = b * f 1 := (div_mul_cancel₀ _ h1).symm
  have he := kpOutside_closed K n s (fun z => g z = b * f z)
    (isClosed_eq g.continuous (continuous_const.mul f.continuous)) (by
      intro q
      have hq := rational_mem K n q
      simpa only [mul_one] using (hg _ hq 1).trans (hb.trans (congrArg (b * ·) (hf _ hq 1).symm)))
    (by
      intro i hi a z hz
      obtain ⟨c, hc, hd⟩ := hout i hi a
      rw [scalar_representative K n hG y g hg hgy _ c (hd y hy) z,
        scalar_representative K n hG x f hf hfx _ c (hc x hx) z, hz, mul_left_comm])
  have hyx : y = b • x := by
    apply Lp.ext
    refine hgy.trans (Filter.EventuallyEq.trans ?_ ((Lp.coeFn_smul b x).trans (hfx.const_smul b)).symm)
    exact .of_forall fun q => he q.out
  have hn : V ⊓ W ≠ ⊥ := by
    have hmem : y ∈ V ⊓ W := ⟨hyx.symm ▸ V.smul_mem b hx, hy⟩
    intro hz
    rw [hz, Submodule.mem_bot] at hmem
    exact hy0 hmem
  have hc := hV.1.inter hW.1
  have hi : ∀ a, ∀ z ∈ V ⊓ W, π a z ∈ V ⊓ W := fun a z hz =>
    ⟨hV.2.2.1 a z hz.1, hW.2.2.1 a z hz.2⟩
  exact ((hV.2.2.2 _ inf_le_left hc hi).resolve_left hn).symm.trans
    ((hW.2.2.2 _ inf_le_right hc hi).resolve_left hn)

end Langlands.KazhdanPatterson
