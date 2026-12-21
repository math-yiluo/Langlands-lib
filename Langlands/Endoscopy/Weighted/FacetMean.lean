import Langlands.Endoscopy.Weighted.FacetHeightLaw

/-! # Finite height and grade averages in parabolic descent -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

section Partition

variable {G A E : Type*} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] {K : Subgroup G}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Integration on an open compact with a locally constant label. -/
theorem integral_labels (dg : Measure G) [dg.IsHaarMeasure] (ho : IsOpen (K : Set G))
    (hc : IsCompact (K : Set G)) (π : K → A) (hπ : IsLocallyConstant π)
    (p : A → ℝ) (hp : ∀ a, p a = dg.real (Subtype.val '' {x | π x = a}) / dg.real K)
    (ψ : A → E) (f : G → E) (hf : ∀ x : K, f x.val = ψ (π x)) :
    (dg.real K)⁻¹ • (∫ x in (K : Set G), f x ∂dg) = ∑ᶠ a, p a • ψ a := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let s := hπ.range_finite.toFinset
  let B (a : A) := Subtype.val '' {x | π x = a}
  have hm (a : A) : MeasurableSet (B a) :=
    (ho.isOpenMap_subtype_val _ (hπ.isOpen_fiber a)).measurableSet
  have hb (a : A) : B a ⊆ (K : Set G) := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have ht (a : A) : dg (B a) ≠ ⊤ :=
    ((measure_mono (hb a)).trans_lt hc.measure_lt_top).ne
  have he : (K : Set G).indicator f =
      fun x => ∑ a ∈ s, (B a).indicator (fun _ => ψ a) x := by
    funext x
    by_cases hx : x ∈ K
    · let y : K := ⟨x, hx⟩
      rw [Set.indicator_of_mem hx, Finset.sum_eq_single_of_mem (π y)
        (by simp [s])]
      · rw [Set.indicator_of_mem (show x ∈ B (π y) from ⟨y, rfl, rfl⟩)]
        exact hf y
      · intro a _ ha
        apply Set.indicator_of_notMem
        rintro ⟨z, hz, he⟩
        exact ha ((show π z = a from hz).symm.trans (congrArg π (Subtype.ext he)))
    · rw [Set.indicator_of_notMem hx]
      exact (Finset.sum_eq_zero fun a _ =>
        Set.indicator_of_notMem (show x ∉ B a from fun h => hx (hb a h)) _).symm
  have hs : Function.support (fun a => p a • ψ a) ⊆ (s : Set A) := by
    intro a ha
    by_contra hn
    have hb' : B a = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨x, hx, _⟩
      exact hn (hπ.range_finite.mem_toFinset.mpr ⟨x, hx⟩)
    change p a • ψ a ≠ 0 at ha
    rw [hp, show Subtype.val '' {x | π x = a} = ∅ from hb'] at ha
    simp at ha
  rw [finsum_eq_sum_of_support_subset _ hs, ← integral_indicator ho.measurableSet, he,
    integral_finsetSum s
      (fun a _ => (integrableOn_const (C := ψ a) (ht a)).integrable_indicator (hm a)),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_indicator_const _ (hm a), smul_smul, hp, div_eq_mul_inv, mul_comm]

end Partition

namespace Inherited.Parabolic

variable {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {t₀ : Transport R₀ k} {v₀ v : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}
  {Y₀ : Inherited t₀ S W v₀ e P} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀}
  (J : Y.Parabolic T q) (U : Y.At Z) (i : U.Inclusion U₀) (d : ℚ)

private local instance pt : TopologicalSpace (rationalPoints Y.C.G) :=
  rationalPointTopology F Y.C.G.X
private local instance ms : MeasurableSpace (rationalPoints Y.C.G) := borel _
private local instance bs : BorelSpace (rationalPoints Y.C.G) := ⟨rfl⟩
private local instance tg : IsTopologicalGroup (rationalPoints Y.C.G) :=
  rationalPoint_isTopologicalGroup F Y.C.G

def label (x : U.compact.K) : t.flat e T × Equiv.Perm (t₀.grade v d) :=
  (J.heightVector x.val, i.action d x)

theorem locallyConstant_label : IsLocallyConstant (J.label U i d) := by
  have hh : IsLocallyConstant (fun x : U.compact.K => J.heightVector x.val) :=
    (J.Q.locallyConstant_height.comp_continuous
      (show Continuous (Subtype.val : U.compact.K → _) from continuous_subtype_val)).comp
        (LinearEquiv.ofBijective (J.L.eval t e) J.height).symm
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hh x,
    (IsLocallyConstant.iff_eventually_eq _).mp (i.locallyConstant_action d) x] with y he ha
  exact Prod.ext he ha

theorem outerMass_eq (a : t.flat e T × Equiv.Perm (t₀.grade v d)) :
    J.outerMass U i d a.1 a.2 =
      (RationalLie.groupHaar Y.base.model).real
        (Subtype.val '' {x | J.label U i d x = a}) / U.volume := by
  unfold outerMass LocalParabolic.jointHeightMass At.volume
  congr 2
  ext x
  simp only [Set.mem_ofPred_eq, one_mul, Set.mem_image, label, Prod.eq_iff_fst_eq_snd_eq]
  constructor
  · rintro ⟨hx, he, ha⟩
    exact ⟨⟨x, hx⟩, ⟨J.height.1 ((J.eval_heightVector x).trans he), ha⟩, rfl⟩
  · rintro ⟨x, ⟨he, ha⟩, rfl⟩
    exact ⟨x.property, (J.eval_heightVector x.val).symm.trans (congrArg _ he), ha⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The top test of §5.3 with probability Haar measure on the averaging compact. -/
def mean (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → E) : E :=
  ∑ᶠ a : t.flat e T × Equiv.Perm (t₀.grade v d), J.outerMass U i d a.1 a.2 • ψ a.1 a.2

theorem integral_mean (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → E)
    (f : rationalPoints Y.C.G → E) (hf : ∀ x : U.compact.K,
      f x.val = ψ (J.heightVector x.val) (i.action d x)) :
    U.volume⁻¹ • (∫ x in (U.compact.K : Set (rationalPoints Y.C.G)), f x
      ∂(RationalLie.groupHaar Y.base.model)) = J.mean U i d ψ :=
  integral_labels _ U.compact.isOpen U.compact.isCompact (J.label U i d)
    (J.locallyConstant_label U i d) _ (J.outerMass_eq U i d) (fun a => ψ a.1 a.2) f hf

theorem mean_const (c : E) : J.mean U i d (fun _ _ => c) = c := by
  have hp : 0 < U.volume := ENNReal.toReal_pos
    (U.compact.isOpen.measure_pos (RationalLie.groupHaar Y.base.model)
      ⟨1, U.compact.K.one_mem⟩).ne' U.compact.isCompact.measure_lt_top.ne
  rw [← J.integral_mean U i d _ (fun _ => c) (fun _ => rfl), setIntegral_const]
  exact inv_smul_smul₀ hp.ne' c

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'}
  {P' : TameGrading B'} {Y' : Inherited t S W v₀ e P'} {Y₀' : Inherited t₀ S W v₀ e P'}
  {U₀' : Y₀'.At Z₀} (J' : Y'.Parabolic T q) (U' : Y'.At Z) (i' : U'.Inclusion U₀')

omit [CompleteSpace E] in
theorem mean_eq (hp : ∀ H σ, J.outerMass U i d H σ = J'.outerMass U' i' d H σ)
    (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → E) :
    J.mean U i d ψ = J'.mean U' i' d ψ := by
  simp only [mean, hp]

end Inherited.Parabolic
end Langlands.Endoscopy.Weighted.Facet
