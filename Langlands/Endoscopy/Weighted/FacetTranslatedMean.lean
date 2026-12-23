import Langlands.Endoscopy.Weighted.FacetKernelMean

/-! # Height averages after a left translation -/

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

namespace Inherited.Parabolic

variable {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {t₀ : Transport R₀ k} {v₀ v : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}
  {Y₀ : Inherited t₀ S W v₀ e P} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀}
  (J : Y.Parabolic T q) (U : Y.At Z) (i : U.Inclusion U₀) (d : ℚ) (n : rationalPoints Y.C.G)

private local instance pt : TopologicalSpace (rationalPoints Y.C.G) :=
  rationalPointTopology F Y.C.G.X
private local instance ms : MeasurableSpace (rationalPoints Y.C.G) := borel _
private local instance bs : BorelSpace (rationalPoints Y.C.G) := ⟨rfl⟩
private local instance tg : IsTopologicalGroup (rationalPoints Y.C.G) :=
  rationalPoint_isTopologicalGroup F Y.C.G

/-- The joint law of the height of `n x` and the permutation of the enclosing
grade induced by `x`, for `x` in the compact of `U`. -/
def translatedMass (H : t.flat e T) (σ : Equiv.Perm (t₀.grade v d)) : ℝ :=
  J.Q.jointHeightMass U.compact.K n (i.action d) (J.L.eval t e H) σ

theorem translatedMass_one : J.translatedMass U i d 1 = J.outerMass U i d := rfl

/-- The height of `n x` together with the permutation induced by `x`. -/
def translatedLabel (x : U.compact.K) : t.flat e T × Equiv.Perm (t₀.grade v d) :=
  (J.heightVector (n * x.val), i.action d x)

theorem locallyConstant_translatedLabel : IsLocallyConstant (J.translatedLabel U i d n) := by
  have hh : IsLocallyConstant (fun x : U.compact.K => J.heightVector (n * x.val)) :=
    (J.Q.locallyConstant_height.comp_continuous
      (show Continuous (fun x : U.compact.K => n * x.val) from
        continuous_const.mul continuous_subtype_val)).comp
        (LinearEquiv.ofBijective (J.L.eval t e) J.height).symm
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hh x,
    (IsLocallyConstant.iff_eventually_eq _).mp (i.locallyConstant_action d) x] with y he ha
  exact Prod.ext he ha

theorem translatedMass_eq (a : t.flat e T × Equiv.Perm (t₀.grade v d)) :
    J.translatedMass U i d n a.1 a.2 =
      (RationalLie.groupHaar Y.base.model).real
        (Subtype.val '' {x | J.translatedLabel U i d n x = a}) / U.volume := by
  unfold translatedMass LocalParabolic.jointHeightMass At.volume
  congr 2
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image, translatedLabel, Prod.eq_iff_fst_eq_snd_eq]
  constructor
  · rintro ⟨hx, he, ha⟩
    exact ⟨⟨x, hx⟩, ⟨J.height.1 ((J.eval_heightVector _).trans he), ha⟩, rfl⟩
  · rintro ⟨x, ⟨he, ha⟩, rfl⟩
    exact ⟨x.property, (J.eval_heightVector _).symm.trans (congrArg _ he), ha⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The average of a function of the translated height and the enclosing
permutation for the probability Haar measure on the compact of `U`. -/
def translatedMean (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → E) : E :=
  ∑ᶠ a : t.flat e T × Equiv.Perm (t₀.grade v d), J.translatedMass U i d n a.1 a.2 • ψ a.1 a.2

omit [CompleteSpace E] in
theorem translatedMean_one (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → E) :
    J.translatedMean U i d 1 ψ = J.mean U i d ψ := rfl

theorem integral_translatedMean (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → E)
    (f : rationalPoints Y.C.G → E) (hf : ∀ x : U.compact.K,
      f x.val = ψ (J.heightVector (n * x.val)) (i.action d x)) :
    U.volume⁻¹ • (∫ x in (U.compact.K : Set (rationalPoints Y.C.G)), f x
      ∂(RationalLie.groupHaar Y.base.model)) = J.translatedMean U i d n ψ :=
  integral_labels _ U.compact.isOpen U.compact.isCompact (J.translatedLabel U i d n)
    (J.locallyConstant_translatedLabel U i d n) _ (J.translatedMass_eq U i d n)
    (fun a => ψ a.1 a.2) f hf

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'}
  {P' : TameGrading B'} {Y' : Inherited t S W v₀ e P'} {Y₀' : Inherited t₀ S W v₀ e P'}
  {U₀' : Y₀'.At Z₀} (J' : Y'.Parabolic T q) (U' : Y'.At Z) (i' : U'.Inclusion U₀')
  (n' : rationalPoints Y'.C.G)

omit [CompleteSpace E] in
theorem translatedMean_eq
    (hp : ∀ H σ, J.translatedMass U i d n H σ = J'.translatedMass U' i' d n' H σ)
    (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → E) :
    J.translatedMean U i d n ψ = J'.translatedMean U' i' d n' ψ := by
  simp only [translatedMean, hp]

end Inherited.Parabolic

namespace Inherited.Parabolic

variable {D : BasedDatum.{i,x,y}} {I R R₀ S T T' q q' : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {t₀ : Transport R₀ k} {s : Transport T k} {v₀ v : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}
  {Y₀ : Inherited t₀ S W v₀ e P} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀}
  {Y₁ : Inherited s S W v₀ e P} {Z₁ : Residual s v} {U₁ : Y₁.At Z₁}

private local instance pt' : TopologicalSpace (rationalPoints Y.C.G) :=
  rationalPointTopology F Y.C.G.X
private local instance ms' : MeasurableSpace (rationalPoints Y.C.G) := borel _
private local instance bs' : BorelSpace (rationalPoints Y.C.G) := ⟨rfl⟩
private local instance tg' : IsTopologicalGroup (rationalPoints Y.C.G) :=
  rationalPoint_isTopologicalGroup F Y.C.G

variable (J : Y.Parabolic T q) (J' : Y.Parabolic T' q') (U : Y.At Z) (i : U.Inclusion U₀)
  (π : t.flat e T' → t.flat e T) (u : t.flat e T' → ℂ)
  (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → s.grade v d → ℂ) (n : rationalPoints Y.C.G)

/-- The test on the Levi grade after integration over the ambient compact, the
height of the smaller face being taken after left translation by `n`. -/
def translatedKernelTest {h : T ⊆ R₀} (hs : t₀.Restricts s h)
    (H : t.flat e T') (σ : Equiv.Perm (t₀.grade v d)) (z : s.grade v d) : ℂ :=
  J'.translatedMean U i d n fun H' τ => ψ (π H') (σ⁻¹ * τ) (hs.pullAction σ⁻¹ z) * u (H' - H)

theorem translatedKernelTest_one {h : T ⊆ R₀} (hs : t₀.Restricts s h) :
    J'.translatedKernelTest U i π u ψ 1 hs = J'.kernelTest U i π u ψ hs := rfl

private theorem shift_integral (a : U.compact.K) (f : rationalPoints Y.C.G → ℂ) :
    (∫ x in (U.compact.K : Set (rationalPoints Y.C.G)), f (a.val * x)
      ∂(RationalLie.groupHaar Y.base.model)) =
    ∫ x in (U.compact.K : Set (rationalPoints Y.C.G)), f x
      ∂(RationalLie.groupHaar Y.base.model) := by
  rw [← integral_indicator U.compact.isOpen.measurableSet,
    ← integral_indicator U.compact.isOpen.measurableSet]
  have he : (U.compact.K : Set (rationalPoints Y.C.G)).indicator (fun x => f (a.val * x)) =
      fun x => (U.compact.K : Set (rationalPoints Y.C.G)).indicator f (a.val * x) := by
    funext x
    have hx : a.val * x ∈ U.compact.K ↔ x ∈ U.compact.K := by
      constructor
      · intro h
        simpa using U.compact.K.mul_mem (U.compact.K.inv_mem a.property) h
      exact U.compact.K.mul_mem a.property
    by_cases h : x ∈ U.compact.K
    · rw [Set.indicator_of_mem (SetLike.mem_coe.mpr h),
        Set.indicator_of_mem (SetLike.mem_coe.mpr (hx.mpr h))]
    rw [Set.indicator_of_notMem (by simpa using h),
      Set.indicator_of_notMem (by simpa using mt hx.mp h)]
  rw [he, integral_mul_left_eq_self]

variable (j : U₁.Inclusion U)

/-- The normalized change of variables of §5.3(6) for a translated height,
evaluated at a Lie vector. -/
theorem integral_translatedKernelTest [FiniteDimensional ℝ V]
    (hc : Y₀.f.Restricts Y₁.f (j.trans i).sub (j.trans i).j)
    (hp : ∀ x, J.heightVector x = π (J'.heightVector (n * x)))
    (y : U₁.compact.K)
    (hy : ∃ l, rationalPoints.map J.l l = (j.map y).val ∧ valuationHeight J.L.G l = 0)
    (X : RationalLie.Space Y₁.C.G) (f : rationalPoints Y.C.G → ℂ)
    (hf : ∀ x : U.compact.K, f x.val =
      Y₁.f.inflate (U₁.compact.range_eq d) (ψ (J.heightVector x.val) (i.action d x))
        (y.val⁻¹ • X) *
          u (J'.heightVector (n * ((j.map y).val * x.val)) - J'.heightVector (n * (j.map y).val))) :
    U.volume⁻¹ • (∫ x in (U.compact.K : Set (rationalPoints Y.C.G)), f x
      ∂(RationalLie.groupHaar Y.base.model)) =
    Y₁.f.inflate (U₁.compact.range_eq d)
      (J'.translatedKernelTest U i π u ψ n (j.trans i).transport
        (J'.heightVector (n * (j.map y).val)) ((j.trans i).action d y)) X := by
  obtain ⟨l, hl, hv⟩ := hy
  have ht (x : U.compact.K) : J.heightVector ((j.map y)⁻¹ * x : U.compact.K).val =
      π (J'.heightVector (n * x.val)) := by
    rw [← hp, ← J.heightVector_mul_zero l hv ((j.map y)⁻¹ * x : U.compact.K).val, hl]
    simp
  have hshift (x : U.compact.K) :
      f (((j.map y)⁻¹ : U.compact.K).val * x.val) =
        Y₁.f.inflate (U₁.compact.range_eq d)
          (fun z => ψ (π (J'.heightVector (n * x.val)))
            (((j.trans i).action d y)⁻¹ * i.action d x)
            ((j.trans i).transport.pullAction ((j.trans i).action d y)⁻¹ z)) X *
              u (J'.heightVector (n * x.val) - J'.heightVector (n * (j.map y).val)) := by
    rw [show ((j.map y)⁻¹ : U.compact.K).val * x.val = ((j.map y)⁻¹ * x : U.compact.K).val from rfl,
      hf, ht, map_mul, map_inv, ← j.trans_action i, ← Subgroup.coe_inv,
      (j.trans i).inflate_action hc, map_inv]
    simp
  rw [← shift_integral U (j.map y)⁻¹ f]
  by_cases hx : X ∈ Y₁.f.lattice v d
  · unfold Chart.Coordinates.inflate
    rw [dite_eq_left hx]
    apply J'.integral_translatedMean U i d n
    intro x
    simpa only [Chart.Coordinates.inflate, dite_eq_left hx] using hshift x
  · have hz : ∀ x : U.compact.K, f (((j.map y)⁻¹ : U.compact.K).val * x.val) = 0 := by
      intro x
      simpa only [Chart.Coordinates.inflate, dite_eq_right hx, zero_mul] using hshift x
    rw [setIntegral_congr_fun U.compact.isOpen.measurableSet
      (g := fun _ => (0 : ℂ)) (fun x h => hz ⟨x, h⟩)]
    simp [Chart.Coordinates.inflate, hx]

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'}
  {P' : TameGrading B'} {Y' : Inherited t S W v₀ e P'} {Y₀' : Inherited t₀ S W v₀ e P'}
  {U₀' : Y₀'.At Z₀} (J'' : Y'.Parabolic T' q') (U' : Y'.At Z) (i' : U'.Inclusion U₀')
  (n' : rationalPoints Y'.C.G)

theorem translatedKernelTest_eq {h : T ⊆ R₀} (hs : t₀.Restricts s h)
    (hm : ∀ H σ, J'.translatedMass U i d n H σ = J''.translatedMass U' i' d n' H σ) :
    J'.translatedKernelTest U i π u ψ n hs = J''.translatedKernelTest U' i' π u ψ n' hs := by
  funext H σ z
  exact J'.translatedMean_eq U i d n J'' U' i' n' hm _

end Inherited.Parabolic

end Langlands.Endoscopy.Weighted.Facet
