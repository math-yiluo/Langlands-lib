import Langlands.Endoscopy.CoTempered.FourProducts
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Generic equivalence of the two compact series in the reordering step -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open Filter _root_.Topology

universe g r
variable {b : ℕ+} {k : ℕ} {d : Parameters b k → ℂ}

private theorem dense_regular {a : Parameters b k → ℂ} (ha : AnalyticOnNhd ℂ a Set.univ)
    {q : Parameters b k} (hq : a q ≠ 0) : Dense {p | a p ≠ 0} := by
  intro p
  rw [mem_closure_iff_frequently]
  intro h
  have he : a =ᶠ[𝓝 p] 0 := by
    filter_upwards [h] with t ht
    exact not_not.mp ht
  exact hq (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ p) he (Set.mem_univ q))

section
variable {E : Type*} [AddCommGroup E] [Module ℂ E] {q : Parameters b k}
  {H : Parameters b k → E →ₗ[ℂ] E}

/-- Compute the determinant in a fixed finite-dimensional invariant space.
The coefficient extensions can be chosen separately, even at a pole. -/
private theorem finite_det (h : ∀ x (ℓ : Module.Dual ℂ E), ∃ f : Parameters b k → ℂ,
    AnalyticOnNhd ℂ f Set.univ ∧ ∀ p, d p ≠ 0 → d p * ℓ (H p x) = f p)
    (hq : d q ≠ 0) (hid : ∀ x, H q x = x)
    (D : Submodule ℂ E) [Module.Finite ℂ D] (hm : ∀ p, ∀ x ∈ D, H p x ∈ D) :
    ∃ a : Parameters b k → ℂ, AnalyticOnNhd ℂ a Set.univ ∧ a q ≠ 0 ∧
      ∀ p, d p ≠ 0 → a p ≠ 0 → Function.Bijective ((H p).restrict (hm p)) := by
  classical
  let u := Module.finBasis ℂ D
  let L := fun p => (H p).restrict (hm p)
  choose f hf he using fun i j => h (u j) ((u.coord i).comp D.subtype.leftInverse)
  let M := fun p => Matrix.of (fun i j => f i j p)
  have heq (p) (hp : d p ≠ 0) : M p = LinearMap.toMatrix u u (d p • L p) := by
    ext i j
    have hleft : D.subtype.leftInverse (H p (u j)) = L p (u j) :=
      LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr D.subtype_injective) (L p (u j))
    change f i j p = _
    rw [← he i j p hp, LinearMap.comp_apply, hleft, LinearMap.toMatrix_apply,
      LinearMap.smul_apply, map_smul]
    rfl
  have det (p) (hp : d p ≠ 0) : (M p).det = d p ^ Module.finrank ℂ D * (L p).det := by
    rw [heq p hp, LinearMap.det_toMatrix, LinearMap.det_smul]
  refine ⟨fun p => (M p).det, ?_, ?_, ?_⟩
  · intro p _
    simp_rw [Matrix.det_apply', M, Matrix.of_apply]
    exact Finset.analyticAt_fun_sum _ fun σ _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ => hf _ _ p trivial)
  · have hl : L q = LinearMap.id := LinearMap.ext fun x => Subtype.ext (hid x)
    change (M q).det ≠ 0
    rw [det q hq, hl, LinearMap.det_id, mul_one]
    exact pow_ne_zero _ hq
  intro p hp hn
  change (M p).det ≠ 0 at hn
  rw [det p hp] at hn
  have hu := (LinearMap.isUnit_iff_isUnit_det (L p)).mpr
    (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hn))
  exact ⟨LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp hu),
    LinearMap.range_eq_top.mp ((LinearMap.isUnit_iff_range_eq_top _).mp hu)⟩

/-- A countable collection of fixed spaces suffices. Each determinant
excludes a nowhere dense set, and all may be avoided simultaneously. -/
private theorem generic_bijective (h : ∀ x (ℓ : Module.Dual ℂ E), ∃ f : Parameters b k → ℂ,
    AnalyticOnNhd ℂ f Set.univ ∧ ∀ p, d p ≠ 0 → d p * ℓ (H p x) = f p)
    (hd : AnalyticOnNhd ℂ d Set.univ) (hq : d q ≠ 0) (hid : ∀ x, H q x = x)
    (D : ℕ → Submodule ℂ E) (hfin : ∀ n, Module.Finite ℂ (D n))
    (hm : ∀ n p, ∀ x ∈ D n, H p x ∈ D n) (hex : ∀ x, ∃ n, x ∈ D n) :
    Dense {p | d p ≠ 0 ∧ Function.Bijective (H p)} := by
  choose a ha hn hbij using fun n => finite_det h hq hid (D n) (hm n)
  let S := fun n => {p | d p * a n p ≠ 0}
  have ho (n) : IsOpen (S n) := isOpen_ne_fun
    (continuousOn_univ.mp (hd.mul (ha n)).continuousOn) continuous_const
  have hdense (n) : Dense (S n) := dense_regular (hd.mul (ha n)) (mul_ne_zero hq (hn n))
  apply (dense_iInter_of_isOpen ho hdense).mono
  intro p hp
  have hne (n) : d p ≠ 0 ∧ a n p ≠ 0 := mul_ne_zero_iff.mp (Set.mem_iInter.mp hp n)
  have hb (n) := hbij n p (hne n).1 (hne n).2
  refine ⟨(hne 0).1, LinearMap.ker_eq_bot.mp ?_, ?_⟩
  · apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    obtain ⟨n, hx'⟩ := hex x
    have hzero : (⟨x, hx'⟩ : D n) = 0 := (hb n).1 (by rw [map_zero]; exact Subtype.ext hx)
    exact congrArg Subtype.val hzero
  · intro x
    obtain ⟨n, hx⟩ := hex x
    obtain ⟨y, hy⟩ := (hb n).2 ⟨x, hx⟩
    exact ⟨y.val, congrArg Subtype.val hy⟩

end

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [FirstCountableTopology G] {K : OpenSubgroup G}
  {A B : Parameters b k → Inducing.{g,r} G} {U : Frame K A} {V : Frame K B}
  {T : ∀ p, (A p).act.IntertwiningMap (B p).act}

set_option maxHeartbeats 900000 in
omit [LocallyCompactSpace G] in
/-- In compact coordinates, compose on the right with the inverse at one
regular parameter. The resulting family preserves the fixed spaces of
every open subgroup inside the chart subgroup. -/
theorem Cleared.dense_bijective (h : Cleared U V T d) (hd : AnalyticOnNhd ℂ d Set.univ)
    (had : IsAdmissible (B 0).act) (q : Parameters b k) (hq : d q ≠ 0)
    (hbij : Function.Bijective (T q)) : Dense {p | d p ≠ 0 ∧ Function.Bijective (T p)} := by
  let L := fun p => (V.chart p).symm.toLinearMap.comp
    ((T p).toLinearMap.comp (U.chart p).toLinearMap)
  have equiv (p) (u : K) (x) :
      L p ((A 0).act u.val x) = (B 0).act u.val (L p x) := by
    apply (V.chart p).injective
    rw [V.equivariant]
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Representation.IntertwiningMap.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      U.equivariant, (T p).isIntertwining]
  let e := LinearEquiv.ofBijective (L q)
    ((V.chart q).symm.bijective.comp (hbij.comp (U.chart q).bijective))
  let H := fun p => (L p).comp e.symm.toLinearMap
  have hid (x) : H q x = x := e.apply_symm_apply x
  obtain ⟨N, hN⟩ := (𝓝 (1 : G)).exists_antitone_basis
  choose J hJ using fun n => NonarchimedeanGroup.is_nonarchimedean (N n) (hN.mem n)
  let D := fun n => fixedVectors (B 0).act (K ⊓ J n).toSubgroup
  have hm (n p) (x) (hx : x ∈ D n) : H p x ∈ D n := by
    intro u
    let v : K := ⟨u.val, u.property.1⟩
    have he : (A 0).act v.val (e.symm x) = e.symm x := by
      apply e.injective
      change L q ((A 0).act v.val (e.symm x)) = L q (e.symm x)
      rw [equiv]
      change (B 0).act v.val (H q x) = H q x
      rw [hid]
      exact hx u
    change (B 0).act v.val (L p (e.symm x)) = L p (e.symm x)
    rw [← equiv, he]
  have hex (x) : ∃ n, x ∈ D n := by
    obtain ⟨J', hx⟩ := had.1 x
    obtain ⟨n, hn⟩ := hN.mem_iff.mp (J'.isOpen.mem_nhds J'.one_mem)
    exact ⟨n, fun u => hx ⟨u.val, hn (hJ n u.property.2)⟩⟩
  refine (generic_bijective (H := H) (fun x ℓ => h (e.symm x) ℓ) hd hq hid D
    (fun n => had.2 (K ⊓ J n)) hm hex).mono ?_
  intro p hp
  refine ⟨hp.1, ?_⟩
  have hl : Function.Bijective (L p) :=
    (Function.Bijective.of_comp_iff (L p) e.symm.bijective).mp hp.2
  exact (Function.Bijective.of_comp_iff (T p) (U.chart p).bijective).mp
    ((Function.Bijective.of_comp_iff' (V.chart p).symm.bijective _).mp hl)

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed

namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Filter _root_.Topology

universe g r
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G}

namespace WeylValue
variable {A B : Inducing.{g,r} G} (x : WeylValue A B)

/-- Only the two same-Levi products through the pullback parabolic and
the nonvanishing of the translation scalar are needed at a witness. -/
structure RoundTrip : Prop where
  scalar : x.κ ≠ 0
  left : ∀ f, x.R x.a.pullback x.D.toLevi (x.R x.D.toLevi x.a.pullback f) = f
  right : ∀ f, x.R x.D.toLevi x.a.pullback (x.R x.a.pullback x.D.toLevi f) = f

theorem bijective (h : x.RoundTrip) : Function.Bijective x.op := by
  have hr : Function.Bijective (x.R x.D.toLevi x.a.pullback) :=
    ⟨Function.LeftInverse.injective h.left, Function.RightInverse.surjective h.right⟩
  have hl := (x.a.transports_pullback.conjugator.left x.π).toLinearEquiv.bijective
  have hs : Function.Bijective (fun f : x.E.sections (x.a.act x.π) => x.κ • f) :=
    (isUnit_iff_ne_zero.mpr h.scalar).smul_bijective
  exact x.target.toLinearEquiv.bijective.comp
    (hs.comp (hl.comp (hr.comp x.source.toLinearEquiv.bijective)))

end WeylValue

namespace Mixed
variable {b : ℕ+} {k : ℕ} [FirstCountableTopology G]
namespace UpperSeries.Presentations
variable {Y : UpperSeries.{g,r} b k K} {e : Fin k → ℝ}

/-- One regular bijective value of the reordering operator gives equivalent
representations arbitrarily close to the marked exponent. -/
theorem genericReorder (R : Y.Presentations e) (q : Parameters b k) (hq : R.a.den q ≠ 0)
    (hbij : Function.Bijective (Y.reorder q)) :
    ∃ᶠ p in 𝓝 (exponents b e 0), Nonempty ((Y.P₂.induced p).act.Equiv (Y.P₁.induced p).act) := by
  have hd := R.a.cleared.dense_bijective R.a.analytic Y.admOne q hq hbij
  exact (mem_closure_iff_frequently.mp (hd (exponents b e 0))).mono
    fun p hp => ⟨(Y.reorder p).ofBijective hp.2⟩

/-- Obtain the witness from the regular imaginary locus, allowing an
additional exceptional denominator that may vanish at the mark. -/
theorem genericReorder_of_imaginary (R : Y.Presentations e) {a : Parameters b k → ℂ}
    (ha : AnalyticOnNhd ℂ a Set.univ) (hn : ∃ p, a p ≠ 0)
    (hw : ∀ p, (∀ i, (p i).re = 0) → a p ≠ 0 → R.a.den p ≠ 0 →
      ∃ x : WeylValue (Y.P₂.induced p) (Y.P₁.induced p), Y.reorder p = x.op ∧ x.RoundTrip) :
    ∃ᶠ p in 𝓝 (exponents b e 0), Nonempty ((Y.P₂.induced p).act.Equiv (Y.P₁.induced p).act) := by
  have he : ∃ p, (∀ i, (p i).re = 0) ∧ a p ≠ 0 ∧ R.a.den p ≠ 0 := by
    by_contra h
    apply R.ha
    exact eq_zero_of_imaginary R.a.analytic ha hn
      (fun p hp hg => Classical.byContradiction fun hd => h ⟨p, hp, hg, hd⟩) _
  obtain ⟨q, hi, haq, hq⟩ := he
  obtain ⟨x, hx, h⟩ := hw q hi haq hq
  exact R.genericReorder q hq (hx.symm ▸ x.bijective h)

end UpperSeries.Presentations
end Mixed
end Langlands.Endoscopy.CoTempered.MainDiagram
