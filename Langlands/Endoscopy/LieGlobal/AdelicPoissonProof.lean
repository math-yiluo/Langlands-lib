import Langlands.Endoscopy.LieGlobal.AdelicPoisson
import Langlands.Endoscopy.LieGlobal.AdelicOrbitProof
import Langlands.Endoscopy.LieGlobal.FactoredPoissonProof
import Langlands.Global.AdelicPositiveDecompositionProof
import Langlands.GroupScheme.Rational.CentralRootRestriction

/-! # Passage to full adelic conjugacy in the Lie Poisson identity -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints Global.PositiveRealTorus GroupScheme Weighted.RationalLie

universe u

variable {k : Type u} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {n : ℕ}
  {f : Additive (lieKernel G (Adeles k)) → ℂ}

local notation "V" => Additive (lieKernel G k)
local notation "L" => AlgebraicClosure k
local notation "ι" => lieKernelMapLinear G (Algebra.ofId k (Adeles k))

/-- Removing the positive factor leaves the adjoint action unchanged
on the entire adelic Lie algebra. -/
theorem exists_normOne_adjoint (hG : IsConnectedReductive G) (g : AdelicGroupPoints k G) :
    ∃ x : normOneSubgroup k G, adjoint G (Adeles k) g = adjoint G (Adeles k) x.val := by
  obtain ⟨T, i, hi, E, he⟩ := adelicPositiveDecompositionStatement k G hG
  obtain ⟨p, rfl⟩ := E.surjective g
  refine ⟨p.2, LinearMap.ext fun Y => ?_⟩
  rw [he, map_mul, Module.End.mul_apply]
  exact hi.1.2.adjoint_eq i p.1.val _

/-- A chosen rational vector can be used as its own orbit representative
in the absolutely convergent unfolding. -/
theorem integrable_principal_orbit (c : Lie.FiniteCoordinates G n)
    (hf : IsLieSchwartz c f)
    (hi : Integrable (lieThetaAbs f) (normOneRationalQuotientHaarMeasure k G)) (X : V) :
    Integrable (fun q => conjugateValue q.out.val⁻¹ f X) (lieOrbitMeasure X) := by
  classical
  let B := Quotient (rationalLieOrbits G)
  let π : V → B := Quotient.mk (rationalLieOrbits G)
  let r (b : B) := if b = π X then X else b.out
  have hr (b : B) : π (r b) = b := by
    unfold r
    split
    · exact ‹b = π X›.symm
    · exact b.out_eq
  have hclass (Y : V) (b : B) :
      π Y = b ↔ ∃ a : RationalGroupPoints k G, adjoint G k a (r b) = Y := by
    constructor
    · intro h
      exact Quotient.exact ((hr b).trans h.symm)
    · intro h
      have e : π (r b) = π Y := Quotient.sound h
      exact e.symm.trans (hr b)
  have h := (lieOrbit c hf hi π r hclass).1 (π X)
  rw [show r (π X) = X from ite_eq_left rfl] at h
  exact h

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

set_option maxHeartbeats 600000 in
/-- In a full adelic orbit, equal rational covolumes give equal integrals,
including when the common covolume is infinite. -/
theorem integral_eq_of_adelic (hG : IsConnectedReductive G) (c : Lie.FiniteCoordinates G n)
    (hf : IsLieSchwartz c f)
    (hi : Integrable (lieThetaAbs f) (normOneRationalQuotientHaarMeasure k G))
    {X Y : V} (hX : RegularTorus X) (hY : RegularTorus Y)
    (h : (adelicLieOrbits G).r X Y) (M : LieOrbitalMeasures X) (N : LieOrbitalMeasures Y)
    (hv : M.rational Set.univ = N.rational Set.univ) : M.integral f = N.integral f := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨x, hx⟩ := exists_normOne_adjoint hG g
  change adjoint G (Adeles k) g ((ι) X) = (ι) Y at hg
  rw [hx] at hg
  have hix := integrable_principal_orbit c hf hi X
  obtain ⟨hiy, he⟩ := (adelicOrbit hG c (toral_of_regular hX) (toral_of_regular hY)
    x hg).2.2 M N f hf hix
  by_cases hfin : N.rational Set.univ = ⊤
  · have h₁ : X ∉ contributing f := fun hx =>
      ((lieOrbital hG c X).2.2.2 M f hf hix).1 hx (hv.trans hfin)
    have h₂ : Y ∉ contributing f := fun hy =>
      ((lieOrbital hG c Y).2.2.2 N f hf hiy).1 hy hfin
    exact (M.integral_zero_of_not_contributing h₁).trans
      (N.integral_zero_of_not_contributing h₂).symm
  have hpos := ENNReal.toReal_pos
    (Measure.measure_univ_ne_zero.mpr N.rational_compatible.nonzero) hfin
  unfold LieOrbitalMeasures.term at he
  rw [hv] at he
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne') he

private theorem sum_fibres {D A : Type u} (π : D → A) (t : D → ℂ) (v : A → ℂ)
    (hs : Summable t) (he : ∀ a d, π d = a → t d = v a) :
    (∀ a, v a ≠ 0 → Finite (π ⁻¹' {a})) ∧
      HasSum (fun a => (Nat.card (π ⁻¹' {a}) : ℂ) * v a) (∑' d, t d) := by
  have h (a : A) (d : π ⁻¹' {a}) : t d.val = v a := he a d.val d.property
  constructor
  · intro a ha
    by_contra hinf
    let : Infinite (π ⁻¹' {a}) := ⟨hinf⟩
    exact ha ((summable_const_iff (β := π ⁻¹' {a}) (v a)).mp
      ((hs.subtype (π ⁻¹' {a})).congr (h a)))
  · refine (hs.hasSum.tsum_fiberwise π).congr_fun fun a => ?_
    symm
    rw [tsum_congr (h a), tsum_const, nsmul_eq_mul]

variable {I : Type u} {r : I → Additive (lieKernel G k)}
  {M : ∀ i, LieOrbitalMeasures (r i)} {N : ClassMeasures r} {s : ℂ}

set_option maxHeartbeats 600000 in
/-- Regroup one side of a factored sum by adelic classes, leaving its
base volumes and outer sum unchanged. -/
theorem HasFactoredSum.adelic (hs : HasFactoredSum r M N f s)
    (hG : IsConnectedReductive G) (c : Lie.FiniteCoordinates G n)
    (hf : IsLieSchwartz c f)
    (hi : Integrable (lieThetaAbs f) (normOneRationalQuotientHaarMeasure k G))
    (hr : ∀ i, RegularTorus (r i))
    (hN : ∀ i d, (N i d).rational Set.univ = (M i).rational Set.univ) :
    HasAdelicSum r M N f s := by
  have hreg (i : I) (d : LieClasses L (r i)) :=
    regular_of_stable hG (hr i) (classVector_stable L (r i) d)
  have he (i : I) (a : AdelicClasses (r i)) (d : LieClasses L (r i))
      (hd : adelicClass (r i) d = a) : (N i d).integral f = (N i a.out).integral f := by
    have h : adelicClass (r i) d = adelicClass (r i) a.out := hd.trans a.out_eq.symm
    unfold adelicClass at h
    have horb := Quotient.exact h
    exact integral_eq_of_adelic hG c hf hi (hreg i d) (hreg i a.out) horb
      (N i d) (N i a.out) ((hN i d).trans (hN i a.out).symm)
  have hsum (i : I) := sum_fibres (adelicClass (r i)) (fun d => (N i d).integral f)
    (fun a => (N i a.out).integral f) (hs.2.1 i) (he i)
  refine ⟨hs.1, he, fun i => (hsum i).1, fun i => (hsum i).2, ?_⟩
  refine hs.2.2.congr_fun fun i => ?_
  exact congrArg (fun z : ℂ => (((M i).rational Set.univ).toReal : ℂ) * z)
    (hsum i).2.tsum_eq

set_option maxHeartbeats 600000 in
theorem adelicPoisson : AdelicPoissonStatement.{u} := by
  intro k _ _ G _ _ hG n c B hB ψ hψ f hf he he' F s U K P hP hreg I r hr M N hN
  obtain ⟨ht, ht', _⟩ := integratedPoisson hG c B hB ψ hψ f hf he.elliptic he'.elliptic
  have h := (factoredPoisson hG c B hB ψ hψ f hf he he').2.2 P hP hreg r hr
  obtain ⟨hs, hs'⟩ := (h.2 M).2.2 N hN
  have hbase (i : I) := hreg _ (hr.1 i)
  exact ⟨hs.adelic hG c hf ht.2.2.1 hbase hN,
    hs'.adelic hG c ((lieSchwartz c hf).2 B ψ hψ) ht'.2.2.1 hbase hN⟩

end Langlands.Endoscopy.LieGlobal
