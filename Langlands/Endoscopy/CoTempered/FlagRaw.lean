import Langlands.Endoscopy.CoTempered.FlagQuotients
import Langlands.Endoscopy.CoTempered.LeviMeasure

/-! # Recovering the unnormalized integral in the compact picture -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Plancherel Mixed Filter _root_.Topology MeasureTheory

universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 120000

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
local notation "Λ" => Parameters b k

/-- The condition of `SameLeviFamily.MeromorphicOn` on a single ordered pair. -/
def Mixed.MeromorphicPair {M : Subgroup G} {V : Type r} [AddCommGroup V] [Module ℂ V]
    (K : Subgroup G) (P Q : LeviParabolic M) (π : Λ → Representation ℂ M V)
    (J : ∀ p, (P.toParabolic.ind (π p)).IntertwiningMap (Q.toParabolic.ind (π p))) : Prop :=
  ∃ d : Λ → ℂ, AnalyticOnNhd ℂ d Set.univ ∧ (∃ p, d p ≠ 0) ∧
    ∀ f : ∀ p, P.toParabolic.sections (π p), P.Flat K π f →
      ∃ (n : ℕ) (a : Fin n → Λ → ℂ) (v : Fin n → ∀ p, Q.toParabolic.sections (π p)),
        (∀ i, AnalyticOnNhd ℂ (a i) Set.univ) ∧ (∀ i, Q.Flat K π (v i)) ∧
        ∀ p, d p ≠ 0 → d p • J p (f p) = ∑ i, a i p • v i p

namespace Series
variable {A B : Series.{g,r,0} (Parameters b k) K}

private theorem compact_sum {U V : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (E : U ≃ₗ[ℂ] V) {n : ℕ} (a : Fin n → ℂ)
    (x : U) (c : ℂ) (v : Fin n → U) (w : Fin n → V) (h : ∀ i, E (v i) = w i)
    (e : c • E x = ∑ i, a i • w i) : c • x = ∑ i, a i • v i := by
  apply E.injective
  simpa only [map_smul, map_sum, h] using e

/-- A compact polynomial numerator gives a finite expansion by flat output
sections, with one denominator for all input sections. -/
theorem RationalArrow.flatExpansion
    {T : ∀ p, (A.induced p).act.IntertwiningMap (B.induced p).act}
    (R : A.RationalArrow B T) (f : ∀ p, (A.induced p).Sec)
    (hf : A.D.toLevi.Flat K.toSubgroup A.mixedRep f) :
    ∃ (n : ℕ) (a : Fin n → Λ → ℂ) (v : Fin n → ∀ p, (B.induced p).Sec),
      (∀ i, AnalyticOnNhd ℂ (a i) Set.univ) ∧
      (∀ i, B.D.toLevi.Flat K.toSubgroup B.mixedRep (v i)) ∧
      ∀ p, R.den p ≠ 0 → R.den p • T p (f p) = ∑ i, a i p • v i p := by
  let u := A.picture 0 (f 0)
  obtain ⟨n,a,w,hw⟩ := R.cont.polynomial u
  let v (i : Fin n) (p : Λ) : (B.induced p).Sec := (B.picture p).toLinearEquiv.symm (w i)
  refine ⟨n,fun i p => (a i).val (A.χ p),v,fun i => R.entire.regular _,?_,?_⟩
  · intro i p q g hg
    have h (s : Λ) : (v i s).1.1 g = (w i).1.1 ⟨g,hg⟩ :=
      congrArg (fun x : B.Space => x.1.1 ⟨g,hg⟩)
        ((B.picture s).toLinearEquiv.apply_symm_apply (w i))
    exact (h p).trans (h q).symm
  intro p hp
  have hf' : f p = A.chart 0 p (f 0) := by
    apply A.restrict_injective p
    rw [A.restrict_chart]
    exact funext fun t => hf p 0 t t.property
  have hu : A.picture p (f p) = u := by
    rw [hf']
    exact (A.picture p).toLinearEquiv.apply_symm_apply _
  let E : (B.induced p).Sec ≃ₗ[ℂ] B.Space := (B.picture p).toLinearEquiv
  have hv (i : Fin n) : E (v i p) = w i :=
    (B.picture p).toLinearEquiv.apply_symm_apply _
  refine compact_sum E (fun i => (a i).val (A.χ p)) (T p (f p)) (R.den p)
    (fun i => v i p) w hv ?_
  change R.den p • B.picture p (T p (f p)) = ∑ i, (a i).val (A.χ p) • w i
  rw [R.agrees p hp,hu]
  change R.den p • ((R.den p)⁻¹ • R.cont.numerator (A.χ p) u) = _
  rw [smul_inv_smul₀ hp]
  exact hw ⟨A.χ p, Set.mem_univ _⟩

namespace IntegralData
variable (I : A.IntegralData B) (s : Parameters b k → ℂ)
local notation "w₀" => I.change.w

/-- Retain every initial integral value, including points at which the
normalizing scalar vanishes. -/
def raw (p : Λ) :
    (A.induced p).act.IntertwiningMap (I.change.back.induced p).act := by
  classical
  exact dite (A.χ p ∈ I.Ω) (fun h => (I.J ⟨A.χ p,h⟩).sameLevi)
    (fun _ => (s p)⁻¹ • I.initial.arrow p)

theorem raw_initial (p : Λ) (h : A.χ p ∈ I.Ω) :
    I.raw s p = (I.J ⟨_,h⟩).sameLevi := by
  classical
  exact dite_eq_left h

theorem raw_realizes [MeasurableSpace (WeylQuotient A.D.N (w₀).pullback.N 1)]
    [BorelSpace (WeylQuotient A.D.N (w₀).pullback.N 1)]
    (p : Λ) (h : A.χ p ∈ I.Ω) :
    A.D.toLevi.Realizes (w₀).pullback (A.mixedRep p) (I.J ⟨_,h⟩).leviMeasure (I.raw s p) := by
  rw [I.raw_initial s p h]
  exact (I.J ⟨_,h⟩).realizes_levi

theorem raw_regular (hs : ∀ p (h : A.χ p ∈ I.Ω), I.scalar ⟨_,h⟩ = s p)
    (p : Λ) (hp : s p ≠ 0) :
    I.raw s p = (s p)⁻¹ • I.initial.arrow p := by
  classical
  by_cases h : A.χ p ∈ I.Ω
  · refine (I.raw_initial s p h).trans ?_
    symm
    apply (inv_smul_eq_iff₀ hp).mpr
    exact (I.initial_integral p h).trans
      (congrArg (fun z : ℂ => z • (I.J ⟨A.χ p,h⟩).sameLevi) (hs p h))
  · exact dite_eq_right h

/-- Clear the two scalar factors and the compact denominator simultaneously.
No condition on the initial value of the numerator is required. -/
theorem raw_meromorphic (hs : ∀ p (h : A.χ p ∈ I.Ω), I.scalar ⟨_,h⟩ = s p)
    (c : ScalarRatio s) :
    MeromorphicPair K.toSubgroup A.D.toLevi (w₀).pullback A.mixedRep (I.raw s) := by
  let R := I.initial.rational
  have hd : OffZeros (fun p => R.den p ≠ 0) :=
    ⟨R.den,R.analytic,⟨I.x,I.den_ne I.x I.chamber.self_of_nhds⟩,fun _ => id⟩
  have hn : OffZeros (fun p => c.num p ≠ 0) := ⟨_,c.hn,c.nz,fun _ => id⟩
  have hb : OffZeros (fun p => c.den p ≠ 0) := ⟨_,c.hd,c.dz,fun _ => id⟩
  obtain ⟨d,hd₀,⟨x,hx⟩,he⟩ := (hd.and hn).and hb
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := he x hx
  refine ⟨fun p => R.den p * c.num p * c.den p,(R.analytic.mul c.hn).mul c.hd,
    ⟨x,mul_ne_zero (mul_ne_zero h₁ h₂) h₃⟩,?_⟩
  intro f hf
  obtain ⟨n,a,v,ha,hv,hv'⟩ := R.flatExpansion f hf
  refine ⟨n,fun i p => (c.den p * c.den p) * a i p,v,
    fun i => (c.hd.mul c.hd).mul (ha i),hv,?_⟩
  intro p hp
  obtain ⟨h,hb'⟩ := mul_ne_zero_iff.mp hp
  obtain ⟨hd',hn'⟩ := mul_ne_zero_iff.mp h
  have hs' := (c.eq p hn' hb').trans_ne (div_ne_zero hn' hb')
  have eq : R.den p * c.num p * c.den p * (s p)⁻¹ = c.den p * c.den p * R.den p := by
    rw [c.eq p hn' hb',inv_div]
    field_simp
  have heval : I.raw s p (f p) = (s p)⁻¹ • I.initial.arrow p (f p) := by
    rw [I.raw_regular s hs p hs']
    rfl
  refine (congrArg (fun u : (I.change.back.induced p).Sec =>
    (R.den p * c.num p * c.den p) • u) heval).trans ?_
  rw [← mul_smul,eq,mul_smul,hv' p hd',Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => (mul_smul _ _ _).symm

end IntegralData
end Series
end Langlands.Endoscopy.CoTempered.MainDiagram
