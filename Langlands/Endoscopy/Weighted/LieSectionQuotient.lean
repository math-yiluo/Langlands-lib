import Langlands.Endoscopy.Weighted.QuotientUnitTransport
import Langlands.Endoscopy.Weighted.GeometricLie

/-! # Quotient measure transport for a comparison of stable orbital sums -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LieSection
open StableOrbit TwistedConjugacy ActionOrbital MeasureTheory MulAction QuotientIntegration

variable {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    [MeasurableSpace T] [BorelSpace T] (dt : Measure T) [dt.IsMulRightInvariant]
    (haut : ∀ a : T ≃ₜ* T, dt.map a = dt)

include haut in
omit [IsTopologicalGroup T] [dt.IsMulRightInvariant] in
theorem same_pushforward {H : Type*} [Group H] [TopologicalSpace H]
    [MeasurableSpace H] [BorelSpace H] (a b : T ≃ₜ* H) : dt.map a = dt.map b := by
  have he : (a : T → H) = b ∘ (a.trans b.symm) := by
    funext x
    exact (b.apply_symm_apply (a x)).symm
  have hb : Measurable (b : T → H) := b.continuous.measurable
  have ha : Measurable (a.trans b.symm : T → T) := (a.trans b.symm).continuous.measurable
  rw [he, ← Measure.map_map hb ha, haut]

variable {R X Y : Type*} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [MeasurableSpace R] [BorelSpace R] [MulAction R X] (dr : Measure R)
    (f : X → Y) (hf : Function.Injective f) (u : X → ℂ) (v : Y → ℂ)
    (hu : ∀ x, u x = v (f x))

include haut hf hu in
/-- Push an ordinary quotient measure to new coordinates, using any stabilizer
identification from a group whose automorphisms preserve the given measure. -/
theorem ordinary {S : Type*} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
    [MeasurableSpace S] [BorelSpace S] [MulAction S Y] (e : R ≃ₜ* S)
    (he : ∀ r x, f (r • x) = e r • f x) (ds : Measure S) (hd : dr.map e = ds)
    (x : X) (y : Y) (hy : f x = y) (a : T ≃ₜ* stabilizer R x) (b : T ≃ₜ* stabilizer S y)
    [MeasurableSpace (LeftQuotient (stabilizer R x))] [BorelSpace (LeftQuotient (stabilizer R x))]
    (m : Measure (LeftQuotient (stabilizer R x)))
    (hm : letI := isMulRightInvariant_map a dt
          IsCompatible (stabilizer R x) dr (dt.map a) m) :
    letI := isMulRightInvariant_map b dt
    letI : MeasurableSpace (LeftQuotient (stabilizer S y)) := borel _
    letI : BorelSpace (LeftQuotient (stabilizer S y)) := ⟨rfl⟩
    ∃ n : Measure (LeftQuotient (stabilizer S y)),
      IsCompatible (stabilizer S y) ds (dt.map b) n ∧
      orbitalIntegral R x m u = orbitalIntegral S y n v := by
  let := isMulRightInvariant_map a dt
  let := isMulRightInvariant_map b dt
  let : MeasurableSpace (LeftQuotient (stabilizer S y)) := borel _
  let : BorelSpace (LeftQuotient (stabilizer S y)) := ⟨rfl⟩
  have h (r : R) : e r ∈ stabilizer S y ↔ r ∈ stabilizer R x := by
    change e r • y = y ↔ r • x = x
    rw [← hy, ← he, hf.eq_iff]
  let E := subgroupContinuousMulEquiv e (stabilizer R x) (stabilizer S y) h
  let Q := unitQuotientEquiv e h
  have hb : (dt.map a).map E = dt.map b := by
    refine (Measure.map_map E.continuous.measurable a.continuous.measurable).trans ?_
    exact same_pushforward dt haut (a.trans E) b
  refine ⟨m.map Q, ?_, ?_⟩
  · have ha := isCompatible_map_equiv e _ _ E (fun _ => rfl) Q (fun _ => rfl) dr (dt.map a) m hm
    simp only [hd, hb] at ha
    exact ha
  · unfold orbitalIntegral
    refine Eq.trans ?_ (integral_map_equiv Q.toMeasurableEquiv (orbitFunction S y v)).symm
    apply integral_congr_ae
    filter_upwards with q
    induction q using Quotient.inductionOn with
    | h r =>
      change u (r⁻¹ • x) = v ((e r)⁻¹ • y)
      rw [hu, he, hy, map_inv]

include haut hf hu in
/-- Use prescribed transporters and the conjugation rule at the target to
construct a normalized family and identify its sum. -/
theorem liftSum {Γ G C : Type*} [Group Γ] [Group G] [MulDistribMulAction Γ G]
    [MulAction Γ Y] [MulAction G Y] [SMulDistribClass Γ G Y]
    [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace (fixedGroup Γ G)] [BorelSpace (fixedGroup Γ G)]
    (y : fixedPoints Γ Y) (hc : ∀ a b : isotropy G y, Commute a b)
    (hcl : IsClosed (isotropy G y : Set G)) (i : T ≃ₜ* stabilizer (fixedGroup Γ G) y.val)
    (e : R ≃ₜ* fixedGroup Γ G) (he : ∀ r x, f (r • x) = e r • f x)
    (ds : Measure (fixedGroup Γ G)) (hd : dr.map e = ds)
    [Finite C] [Finite (RationalClasses G y)] (p : C → X)
    (E : C ≃ RationalClasses G y) (B : LieClassPoints G y)
    (hp : ∀ c, f (p c) = (B.repr (E c)).val • y.val)
    [∀ c, MeasurableSpace (LeftQuotient (stabilizer R (p c)))]
    [∀ c, BorelSpace (LeftQuotient (stabilizer R (p c)))]
    (m : ∀ c, Measure (LeftQuotient (stabilizer R (p c))))
    (hm : ∀ c, ∃ a : T ≃ₜ* stabilizer R (p c),
      letI := isMulRightInvariant_map a dt
      IsCompatible (stabilizer R (p c)) dr (dt.map a) (m c)) :
    letI := Fintype.ofFinite C
    ∃ A : OrbitalFamily G y,
      IsNormalized G y ((toIsotropy G y).comp i.toMonoidHom) ds dt A ∧
      (∑ c, orbitalIntegral R (p c) (m c) u) = stableOrbitalIntegral G y A v := by
  let := Fintype.ofFinite C
  let := Fintype.ofFinite (RationalClasses G y)
  let b := fun d => i.trans (rationalStabilizerTransport hc (B.repr d))
  let : ∀ d, MeasurableSpace (OrbitQuotient G y (B.repr d)) := fun _ => borel _
  let : ∀ d, BorelSpace (OrbitQuotient G y (B.repr d)) := fun _ => ⟨rfl⟩
  have hh (d : RationalClasses G y) :
      letI := isMulRightInvariant_map (b d) dt
      ∃ n : Measure (OrbitQuotient G y (B.repr d)),
        IsCompatible _ ds (dt.map (b d)) n ∧
        orbitalIntegral R (p (E.symm d)) (m (E.symm d)) u =
          orbitalIntegral (fixedGroup Γ G) ((B.repr d).val • y.val) n v := by
    obtain ⟨a, ha⟩ := hm (E.symm d)
    have h := hp (E.symm d)
    rw [E.apply_symm_apply] at h
    exact ordinary dt haut dr f hf u v hu e he ds hd _ _ h a (b d) _ ha
  choose n hn hv using hh
  refine ⟨⟨B.repr, B.class_repr, fun _ => borel _, n⟩, ?_, ?_⟩
  · intro d
    exact ⟨isClosed_rationalStabilizer (B.repr d) hcl, ⟨rfl⟩, b d, fun _ => rfl, hn d⟩
  · unfold stableOrbitalIntegral
    symm
    exact Fintype.sum_equiv E.symm _ _ (fun d => (hv d).symm)

end Langlands.Endoscopy.Weighted.LieSection
