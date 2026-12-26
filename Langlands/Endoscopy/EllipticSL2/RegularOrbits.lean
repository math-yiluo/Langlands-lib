import Langlands.Endoscopy.EllipticSL2.TraceFibre

/-! # Testing equality of all regular semisimple orbital integrals of SL₂ -/

noncomputable section

open scoped MatrixGroups QuadraticAlgebra
open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance high] orbitMeasurable torusTopology
attribute [local instance] orbitBorel torus_isTopologicalGroup torus_t2 torus_compact
  sl2_locallyCompact sl2_secondCountable

section Algebra

variable {F : Type} [Field F] [CharZero F]

/-- Either the trace has distinct reciprocal roots over the base, or it comes from a
regular point on the norm-one torus of a nonsquare. -/
theorem regularTrace_cases (s : F) (hs : s ^ 2 ≠ 4) :
    (∃ r : Fˣ, (r : F) ≠ ↑r⁻¹ ∧ s = (r : F) + ↑r⁻¹) ∨
    ∃ e : F, ¬ IsSquare e ∧ ∃ z : Torus e, z.val.val.im ≠ 0 ∧ s = torusTrace z := by
  let a := s / 2
  have ha : s = 2 * a := by dsimp [a]; ring
  by_cases h : IsSquare (a ^ 2 - 1)
  · obtain ⟨b,hb⟩ := h
    have he : (a + b) * (a - b) = 1 := by linear_combination hb
    let r : Fˣ := ⟨a + b, a - b, he, (mul_comm _ _).trans he⟩
    refine .inl ⟨r, ?_, ?_⟩
    · change a + b ≠ a - b
      intro h'
      apply hs
      rw [ha]
      linear_combination 4 * hb + 2 * b * h'
    · change s = a + b + (a - b)
      linear_combination ha
  · let e := a ^ 2 - 1
    let w : Extension e := ⟨a,1⟩
    have hw : w.norm = 1 := by simp [QuadraticAlgebra.norm_def, w, e]; ring
    have hinv : w * star w = 1 := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hw, map_one]
    let x : (Extension e)ˣ := ⟨w,star w,hinv,(mul_comm _ _).trans hinv⟩
    have hx : x ∈ Torus e := by
      apply MonoidHom.mem_ker.mpr
      apply Units.ext
      exact (norm_eq w).trans hw
    refine .inr ⟨e,h,⟨x,hx⟩,one_ne_zero,?_⟩
    rw [torusTrace, trace_embed]
    exact ha

omit [CharZero F] in
theorem splitTrace_regular {s : F} {r : Fˣ} (hr : (r : F) ≠ ↑r⁻¹)
    (hs : s = (r : F) + ↑r⁻¹) : s ^ 2 ≠ 4 := by
  have he : s ^ 2 - 4 = ((r : F) - ↑r⁻¹) ^ 2 := by
    rw [hs]
    linear_combination 4 * r.val_inv
  rw [← sub_ne_zero, he]
  exact pow_ne_zero _ (sub_ne_zero.mpr hr)

theorem orbitRep_regular {d : F} [Fact (¬ IsSquare d)] {z : Torus d} (hz : z.val.val.im ≠ 0)
    (v : Fˣ) (j : Bool) : (orbitRep z v j).val.trace ^ 2 ≠ 4 := by
  have hd : d ≠ 0 := fun h => (Fact.out : ¬ IsSquare d) (h.symm ▸ IsSquare.zero)
  have hm : Matches z (orbitRep z v j) := ⟨hz,orbitRep_trace z v j⟩
  rw [← sub_ne_zero, hm.trace_sq_sub_four]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hd) (pow_ne_zero _ hz)

end Algebra

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F]
  [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))] (μ : Measure (SL(2, F)))

/-- Equality on every regular semisimple matrix for each common compatible quotient measure. -/
def SameRegularOrbits (f g : SL(2, F) → ℂ) : Prop :=
  ∀ δ : SL(2, F), δ.val.trace ^ 2 ≠ 4 →
    ∀ (dc : Measure (orbitCentralizer δ)) [dc.IsHaarMeasure] [dc.IsMulRightInvariant]
      (ν : Measure (orbitQuotient δ)), IsCompatible (orbitCentralizer δ) μ dc ν →
        orbitalIntegral δ ν f = orbitalIntegral δ ν g

variable {μ} {f g : SL(2, F) → ℂ}

omit [ProperSpace F] in
theorem SameRegularOrbits.orbitValue [CharZero F] (h : SameRegularOrbits μ f g)
    {d : F} [Fact (¬ IsSquare d)] [MeasurableSpace (Torus d)] {dt : Measure (Torus d)}
    {z : Torus d} (hz : z.val.val.im ≠ 0) {v : Fˣ} {ν : OrbitMeasures z v}
    (hm : CompatibleOrbits μ dt ν) (j : Bool) :
    orbitValue ν f j = orbitValue ν g j := by
  obtain ⟨dc,hd,hr,_,_,hw⟩ := hm.2 j
  exact h _ (orbitRep_regular hz v j) dc (ν j) hw

omit [ProperSpace F] in
theorem groupOrbit_eq_of_proper {δ : SL(2, F)}
    (hp : IsProperMap (fun x : SL(2, F) => x⁻¹ * δ * x)) (hf : Continuous f) (hfc : HasCompactSupport f)
    {dc : Measure (orbitCentralizer δ)} [dc.IsMulRightInvariant] {ν : Measure (orbitQuotient δ)}
    (hw : IsCompatible (orbitCentralizer δ) μ dc ν) :
    groupOrbit μ f δ = (dc.real Set.univ : ℂ) * orbitalIntegral δ ν f := by
  have hk : HasCompactSupport (fun x : SL(2, F) => f (x⁻¹ * δ * x)) := by
    apply HasCompactSupport.intro (hp.isCompact_preimage hfc)
    intro x hx
    exact (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
  unfold groupOrbit
  rw [← hw.integral_formula (fun x => f (x⁻¹ * δ * x)) (hf.comp hp.continuous) hk,
    quotientAverage_conjugates, integral_smul, Complex.real_smul]
  rfl

omit [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))] in
theorem proper_of_isConj_orbitRep {d : F} [Fact (¬ IsSquare d)] {z : Torus d}
    (hz : z.val.val.im ≠ 0) {v : Fˣ} {j : Bool} {δ : SL(2, F)} (he : IsConj (orbitRep z v j) δ) :
    IsProperMap (fun x : SL(2, F) => x⁻¹ * δ * x) := by
  obtain ⟨c,rfl⟩ := isConj_iff.mp he
  convert (orbitRep_proper hz v j).comp (Homeomorph.mulLeft c⁻¹).isProperMap using 1
  funext x
  change _ = (c⁻¹ * x)⁻¹ * orbitRep z v j * (c⁻¹ * x)
  simp only [mul_inv_rev, inv_inv, mul_assoc]

/-- One presentation of each elliptic square class suffices, with both rational classes. -/
theorem sameRegularOrbits_of_split_of_elliptic [CharZero F] [μ.IsHaarMeasure]
    (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Continuous g) (hgc : HasCompactSupport g)
    {ι : Type*} (d : ι → F) [∀ i, Fact (¬ IsSquare (d i))] (hl : ∀ i, LocalClasses (d i))
    (hd : ∀ e : F, ¬ IsSquare e → ∃ i, IsSquare (e * d i))
    (hs : ∀ (δ : SL(2, F)) (r : Fˣ), (r : F) ≠ ↑r⁻¹ → δ.val.trace = (r : F) + ↑r⁻¹ →
      ∀ (dc : Measure (orbitCentralizer δ)) [dc.IsHaarMeasure] [dc.IsMulRightInvariant]
        (ν : Measure (orbitQuotient δ)), IsCompatible (orbitCentralizer δ) μ dc ν →
          orbitalIntegral δ ν f = orbitalIntegral δ ν g)
    (he : ∀ i (z : Torus (d i)), z.val.val.im ≠ 0 → ∃ v : Fˣ, v ∉ normSubgroup (d i) ∧
      ∀ j : Bool, groupOrbit μ f (orbitRep z v j) = groupOrbit μ g (orbitRep z v j)) :
    SameRegularOrbits μ f g := by
  intro δ hδ dc hdc hr ν hw
  rcases regularTrace_cases _ hδ with ⟨r,hr',ht⟩ | ⟨e,he',w,hw',ht⟩
  · exact hs δ r hr' ht dc ν hw
  have : Fact (¬ IsSquare e) := ⟨he'⟩
  obtain ⟨i,hi⟩ := hd e he'
  obtain ⟨z,hz,htr⟩ := exists_regular_sameTrace hi hw'
  obtain ⟨v,hv,ho⟩ := he i z hz
  let C : matrixClasses z := Quotient.mk _ ⟨δ, ht.trans htr⟩
  obtain ⟨j,hj⟩ := (orbitClass_bijective (hl i) hz hv).2 C
  have hc : IsConj (orbitRep z v j) δ := Quotient.exact hj
  have hp := proper_of_isConj_orbitRep hz hc
  have hcomp : IsCompact (orbitCentralizer δ : Set (SL(2, F))) :=
    hp.isCompact_preimage (isCompact_singleton (x := δ))
  have := isCompact_iff_compactSpace.mp hcomp
  have hm : (dc.real Set.univ : ℂ) ≠ 0 := by exact_mod_cast (measureReal_univ_pos (μ := dc)).ne'
  apply mul_left_cancel₀ hm
  rw [← groupOrbit_eq_of_proper hp hf hfc hw, ← groupOrbit_eq_of_proper hp hg hgc hw,
    ← groupOrbit_isConj μ f hc, ← groupOrbit_isConj μ g hc, ho]

end Langlands.Endoscopy.EllipticSL2
