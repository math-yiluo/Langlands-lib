import Langlands.Endoscopy.EllipticSL2.CentralTests

/-! # Regular stable integrals as a family of functionals on SL₂ tests -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.HarmonicAnalysis Langlands.LocalField

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance] torus_isTopologicalGroup torus_compact sl2_locallyCompact
  sl2_secondCountable orbitBorel
attribute [local instance high] torusTopology orbitMeasurable

section Functionals

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F]
  [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))] (μ : Measure (SL(2, F)))

/-- The stable elliptic sums with torus mass one and regular split orbital
integrals with arbitrary compatible quotient measures. -/
def IsRegularStableFunctional (L : (SL(2, F) → ℂ) → ℂ) : Prop :=
  (∃ (d : F) (_ : Fact (¬ IsSquare d)) (z : Torus d) (u : Fˣ),
    z.val.val.im ≠ 0 ∧ u ∉ normSubgroup d ∧ L = ellipticSum μ u z) ∨
  ∃ (δ : SL(2, F)) (r : Fˣ), (r : F) ≠ ↑r⁻¹ ∧ δ.val.trace = (r : F) + ↑r⁻¹ ∧
    ∃ (dc : Measure (orbitCentralizer δ)) (_ : dc.IsHaarMeasure) (_ : dc.IsMulRightInvariant)
      (ν : Measure (orbitQuotient δ)), IsCompatible (orbitCentralizer δ) μ dc ν ∧
        L = orbitalIntegral δ ν

/-- Separate the subgroup from the element so that equality of centralizers
can transport the compatible measures and all the integrals at once. -/
private def realizesOrbit (H : Subgroup (SL(2, F))) (δ : SL(2, F)) (L : (SL(2, F) → ℂ) → ℂ) : Prop :=
  letI : MeasurableSpace (LeftQuotient H) := borel _
  letI : BorelSpace (LeftQuotient H) := ⟨rfl⟩
  ∃ (dc : Measure H) (_ : dc.IsHaarMeasure) (_ : dc.IsMulRightInvariant)
    (ν : Measure (LeftQuotient H)), IsCompatible H μ dc ν ∧
      ∀ f, ∃ g : LeftQuotient H → ℂ, (∀ x, g (Quotient.mk _ x) = f (x⁻¹ * δ * x)) ∧
        L f = ∫ q, g q ∂ν

variable {μ} {L : (SL(2, F) → ℂ) → ℂ}

omit [ProperSpace F] in
theorem IsRegularStableFunctional.neg (h : IsRegularStableFunctional μ L) :
    IsRegularStableFunctional μ (fun f => L (fun x => f (-x))) := by
  rcases h with ⟨d,hd,z,u,hz,hu,rfl⟩ | ⟨δ,r,hr,ht,dc,hd,hi,ν,hw,rfl⟩
  · left
    refine ⟨d,hd,torusMinusOne d * z,u,?_,hu,?_⟩
    · rw [torusMinusOne_mul_val, QuadraticAlgebra.im_neg, neg_ne_zero]
      exact hz
    · funext f
      simp only [ellipticSum, orbitRep_torusMinusOne_mul, groupOrbit_neg]
  · right
    refine ⟨-δ,-r,?_,?_,?_⟩
    · simpa only [inv_neg, Units.val_neg, ne_eq, neg_inj] using hr
    · rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, ht, inv_neg, Units.val_neg,
        Units.val_neg, neg_add]
    · let M := fun f : SL(2, F) → ℂ => orbitalIntegral δ ν (fun x => f (-x))
      have hc : orbitCentralizer (-δ) = orbitCentralizer δ := by
        ext x
        change x⁻¹ * (-δ) * x = -δ ↔ x⁻¹ * δ * x = δ
        rw [mul_neg, neg_mul, neg_inj]
      have hm : realizesOrbit μ (orbitCentralizer (-δ)) (-δ) M := by
        rw [hc]
        refine ⟨dc,hd,hi,ν,hw,fun f => ⟨twistedOrbitFunction (MonoidHom.id _) δ
          (fun x => f (-x)),?_,rfl⟩⟩
        intro x
        rw [mul_neg, neg_mul]
        rfl
      obtain ⟨dc',hd',hi',ν',hw',hM⟩ := hm
      refine ⟨dc',hd',hi',ν',hw',?_⟩
      funext f
      obtain ⟨g,hg,he⟩ := hM f
      have heq : g = twistedOrbitFunction (MonoidHom.id _) (-δ) f := by
        funext q
        induction q using Quotient.inductionOn with
        | _ x => exact hg x
      rw [heq] at he
      exact he

variable [μ.IsHaarMeasure]

theorem IsRegularStableFunctional.add_smul (h : IsRegularStableFunctional μ L)
    {f g : SL(2, F) → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) (a b : ℂ) :
    L (a • f + b • g) = a * L f + b * L g := by
  rcases h with ⟨d,hd,z,u,hz,_,rfl⟩ | ⟨δ,r,hr,ht,dc,hd,hi,ν,hw,rfl⟩
  · have he (i : Bool) : groupOrbit μ (a • f + b • g) (orbitRep z u i) =
        a * groupOrbit μ f (orbitRep z u i) + b * groupOrbit μ g (orbitRep z u i) := by
      simp only [groupOrbit, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_add ((integrable_groupOrbit μ hz u i hf hfc).const_mul a)
        ((integrable_groupOrbit μ hz u i hg hgc).const_mul b), integral_const_mul, integral_const_mul]
    simp only [ellipticSum, he]
    ring
  · have := hw.regular.toIsFiniteMeasureOnCompacts
    have he : twistedOrbitFunction (MonoidHom.id _) δ (a • f + b • g) =
        fun q => a * twistedOrbitFunction (MonoidHom.id _) δ f q +
          b * twistedOrbitFunction (MonoidHom.id _) δ g q := by
      funext q
      induction q using Quotient.inductionOn with
      | _ x => rfl
    unfold orbitalIntegral twistedOrbitalIntegral
    rw [he, integral_add ((integrable_splitOrbit hr ht hf hfc).const_mul a)
      ((integrable_splitOrbit hr ht hg hgc).const_mul b), integral_const_mul, integral_const_mul]

variable [CharZero F]

omit [μ.IsHaarMeasure] in
theorem stableIntegral_eq_div {d : F} [Fact (¬ IsSquare d)] [MeasurableSpace (Torus d)]
    (K : Type) [Field K] [Algebra F K] [IsGalois F K] [IsAlgClosed K]
    (hl : LocalClasses d) {z : Torus d} (hz : z.val.val.im ≠ 0) {u : Fˣ} (hu : u ∉ normSubgroup d)
    {dt : Measure (Torus d)} {ν : OrbitMeasures z u} (hν : CompatibleOrbits μ dt ν)
    {f : SL(2, F) → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Geometric.stableIntegral K ν f hl hz hu = ellipticSum μ u z f / (dt.real Set.univ : ℂ) := by
  rw [Geometric.stableIntegral_eq, hν.orbitValue_eq hz hf hfc,
    hν.orbitValue_eq hz hf hfc, ← add_div]
  rfl

theorem sameStable_iff_eq_functionals (hl : ∀ d : F, [Fact (¬ IsSquare d)] → LocalClasses d)
    {f g : SL(2, F) → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    ((∀ (K : Type) [Field K] [Algebra F K] [IsGalois F K] [IsAlgClosed K]
      (d : F) [Fact (¬ IsSquare d)] [MeasurableSpace (Torus d)]
      (z : Torus d) (hz : z.val.val.im ≠ 0) (u : Fˣ) (hu : u ∉ normSubgroup d)
      (dt : Measure (Torus d)) (ν : OrbitMeasures z u), CompatibleOrbits μ dt ν →
        Geometric.stableIntegral K ν f (hl d) hz hu =
          Geometric.stableIntegral K ν g (hl d) hz hu) ∧
    ∀ (δ : SL(2, F)) (r : Fˣ), (r : F) ≠ ↑r⁻¹ → δ.val.trace = (r : F) + ↑r⁻¹ →
      ∀ (dc : Measure (orbitCentralizer δ)) [dc.IsHaarMeasure] [dc.IsMulRightInvariant]
        (ν : Measure (orbitQuotient δ)), IsCompatible (orbitCentralizer δ) μ dc ν →
          orbitalIntegral δ ν f = orbitalIntegral δ ν g) ↔
    ∀ L, IsRegularStableFunctional μ L → L f = L g := by
  constructor
  · rintro ⟨hell,hs⟩ L (⟨d,hd,z,u,hz,hu,rfl⟩ | ⟨δ,r,hr,ht,dc,hd,hi,ν,hw,rfl⟩)
    · let _ := borel (Torus d)
      let _ : BorelSpace (Torus d) := ⟨rfl⟩
      have := torusProbability_haar (d := d)
      have := torusProbability_probability (d := d)
      obtain ⟨ν,hν⟩ := exists_compatibleOrbits hz u μ (torusProbability d)
      have he := hell (AlgebraicClosure F) d z hz u hu (torusProbability d) ν hν
      rw [stableIntegral_eq_div _ _ hz hu hν hf hfc, stableIntegral_eq_div _ _ hz hu hν hg hgc] at he
      simpa using he
    · exact hs δ r hr ht dc ν hw
  · intro h
    constructor
    · intro K _ _ _ _ d hd _ z hz u hu dt ν hν
      rw [stableIntegral_eq_div _ _ hz hu hν hf hfc, stableIntegral_eq_div _ _ hz hu hν hg hgc,
        h _ (.inl ⟨d,hd,z,u,hz,hu,rfl⟩)]
    · intro δ r hr ht dc hd hi ν hw
      exact h _ (.inr ⟨δ,r,hr,ht,dc,hd,hi,ν,hw,rfl⟩)

end Functionals

end Langlands.Endoscopy.EllipticSL2

