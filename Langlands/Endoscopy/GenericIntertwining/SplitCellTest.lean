import Langlands.Endoscopy.GenericIntertwining.CompactDifference
import Langlands.Endoscopy.GenericIntertwining.RankOneRestriction
import Langlands.Endoscopy.SL2JacquetProof

/-! # Computing the continued Jacquet test in split root coordinates -/

noncomputable section
open MeasureTheory

namespace Langlands.Endoscopy.GenericIntertwining

open GroupScheme.SplitExistence HarmonicAnalysis SL2

variable {H : Type*} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] [MeasurableSpace H]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {U K : Subgroup H}
    {D : Parabolic H} {c : JacquetCell U} {χ : U →* ℂˣ}
    {F : Type*} [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
    {ψ : UnitaryAdditiveCharacter F} {dx : AdditiveHaarMeasure F} {ι : G F →* H}

/-- The split root parametrizes the whole integration domain and carries
the prescribed measure and Whittaker character. -/
structure SplitCell (c : JacquetCell U) (χ : U →* ℂˣ) (ι : G F →* H)
    (ψ : UnitaryAdditiveCharacter F) (dx : AdditiveHaarMeasure F) where
  continuous : Continuous ι
  long : c.long = ι sl2Weyl
  root : F → c.domain
  onto : Function.Surjective root
  coordinate : ∀ t, (root t : H) = ι (sl2Upper t)
  measure : MeasurePreserving root dx.measure c.μ
  character : ∀ t, (χ (Subgroup.inclusion c.le (root t)) : ℂ) = ψ.complex t

/-- Restriction of the normalized parabolic action to the upper Borel
followed by the inducing functional. -/
structure SplitWeight (D : Parabolic H) (π : Representation ℂ D.M V)
    (ω : Module.Dual ℂ V) (ι : G F →* H) (η : Quasicharacter F) (s : ℂ) : Prop where
  mem : ∀ a : Fˣ, ∀ b : F, ι (sl2Diag a * sl2Upper b) ∈ D.P
  weight : ∀ (a : Fˣ) (b : F) (v : V),
    ω (twist D.half.toMonoidHom (π.comp D.split.projection)
      ⟨_, mem a b⟩ v) = (η a : ℂ) * TateRecovery.absPower a (s + 1) * ω v

variable {π : Representation ℂ D.M V} {ω : Module.Dual ℂ V}
    {η : Quasicharacter F} {s : ℂ}

omit [MeasurableSpace H] [MeasurableSpace F] [BorelSpace F] in
theorem SplitWeight.section_of (h : SplitWeight D π ω ι η s) (hi : Continuous ι)
    (f : D.sections π) : IsSection η s (fun g => ω (D.eval π f (ι g))) := by
  apply (isSection_iff _ _ _).mpr
  constructor
  · intro a b g
    rw [map_mul]
    exact (congrArg ω (f.1.2 ⟨_, h.mem a b⟩ (ι g))).trans (h.weight a b _)
  · obtain ⟨O, hO⟩ := f.property
    refine ⟨O.comap ι hi, fun k g => ?_⟩
    rw [map_mul]
    exact congrArg ω (congrFun (congrArg Subtype.val (hO ⟨ι k, k.property⟩)) (ι g))

namespace SplitCell

variable (r : SplitCell c χ ι ψ dx)

def shift (t : F) : U := Subgroup.inclusion c.le (r.root t)

omit [LocallyCompactSpace H] [NonarchimedeanGroup H] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [BorelSpace F] in
theorem point (b : F) : c.long⁻¹ * (r.root b : H) = ι (chart b) := by
  rw [r.long, r.coordinate, chart, map_mul, map_inv]

omit [BorelSpace F] in
theorem compact_difference (hw : SplitWeight D π ω ι η s) (f : D.sections π) (t : F) :
    HasCompactSupport (c.integrand χ D π ω (D.difference π (r.shift t) f)) := by
  have hf := hw.section_of r.continuous f
  obtain ⟨φ, -, hφ⟩ := exists_difference_chart (family F η) hf t
  have hr : Continuous r.root := by
    apply continuous_induced_rng.mpr
    exact (r.continuous.comp continuous_sl2Upper).congr (fun b => (r.coordinate b).symm)
  refine HasCompactSupport.intro ((SchwartzBruhat.hasCompactSupport φ).isCompact.image hr) ?_
  intro n hn
  obtain ⟨b, rfl⟩ := r.onto n
  have hzero : φ b = 0 := by
    by_contra hb
    exact hn (Set.mem_image_of_mem r.root (subset_tsupport _ hb))
  have he := (hφ b).trans hzero
  change ω (D.eval π f (ι (chart b))) - ω (D.eval π f (ι (chart b * sl2Upper t))) = 0 at he
  have hu : (r.shift t : H) = ι (sl2Upper t) := r.coordinate t
  rw [JacquetCell.integrand, Parabolic.difference_eval, r.point, hu, ← map_mul,
    map_sub, sub_eq_zero.mp he, sub_self, zero_mul]

variable {M : Type*} [Group M] [TopologicalSpace M] {ρ : Representation ℂ M V}
    {N N' : Subgroup H} {w : H} [MeasurableSpace (WeylQuotient N N' w)]
    {ξ : Measure (WeylQuotient N N' w)} {v : G F}
    {a : RankOneChart N N' w ξ v sl2Upper dx.measure} {ℓ : SmoothDual ρ}

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [BorelSpace F] in
theorem jacquetValue (r : SplitCell c χ a.ι ψ dx)
    {f : D.sections π} {z : ℂ} (hf : c.HasIntegral χ D π ℓ.val f z) :
    a.JacquetValue ℓ sl2Weyl (fun b => ψ.complex (-b)) (D.eval π f) z := by
  have hi : Integrable (fun n : c.domain => ℓ.val (D.eval π f ((a.ι sl2Weyl)⁻¹ * (n : H))) *
      (χ (Subgroup.inclusion c.le n) : ℂ)⁻¹) c.μ := by
    rw [← r.long]
    exact hf.1
  have h := a.jacquet ℓ r.root r.measure r.coordinate
    (fun n => (χ (Subgroup.inclusion c.le n) : ℂ)⁻¹) sl2Weyl (D.eval π f) hi
  have e (b : F) : (χ (Subgroup.inclusion c.le (r.root b)) : ℂ)⁻¹ = ψ.complex (-b) := by
    rw [r.character, AddChar.map_neg_eq_inv]
  simp only [e] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← r.long]
  exact hf.2

variable [BorelSpace H] {I : Type*} [Fintype I] {L : D.M →* Multiplicative (I → ℤ)}
    {q : ℝ} {b : ℂ → I → ℂ} {π₀ : Representation ℂ D.M V}
    {τ : ℂ → Representation ℂ D.M V} {Ω : ∀ z, Whittaker.functionals U χ (D.ind (τ z))}
    {S B : Set ℂ}

omit [BorelSpace F] in
theorem targetValue (r : SplitCell c χ a.ι ψ dx)
    (h : c.Continues χ D K τ ℓ.val Ω S B)
    (hτ : τ = fun z => unramifiedTwist π₀ L q (b z))
    (hb : ∀ i, AnalyticOnNhd ℂ (fun z => b z i) Set.univ)
    (ht : D.toLevi.HasFlatExtensions K τ) {z : ℂ} (hz : z ∈ S)
    (hw : SplitWeight D (τ z) ℓ.val a.ι η s) (f : D.sections (τ z)) (t : F) :
    a.JacquetValue ℓ sl2Weyl (fun x => ψ.complex (-x))
      (fun g => D.eval (τ z) f (g * a.ι (sl2Upper t)) - D.eval (τ z) f g)
      ((ψ.complex t - 1) * (Ω z).val f) := by
  have hI := h.difference_integral hτ hb ht hz (r.shift t) f (r.compact_difference hw f t)
  have hχ : (χ (r.shift t) : ℂ) = ψ.complex t := r.character t
  rw [hχ] at hI
  have e : D.eval (τ z) (D.difference _ (r.shift t) f) =
      fun g => D.eval (τ z) f (g * a.ι (sl2Upper t)) - D.eval (τ z) f g := by
    funext g
    rw [Parabolic.difference_eval, show (r.shift t : H) = _ from r.coordinate t]
  rw [← e]
  exact r.jacquetValue hI

end SplitCell
end Langlands.Endoscopy.GenericIntertwining
