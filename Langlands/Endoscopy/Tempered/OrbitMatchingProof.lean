import Langlands.Endoscopy.Tempered.OrbitMatchingStatement

/-! # Cancellation of the discriminant and test dilation factors -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory MeasureTheory.Measure HarmonicAnalysis HarmonicAnalysis.UnitConjugation
  QuotientIntegration MulAction ActionOrbital Filter

universe g h y z f r

namespace OrbitRow
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Y : Type y} [AddCommGroup Y] [Module F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MulAction G Y]
    {e : OpenPartialHomeomorph Y G} {d rank : ℕ} {t : Fˣ} {φ : SchwartzBruhat Y}
    {f : SchwartzBruhat G}

private theorem term_eq (A : OrbitTerm μ Y) (c : A.GroupClass)
    (hc : c.InChartAt e d t) (hf : InChart e (regularDilation d t φ) f) :
    c.integral f =
      (dilationRadius t ^ d / (dilationRadius t ^ 2) ^ Module.finrank F Y) *
        A.integral φ := by
  let := A.space
  let a := dilationRadius t ^ d / (dilationRadius t ^ 2) ^ Module.finrank F Y
  have he : c.functionOnQuotient f = fun q => a * orbitFunction G A.x φ q := by
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
      change f (g⁻¹ * c.γ * g) = a * φ (g⁻¹ • A.x)
      obtain ⟨hh, hx⟩ := hc.2 g
      have hd : regularDilation d t φ (t ^ 2 • (g⁻¹ • A.x)) = a * φ (g⁻¹ • A.x) := by
        change a * φ ((t ^ 2)⁻¹ • (t ^ 2 • (g⁻¹ • A.x))) = _
        rw [inv_smul_smul]
      rw [← hd]
      by_cases h : t ^ 2 • (g⁻¹ • A.x) ∈ e.source
      · rw [← hx h, hf.2.2 _ h]
      · exact (not_ne_iff.mp fun hn => h (hh.mpr (hf.2.1 hn))).trans
          (not_ne_iff.mp fun hn => h (hf.1 hn)).symm
  change (∫ q, c.functionOnQuotient f q ∂A.ν) = _
  rw [he, integral_const_mul]
  rfl

private theorem factor (t : Fˣ) (d rank : ℕ) (w u : ℂ) :
    dilationRadius t ^ d * w *
        (dilationRadius t ^ d / (dilationRadius t ^ 2) ^ (d + rank) * u) =
      ((dilationRadius t ^ 2) ^ rank)⁻¹ * (w * u) := by
  have h : dilationRadius t ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr distribHaarChar_pos.ne')
  rw [pow_add, ← pow_mul, mul_comm 2 d, pow_mul]
  field_simp

/-- The exponent after multiplying by the regular orbital weight depends
only on the codimension. -/
theorem groupValue_eq (A : OrbitRow μ Y) (c : A.Classes)
    (hr : Module.finrank F Y = d + rank)
    (hc : ∀ i, (c i).InChartAt e d t)
    (hf : InChart e (regularDilation d t φ) f) :
    A.groupValue c f = ((dilationRadius t ^ 2) ^ rank)⁻¹ * A.value φ := by
  rw [groupValue, value, LinearMap.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hc i).1, term_eq _ _ (hc i) hf, hr, LinearMap.smul_apply, smul_eq_mul]
  exact factor t d rank _ _

end OrbitRow

theorem orbitMatching : OrbitMatchingStatement.{g,h,y,z,f,r} := by
  intro G _ _ _ _ _ μ _ H _ _ _ _ _ ν _ F _ _ _ _ Y _ _ _ _ _ _ Z _ _ _ _ _ _
    R A B e e' d d' rank t M X X' hr hr' hm hx hx' φ ψ h
  obtain ⟨U, hu, V, hv, hUV⟩ := hm
  filter_upwards [hx φ U hu, hx' ψ V hv] with n hn hn'
  apply hUV (t n) _ _ hn.1 hn'.1
  intro q c c' hc hc'
  rw [(A q).groupValue_eq c hr hc hn.2, (B q).groupValue_eq c' hr' hc' hn'.2, h q]

end Langlands.Endoscopy.Tempered
