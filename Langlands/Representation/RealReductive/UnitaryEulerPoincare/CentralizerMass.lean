import Langlands.Representation.RealReductive.UnitaryTorusMass
import Langlands.Representation.RealReductive.UnitaryCartan.MeasureTransport
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs
import Langlands.Representation.RealReductive.UnitaryEulerPoincare.EllipticPoints

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.UnitaryEulerPoincare

open MeasureTheory MeasureTheory.Measure Filter _root_.Topology Set Langlands.Shimura
  Langlands.TraceFormula Langlands.Shimura.KottwitzReal
open scoped Real

section TorusMass

variable (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) (p : ι → ℕ)

local instance twoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- **Mass of the centralizer of a regular torus point**, for any Borel measurable structure
on the centralizer: a Haar measure with trace density `c` has `c > 0` and total mass
`c (2π)^{|ι| n}`. -/
theorem pos_and_univ_of_hasTraceDensity {θ : TorusAngles ι n} (hθ : vandermonde ι n θ ≠ 0)
    [mK : MeasurableSpace (pointCentralizer ι n p (torusPoint ι n p θ))]
    [BorelSpace (pointCentralizer ι n p (torusPoint ι n p θ))]
    (μ : Measure (pointCentralizer ι n p (torusPoint ι n p θ))) [IsHaarMeasure μ] {c : ℝ}
    (hdens : HasTraceDensity ι n μ (fun h => unitaryMatrices ι n p h.1)
      (centralizerLie ι n p (unitaryMatrices ι n p (torusPoint ι n p θ))) c) :
    0 < c ∧ μ Set.univ = ENNReal.ofReal (c * (2 * π) ^ (Fintype.card ι * n)) := by
  let K := pointCentralizer ι n p (torusPoint ι n p θ)
  set N := Fintype.card ι * n
  let e := torusCoordinatesHomeomorph ι n p hθ
  have : CompactSpace K := e.compactSpace
  have : SecondCountableTopology K := e.symm.secondCountableTopology
  let me := e.toMeasurableEquiv
  let ν : Measure K := Measure.map me volume
  have hνapply : ∀ A, ν A = volume (torusCoordinates ι n p θ ⁻¹' A) := fun A => me.map_apply A
  have : IsFiniteMeasure ν := ⟨by rw [hνapply]; exact measure_lt_top _ _⟩
  have : IsMulLeftInvariant ν := by
    constructor
    intro g
    obtain ⟨y, rfl⟩ := e.surjective g
    ext A hA
    rw [Measure.map_apply (measurable_const_mul _) hA, hνapply, hνapply]
    have : torusCoordinates ι n p θ ⁻¹' ((fun h => e y * h) ⁻¹' A) =
        (fun x => y + x) ⁻¹' (torusCoordinates ι n p θ ⁻¹' A) := by
      ext x
      simp only [Set.mem_preimage]
      rw [torusCoordinates_add]
      rfl
    rw [this, measure_preimage_add]
  have hscal := isMulLeftInvariant_eq_smul ν μ
  set s := haarScalarFactor ν μ
  have hνs : ∀ A, ν A = s * μ A := fun A => by
    conv_lhs => rw [hscal]
    exact Measure.nnreal_smul_coe_apply _ _ _
  have hνuniv : ν Set.univ = ENNReal.ofReal ((2 * π) ^ N) := by
    rw [hνapply, Set.preimage_univ, volume_univ_addCircle_pi ι n]
  have hs0 : s ≠ 0 := by
    intro h0
    have h := hνs Set.univ
    rw [hνuniv, h0, ENNReal.coe_zero, zero_mul, ENNReal.ofReal_eq_zero] at h
    exact absurd h (not_le.2 (pow_pos Real.two_pi_pos _))
  have hspos : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs0)
  have htoReal : ∀ A, (ν A).toReal = s * (μ A).toReal := fun A => by
    rw [hνs, ENNReal.toReal_mul, ENNReal.coe_toReal]
  let S : ℝ → Set K := fun ε =>
    (fun h : K => unitaryMatrices ι n p h.1) ⁻¹'
      ((fun X : centralizerLie ι n p (angleMatrices ι n θ) =>
        NormedSpace.exp (X : ProductMatrices ι n)) ''
        {X | ∀ i, |(torusAngleBasis ι n p hθ).repr X i| < ε})
  have hS : ∀ ε, 0 < ε → ε ≤ π → (μ (S ε)).toReal /
      (2 * ε) ^ Module.finrank ℝ (centralizerLie ι n p (angleMatrices ι n θ)) = (s : ℝ)⁻¹ := by
    intro ε hε hεπ
    rw [show (2 * ε) ^ Module.finrank ℝ (centralizerLie ι n p (angleMatrices ι n θ)) =
      (2 * ε) ^ N by rw [finrank_centralizerLie_angleMatrices ι n p hθ]]
    have h := htoReal (S ε)
    rw [hνapply, torusCoordinates_preimage ι n p hθ hεπ, volume_pi_ball_addCircle ι n hε hεπ,
      ENNReal.toReal_ofReal (pow_nonneg (by linarith) _)] at h
    have h2 : (0 : ℝ) < (2 * ε) ^ N := pow_pos (by linarith) _
    rw [div_eq_iff h2.ne', h]
    field_simp
  have hd : Tendsto (fun ε : ℝ => (μ (S ε)).toReal /
      (2 * ε) ^ Module.finrank ℝ (centralizerLie ι n p (angleMatrices ι n θ)))
      (𝓝[>] 0) (𝓝 c) := by
    have h := hdens (torusAngleBasis ι n p hθ)
    erw [abs_det_trace_torusAngleBasis ι n p hθ, Real.sqrt_one, mul_one] at h
    exact h
  have hlim : Tendsto (fun ε : ℝ => (μ (S ε)).toReal /
      (2 * ε) ^ Module.finrank ℝ (centralizerLie ι n p (angleMatrices ι n θ)))
      (𝓝[>] 0) (𝓝 (s : ℝ)⁻¹) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
    exact (hS ε hε.1 hε.2.le).symm
  have hc : c = (s : ℝ)⁻¹ := tendsto_nhds_unique hd hlim
  have hfin : μ Set.univ ≠ ⊤ := (isCompact_univ.measure_lt_top).ne
  refine ⟨hc ▸ inv_pos.2 hspos, ?_⟩
  rw [← ENNReal.ofReal_toReal hfin]
  congr 1
  have h := htoReal Set.univ
  rw [hνuniv, ENNReal.toReal_ofReal (pow_nonneg Real.two_pi_pos.le _)] at h
  have h3 : (μ Set.univ).toReal = (s : ℝ)⁻¹ * (2 * π) ^ N := by
    rw [h]
    field_simp
  rw [h3, ← hc]

end TorusMass

section Density

variable {n : ℕ}

/-- For the single factor `Unit`, the trace densities of `HarrisClozelRealPlaceInputs` and of
`UnitaryCartan` agree. -/
theorem hasTraceDensity_iff {H : Type*} [MeasurableSpace H] (μ : Measure H)
    (mat : H → ClozelRealPlace.MatrixAlgebra n) (V : Submodule ℝ (ClozelRealPlace.MatrixAlgebra n))
    (c : ℝ) :
    ClozelRealPlace.HasTraceDensity μ mat V c ↔ HasTraceDensity Unit n μ mat V c := by
  unfold ClozelRealPlace.HasTraceDensity HasTraceDensity
  simp only [Fintype.sum_unique]

/-- Transport of a trace density along a homeomorphism that conjugates the matrices by a unit. -/
theorem hasTraceDensity_map_unitsConj {H H' : Type*} [TopologicalSpace H] [MeasurableSpace H]
    [BorelSpace H] [TopologicalSpace H'] [MeasurableSpace H'] [BorelSpace H']
    {μ : Measure H} {mat : H → ClozelRealPlace.MatrixAlgebra n}
    {mat' : H' → ClozelRealPlace.MatrixAlgebra n}
    {V V' : Submodule ℝ (ClozelRealPlace.MatrixAlgebra n)} {c : ℝ}
    (hμ : ClozelRealPlace.HasTraceDensity μ mat V c) (φ : H ≃ₜ H')
    (u : ClozelRealPlace.ComplexGroup n)
    (hV : V.map (unitsConjAlgEquiv u).toLinearMap = V')
    (hmat : ∀ h, mat' (φ h) = unitsConjAlgEquiv u (mat h)) :
    ClozelRealPlace.HasTraceDensity (μ.map φ) mat' V' c := by
  rw [hasTraceDensity_iff] at hμ ⊢
  refine HasTraceDensity.map_of_algEquiv hμ φ (unitsConjAlgEquiv u) hV hmat fun X Y => ?_
  simpa only [unitsConjAlgEquiv_apply, inv_inv] using
    productMatrixTraceForm_units_conj (u⁻¹) X Y

end Density

section UnitaryMass

attribute [local instance] ClozelRealPlace.complexGroup_borelSpace

variable {n : ℕ}

/-- An involution of `M_n(ℂ)` given by `X ↦ J X^* J` is the one-factor signature involution of
`UnitaryCartan`. -/
theorem eq_productUnitaryInvolution {p : ℕ}
    (σ : AlgebraInvolution ℝ (ClozelRealPlace.MatrixAlgebra n))
    (hσ : ∀ X : ClozelRealPlace.MatrixAlgebra n,
      σ X () = signatureMatrix n p * star (X ()) * signatureMatrix n p) :
    σ = productUnitaryInvolution Unit n (fun _ => p) := by
  obtain ⟨l, h1, h2, h3⟩ := σ
  have hl : l = (productUnitaryInvolution Unit n (fun _ => p)).linear := by
    refine LinearMap.ext fun X => funext fun u => ?_
    cases u
    exact hσ X
  subst hl
  rfl

/-- The centralizer Lie algebras of `HarrisClozelRealPlaceInputs` and `UnitaryCartan` agree. -/
theorem unitaryCentralizerLie_eq_skewCommutant {p : ℕ} (g : ClozelRealPlace.MatrixAlgebra n) :
    ClozelRealPlace.unitaryCentralizerLie (productUnitaryInvolution Unit n (fun _ => p)) g =
      skewCommutant (productUnitaryInvolution Unit n (fun _ => p)) g := by
  ext X
  rw [ClozelRealPlace.unitaryCentralizerLie, Submodule.mem_inf, LinearMap.mem_ker,
    Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff]
  change (X + productUnitaryInvolution Unit n (fun _ => p) X = 0 ∧
      ∀ h ∈ ({g} : Set (ClozelRealPlace.MatrixAlgebra n)), h * X = X * h) ↔
    productUnitaryInvolution Unit n (fun _ => p) X = -X ∧ X * g = g * X
  rw [add_comm, add_eq_zero_iff_eq_neg]
  simp only [mem_singleton_iff, forall_eq]
  exact and_congr_right fun _ => eq_comm

local notation "P" p:max => productUnitaryInvolution Unit n (fun _ => p)

/-- Transport of a Haar measure with trace density along conjugation of unitary centralizers;
the total mass is unchanged. -/
theorem centralizer_conj {p : ℕ} (γ x : (P p).unitary)
    {m₁ : MeasurableSpace (twistedCentralizer (MonoidHom.id (P p).unitary) γ)} [BorelSpace (twistedCentralizer (MonoidHom.id (P p).unitary) γ)]
    [MeasurableSpace (twistedCentralizer (MonoidHom.id (P p).unitary) (twistedConj (MonoidHom.id (P p).unitary) x γ))]
    [BorelSpace (twistedCentralizer (MonoidHom.id (P p).unitary) (twistedConj (MonoidHom.id (P p).unitary) x γ))]
    (μ : Measure (twistedCentralizer (MonoidHom.id (P p).unitary) γ)) [IsHaarMeasure μ] {c : ℝ}
    (hμ : ClozelRealPlace.HasTraceDensity μ
      (fun h => (((h : (P p).unitary) : ClozelRealPlace.ComplexGroup n) :
        ClozelRealPlace.MatrixAlgebra n))
      (ClozelRealPlace.unitaryCentralizerLie (P p)
        (((γ : ClozelRealPlace.ComplexGroup n)) : ClozelRealPlace.MatrixAlgebra n)) c) :
    IsHaarMeasure (μ.map (twistedCentralizerConj (MonoidHom.id (P p).unitary) x γ)) ∧
      ClozelRealPlace.HasTraceDensity
        (μ.map (twistedCentralizerConj (MonoidHom.id (P p).unitary) x γ))
        (fun h => (((h : (P p).unitary) : ClozelRealPlace.ComplexGroup n) :
          ClozelRealPlace.MatrixAlgebra n))
        (ClozelRealPlace.unitaryCentralizerLie (P p)
          (((twistedConj (MonoidHom.id (P p).unitary) x γ : (P p).unitary) :
            ClozelRealPlace.ComplexGroup n) : ClozelRealPlace.MatrixAlgebra n)) c ∧
      μ.map (twistedCentralizerConj (MonoidHom.id (P p).unitary) x γ) univ = μ univ := by
  let e := twistedCentralizerConj (MonoidHom.id (P p).unitary) x γ
  have hx : ((x : ClozelRealPlace.ComplexGroup n) : ClozelRealPlace.MatrixAlgebra n) *
      (P p) ((x : ClozelRealPlace.ComplexGroup n) : ClozelRealPlace.MatrixAlgebra n) =
      algebraMap ℝ (ClozelRealPlace.MatrixAlgebra n) ((1 : ℝˣ) : ℝ) := by
    simpa using ((P p).mem_unitary_iff (x : ClozelRealPlace.ComplexGroup n)).mp x.property
  refine ⟨e.isHaarMeasure_map μ, ?_, ?_⟩
  · refine hasTraceDensity_map_unitsConj hμ e.toHomeomorph (x : ClozelRealPlace.ComplexGroup n)
      ?_ fun h => rfl
    simp only [unitaryCentralizerLie_eq_skewCommutant]
    exact map_skewCommutant_unitsConjAlgEquiv (P p) (x : ClozelRealPlace.ComplexGroup n) 1 hx _
  · change (μ.map e.toHomeomorph.toMeasurableEquiv) univ = μ univ
    rw [MeasurableEquiv.map_apply, preimage_univ]

/-- `pos_and_univ_of_hasTraceDensity` for a single factor, at a point equal to a torus point. -/
theorem pos_and_univ_of_eq_torusPoint {p : ℕ} {γ : (P p).unitary} {θ : TorusAngles Unit n}
    (hθ : vandermonde Unit n θ ≠ 0) (hγ : γ = torusPoint Unit n (fun _ => p) θ)
    [MeasurableSpace (twistedCentralizer (MonoidHom.id (P p).unitary) γ)]
    [BorelSpace (twistedCentralizer (MonoidHom.id (P p).unitary) γ)]
    (μ : Measure (twistedCentralizer (MonoidHom.id (P p).unitary) γ)) [IsHaarMeasure μ] {c : ℝ}
    (hμ : ClozelRealPlace.HasTraceDensity μ
      (fun h => (((h : (P p).unitary) : ClozelRealPlace.ComplexGroup n) :
        ClozelRealPlace.MatrixAlgebra n))
      (ClozelRealPlace.unitaryCentralizerLie (P p)
        (((γ : ClozelRealPlace.ComplexGroup n)) : ClozelRealPlace.MatrixAlgebra n)) c) :
    0 < c ∧ μ univ = ENNReal.ofReal (c * (2 * π) ^ n) := by
  subst hγ
  rw [hasTraceDensity_iff] at hμ
  have h := pos_and_univ_of_hasTraceDensity Unit n (fun _ => p) hθ μ hμ
  rwa [Fintype.card_unit, one_mul] at h

theorem isRegularPoint_of_isRegular {p : ℕ} (γ : (P p).unitary)
    (hr : ClozelRealPlace.IsRegular (γ : ClozelRealPlace.ComplexGroup n)) :
    IsRegularPoint Unit n (fun _ => p) γ := fun _ => by
  have h := Polynomial.nodup_roots hr
  exact h

theorem isEllipticPoint_of_isElliptic {p : ℕ} (γ : (P p).unitary)
    (he : ClozelRealPlace.IsElliptic (γ : ClozelRealPlace.ComplexGroup n)) :
    IsEllipticPoint Unit n (fun _ => p) γ := fun _ => by
  intro z hz
  exact he z hz

theorem vandermonde_ne_zero_of_isConj {p : ℕ} {γ : (P p).unitary} {θ : TorusAngles Unit n}
    (hr : ClozelRealPlace.IsRegular (γ : ClozelRealPlace.ComplexGroup n))
    (hθc : IsConj γ (torusPoint Unit n (fun _ => p) θ)) : vandermonde Unit n θ ≠ 0 := by
  rw [← isRegularPoint_torusPoint_iff (p := fun _ => p)]
  have hc : (ClozelRealPlace.matrixOf ((torusPoint Unit n (fun _ => p) θ : (P p).unitary) :
      ClozelRealPlace.ComplexGroup n)).charpoly =
      (ClozelRealPlace.matrixOf (γ : ClozelRealPlace.ComplexGroup n)).charpoly :=
    charpoly_eq_of_isConj (MonoidHom.map_isConj (P p).unitary.subtype hθc)
  have hr' := Polynomial.nodup_roots hr
  rw [← hc] at hr'
  exact fun _ => hr'

/-- The mass of a regular elliptic centralizer for the signature involution itself. -/
theorem unitary_centralizer_mass_signature {p : ℕ} (γ : (P p).unitary)
    (hr : ClozelRealPlace.IsRegular (γ : ClozelRealPlace.ComplexGroup n))
    (he : ClozelRealPlace.IsElliptic (γ : ClozelRealPlace.ComplexGroup n))
    {mK : MeasurableSpace (twistedCentralizer (MonoidHom.id (P p).unitary) γ)} [BorelSpace (twistedCentralizer (MonoidHom.id (P p).unitary) γ)]
    (μ : Measure (twistedCentralizer (MonoidHom.id (P p).unitary) γ)) [IsHaarMeasure μ] {c : ℝ}
    (hμ : ClozelRealPlace.HasTraceDensity μ
      (fun h => (((h : (P p).unitary) : ClozelRealPlace.ComplexGroup n) :
        ClozelRealPlace.MatrixAlgebra n))
      (ClozelRealPlace.unitaryCentralizerLie (P p)
        (((γ : ClozelRealPlace.ComplexGroup n)) : ClozelRealPlace.MatrixAlgebra n)) c) :
    (μ univ).toReal = c * (2 * π) ^ n ∧ 0 < c := by
  obtain ⟨θ, hθc⟩ := exists_isConj_torusPoint (fun _ => p) (isRegularPoint_of_isRegular γ hr)
    (isEllipticPoint_of_isElliptic γ he)
  have hθ : vandermonde Unit n θ ≠ 0 := vandermonde_ne_zero_of_isConj hr hθc
  obtain ⟨x, hx⟩ := isConj_iff.mp hθc
  have hδ : twistedConj (MonoidHom.id (P p).unitary) x⁻¹ γ =
      torusPoint Unit n (fun _ => p) θ := by
    rw [← hx]
    simp only [twistedConj, MonoidHom.id_apply, inv_inv]
  obtain ⟨hH, hD, hU⟩ := centralizer_conj γ x⁻¹ μ hμ
  obtain ⟨hc, hm⟩ := pos_and_univ_of_eq_torusPoint hθ hδ _ hD
  rw [← hU, hm, ENNReal.toReal_ofReal (mul_nonneg hc.le (pow_nonneg Real.two_pi_pos.le _))]
  exact ⟨rfl, hc⟩

/-- **Mass of a regular elliptic centralizer in `U(p, q)`**: for a Haar measure of trace density
`c`, `c > 0` and the total mass is `c (2π)^n`. -/
theorem unitary_centralizer_mass {p : ℕ}
    (σ : AlgebraInvolution ℝ (ClozelRealPlace.MatrixAlgebra n))
    (hσ : ∀ X : ClozelRealPlace.MatrixAlgebra n,
      σ X () = signatureMatrix n p * star (X ()) * signatureMatrix n p)
    (γ : σ.unitary) (hr : ClozelRealPlace.IsRegular (γ : ClozelRealPlace.ComplexGroup n))
    (he : ClozelRealPlace.IsElliptic (γ : ClozelRealPlace.ComplexGroup n))
    (μ : Measure (twistedCentralizer (MonoidHom.id σ.unitary) γ)) [IsHaarMeasure μ] {c : ℝ}
    (hμ : ClozelRealPlace.HasTraceDensity μ
      (fun h => (((h : σ.unitary) : ClozelRealPlace.ComplexGroup n) :
        ClozelRealPlace.MatrixAlgebra n))
      (ClozelRealPlace.unitaryCentralizerLie σ
        (((γ : ClozelRealPlace.ComplexGroup n)) : ClozelRealPlace.MatrixAlgebra n)) c) :
    (μ univ).toReal = c * (2 * π) ^ n ∧ 0 < c := by
  obtain rfl := eq_productUnitaryInvolution σ hσ
  exact unitary_centralizer_mass_signature γ hr he μ hμ

end UnitaryMass

end Langlands.RealReductive.UnitaryEulerPoincare
