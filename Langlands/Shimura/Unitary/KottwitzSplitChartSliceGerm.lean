import Langlands.Shimura.Unitary.KottwitzSplitChartSliceMatching
import Langlands.HarmonicAnalysis.UnitConjugation.PowerShiftGermTransfer
import Langlands.Shimura.Unitary.KottwitzSplitChartFieldSliceNorm

/-! # The germ value of matched slice orbital integrals on one factor of a split chart

Let `C` be continuous cyclic coordinates on the factor `R = K_w ⊗[ℚ_p] L` of a split chart,
with field factor `L'`, let `y ∈ GL_n(K_w)` have commutant `O[y]` and let `z ∈ GL_n(R)` have
fixed algebra `S[z]` at its ordered product `ẑ`. Suppose that `O[y] ≅ ∏ A_i` and
`S[z] ≅ ∏ B_i` are products of central simple algebras over local fields `K_i` with common
maximal subfields `T_i`, that one element `κ ∈ ∏ T_i` gives `y` and the cyclic norm of `ẑ`,
and that one matrix `g` conjugates the two embeddings of `∏ T_i` into `M_n(L')`. If test
functions `b_A`, `b_B` on `O[y]` and `S[z]` have equal orbital integrals at matched slice
points near the identity (as produced by `exists_sliceOrbitalMatching`), then the product
elliptic germ identity gives `b_A(0) = ∏ (-1)^{n_i - m_i} b_B(0)`. -/

noncomputable section

open NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange Langlands.HarmonicAnalysis Langlands.JacquetLanglands Langlands.Unramified
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.HarmonicAnalysis.UnitConjugation
open Langlands.CentralSimple

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

local instance subgroupBorelSpace₆ {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (J : Subgroup G) : BorelSpace J :=
  Subtype.borelSpace (· ∈ J)

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

attribute [local instance] padicFieldCharZero splitGeometricBaseAlgebra extensionAlgebraInst
  extensionScalarTowerInst factorAlgebra factorFieldAlgebra factorField_isScalarTower
  heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  factorTopology factor_isModuleTopology factor_isTopologicalRing

variable {D : TestDatum.{u, v, w, uU} c θ nfun j}
variable {q : FinitePlacesAbove K (rationalPrimePlace p)}
variable {e : q.1.adicCompletion K →ₐ[BaseField p] PadicAlgCl p}

namespace SplitChartCyclicFactor

variable (C : SplitChartCyclicFactor D q e)

local notation "F" => PadicField.Carrier (splitPlaceField q)
local notation "L" => PadicField.Carrier (factorField D q e)
local notation "R" =>
  HeightOneSpectrum.adicCompletion K (Subtype.val q) ⊗[BaseField p] D.extension.field.Carrier
local notation "G" => GeneralLinear n L
local notation "H" => GeneralLinear n R
local notation "S[" z "]" => fieldFixedAlgebra C z
local notation "J[" z "]" => fieldUnitEmbedding C z
local notation "O[" y "]" => adjointFixedAlgebra (twistedAdjointAlgEquiv (1 : F ≃ₐ[F] F) y)

/-- The fixed algebra on the field factor is a topological ring. -/
local instance fieldFixedAlgebra_isTopologicalRing₂ (z : H) : IsTopologicalRing (S[z]) :=
  inferInstanceAs (IsTopologicalRing (S[z]).toSubring)

/-- The commutant of a matrix over `K_w` is a topological ring. -/
local instance commutant_isTopologicalRing₂ (y : GeneralLinear n F) : IsTopologicalRing (O[y]) :=
  inferInstanceAs (IsTopologicalRing (O[y]).toSubring)

local notation "I[" y "]" => commutantUnitEmbedding (n := n) (q := q) y

omit [Module.Finite ℚ A] in
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **The germ value of matched slice orbital integrals.** Let `e_A : O[y] ≅ ∏ A_i` and
`e_B : S[z] ≅ ∏ B_i` be continuous ring isomorphisms onto products of central simple algebras
with common subfields `T_i` (embedded by `ι_A`, `ι_B`), carrying `μA`, `μB` to the products of
the reduced-trace unit Haar measures. Let `κ ∈ ∏ T_i` give `y` in `O[y]` and the cyclic norm of
`ẑ` in `S[z]`, and let `g` conjugate the embedding of `∏ T_i` through `S[z]` to the one through
`O[y]`. Suppose that `b_A`, `b_B` have equal orbital integrals at slice points `u_A`, `u_B` near
the identity whenever `g` conjugates the norm of `u_B ẑ` to `u_A y` regular semisimple and the
centralizer measures correspond (the conclusion of `exists_sliceOrbitalMatching`), that `u_A y`
is regular semisimple at the power-shifted slice points of regular torus elements near zero,
and that the orbital integrals on the `A` side converge there. Then
`b_A(0) = ∏ (-1)^{n_i - m_i} b_B(0)`. -/
theorem germ_value_of_sliceOrbitalMatching
    (hGerm : ProductInnerFormEllipticGermIdentityStatement.{v})
    (hShift : PowerShiftTestTransferStatement.{v})
    (z : H) (y : GeneralLinear n F)
    [MeasurableSpace (O[y])ˣ] [BorelSpace (O[y])ˣ]
    [MeasurableSpace (S[z])ˣ] [BorelSpace (S[z])ˣ]
    [MeasurableSpace G] [BorelSpace G]
    (ι : Type v) [Fintype ι] (Kf : ι → Type v) [∀ i, Field (Kf i)] [∀ i, ValuativeRel (Kf i)]
    [∀ i, TopologicalSpace (Kf i)] [∀ i, IsNonarchimedeanLocalField (Kf i)]
    [∀ i, CharZero (Kf i)]
    (Af Bf : ι → Type v) [∀ i, Ring (Af i)] [∀ i, Ring (Bf i)] [∀ i, Algebra (Kf i) (Af i)]
    [∀ i, Algebra (Kf i) (Bf i)] [∀ i, FiniteDimensional (Kf i) (Af i)]
    [∀ i, FiniteDimensional (Kf i) (Bf i)] [∀ i, Algebra.IsCentral (Kf i) (Af i)]
    [∀ i, Algebra.IsCentral (Kf i) (Bf i)] [∀ i, IsSimpleRing (Af i)] [∀ i, IsSimpleRing (Bf i)]
    [∀ i, TopologicalSpace (Af i)] [∀ i, TopologicalSpace (Bf i)]
    [∀ i, IsModuleTopology (Kf i) (Af i)] [∀ i, IsModuleTopology (Kf i) (Bf i)]
    [∀ i, LocallyCompactSpace (Af i)] [∀ i, LocallyCompactSpace (Bf i)]
    [∀ i, T2Space (Af i)] [∀ i, T2Space (Bf i)]
    [∀ i, MeasurableSpace (Af i)] [∀ i, MeasurableSpace (Bf i)]
    [∀ i, BorelSpace (Af i)] [∀ i, BorelSpace (Bf i)]
    [∀ i, MeasurableSpace (Af i)ˣ] [∀ i, MeasurableSpace (Bf i)ˣ]
    [∀ i, BorelSpace (Af i)ˣ] [∀ i, BorelSpace (Bf i)ˣ]
    [MeasurableSpace (∀ i, Af i)ˣ] [MeasurableSpace (∀ i, Bf i)ˣ]
    [BorelSpace (∀ i, Af i)ˣ] [BorelSpace (∀ i, Bf i)ˣ]
    [∀ i, IsTopologicalRing (Af i)] [∀ i, IsTopologicalRing (Bf i)]
    (na nb : ι → ℕ) (Df : ι → Type v) [∀ i, DivisionRing (Df i)] [∀ i, Algebra (Kf i) (Df i)]
    (hA : ∀ i, Nonempty (Af i ≃ₐ[Kf i] Matrix (Fin (na i)) (Fin (na i)) (Kf i)))
    (hB : ∀ i, Nonempty (Bf i ≃ₐ[Kf i] Matrix (Fin (nb i)) (Fin (nb i)) (Df i)))
    (hdeg : ∀ i, reducedDegree (Kf i) (Bf i) = na i)
    (Tf : ι → Type v) [∀ i, Field (Tf i)] [∀ i, Algebra (Kf i) (Tf i)]
    [∀ i, FiniteDimensional (Kf i) (Tf i)] [∀ i, TopologicalSpace (Tf i)]
    [∀ i, IsModuleTopology (Kf i) (Tf i)] [MeasurableSpace (∀ i, Tf i)ˣ]
    [BorelSpace (∀ i, Tf i)ˣ]
    (hT : ∀ i, Module.finrank (Kf i) (Tf i) = na i)
    (iA : ∀ i, Tf i →ₐ[Kf i] Af i) (iB : ∀ i, Tf i →ₐ[Kf i] Bf i)
    (ψ : ∀ i, UnitaryAdditiveCharacter (Kf i))
    [∀ i, SigmaFinite (reducedTraceUnitHaar (Kf i) (Af i) (ψ i))]
    [∀ i, SigmaFinite (reducedTraceUnitHaar (Kf i) (Bf i) (ψ i))]
    (μT : Measure (∀ i, Tf i)ˣ) [μT.IsHaarMeasure]
    (eA : O[y] ≃+* ∀ i, Af i) (heA : Continuous eA) (heA' : Continuous eA.symm)
    (eB : S[z] ≃+* ∀ i, Bf i) (heB : Continuous eB) (heB' : Continuous eB.symm)
    (μA : Measure (O[y])ˣ) (μB : Measure (S[z])ˣ)
    (hμA : (μA.map (Units.map eA.toMonoidHom)).map MulEquiv.piUnits =
      Measure.pi (fun i => reducedTraceUnitHaar (Kf i) (Af i) (ψ i)))
    (hμB : (μB.map (Units.map eB.toMonoidHom)).map MulEquiv.piUnits =
      Measure.pi (fun i => reducedTraceUnitHaar (Kf i) (Bf i) (ψ i)))
    (hd : 0 < C.degree)
    (VA : Set (O[y])) (hVA : VA ∈ 𝓝 0) (VB : Set (S[z])) (hVB : VB ∈ 𝓝 0)
    (bA : SchwartzBruhat (O[y])) (bB : SchwartzBruhat (S[z]))
    (hm : ∀ (uA : (O[y])ˣ) (uB : (S[z])ˣ), uA.val - 1 ∈ VA → uB.val - 1 ∈ VB →
      ∀ g : G, g⁻¹ * cyclicNorm C.frobenius C.degree (J[z] uB * C.orderedProduct z) * g =
          baseChange F L n (I[y] uA * y) →
        JacquetLanglands.IsRegularSemisimple (I[y] uA * y) →
        ∀ (μCA : Measure (conjugationCentralizer (uA.val - 1))) [μCA.IsHaarMeasure]
          [μCA.IsMulRightInvariant]
          (μCB : Measure (conjugationCentralizer (uB.val - 1))) [μCB.IsHaarMeasure]
          [μCB.IsMulRightInvariant]
          (νA : Measure (LeftQuotient (conjugationCentralizer (uA.val - 1))))
          (νB : Measure (LeftQuotient (conjugationCentralizer (uB.val - 1)))),
          IsCompatible _ μA μCA νA → IsCompatible _ μB μCB νB →
          μCB.map (fun t => g⁻¹ * J[z] t.val * g) =
            μCA.map (fun t => baseChange F L n (I[y] t.val)) →
          OrbitalIntegralConverges (uA.val - 1) νA → OrbitalIntegralConverges (uB.val - 1) νB →
          ∫ t, orbitalIntegrand (uA.val - 1) bA t ∂νA =
            ∫ t, orbitalIntegrand (uB.val - 1) bB t ∂νB)
    (κ : ∀ i, Tf i)
    (hκA : ((eA.symm (piTorusEmbedding iA κ) : O[y]) : Matrix (Fin n) (Fin n) F) = y.val)
    (hκB : ((eB.symm (piTorusEmbedding iB κ) : S[z]) : Matrix (Fin n) (Fin n) L) =
      (cyclicNorm C.frobenius C.degree (C.orderedProduct z)).val)
    (g : G)
    (hg : ∀ t : ∀ i, Tf i, (g⁻¹ : G).val *
        ((eB.symm (piTorusEmbedding iB t) : S[z]) : Matrix (Fin n) (Fin n) L) * g.val =
      ((eA.symm (piTorusEmbedding iA t) : O[y]) : Matrix (Fin n) (Fin n) F).map (algebraMap F L))
    (hreg : ∀ᶠ a in 𝓝 (0 : ∀ i, Tf i), (∀ i, Algebra.adjoin (Kf i) {a i} = ⊤) →
      ∀ uA : (O[y])ˣ,
        eA (uA.val - 1) = powerShift (fun _ : ι => C.degree) (piTorusEmbedding iA a) →
        JacquetLanglands.IsRegularSemisimple (I[y] uA * y))
    (hconvA : ∀ᶠ a in 𝓝 (0 : ∀ i, Tf i), (∀ i, Algebra.adjoin (Kf i) {a i} = ⊤) →
      ∀ uA : (O[y])ˣ,
        eA (uA.val - 1) = powerShift (fun _ : ι => C.degree) (piTorusEmbedding iA a) →
      ∀ (μCA : Measure (conjugationCentralizer (uA.val - 1))) [μCA.IsHaarMeasure]
        [μCA.IsMulRightInvariant]
        (νA : Measure (LeftQuotient (conjugationCentralizer (uA.val - 1)))),
        IsCompatible _ μA μCA νA → OrbitalIntegralConverges (uA.val - 1) νA) :
    bA 0 = (∏ i, (-1 : ℂ) ^ ((na i : ℤ) - nb i)) * bB 0 := by
  let : IsModuleTopology F L := PadicField.padicTowerModuleTopology p _ _
  let : Module.Finite F L := C.isCyclicAlgebra.1
  have hbc : Continuous (baseChange F L n) :=
    (C.isCyclicAlgebra.isClosedEmbedding_baseChange n).continuous
  refine germ_value_of_sliceMatching hGerm hShift ι Kf Af Bf na nb Df hA hB hdeg Tf hT iA iB ψ
    μT eA heA heA' eB heB heB' μA μB hμA hμB C.degree hd bA bB ?_
  have : ∀ i, IsTopologicalRing (Tf i) := fun i => IsModuleTopology.isTopologicalRing (Kf i) (Tf i)
  have hjA : Continuous (piTorusEmbedding iA) := continuous_pi fun i =>
    (IsModuleTopology.continuous_of_linearMap (iA i).toLinearMap).comp (continuous_apply i)
  have hjB : Continuous (piTorusEmbedding iB) := continuous_pi fun i =>
    (IsModuleTopology.continuous_of_linearMap (iB i).toLinearMap).comp (continuous_apply i)
  have hpA : Continuous fun a : ∀ i, Tf i =>
      eA.symm (powerShift (fun _ : ι => C.degree) (piTorusEmbedding iA a)) :=
    heA'.comp (continuous_pi fun i =>
      ((continuous_const.add ((continuous_apply i).comp hjA)).pow _).sub continuous_const)
  have hpB : Continuous fun a : ∀ i, Tf i => eB.symm (piTorusEmbedding iB a) := heB'.comp hjB
  have hA0 : eA.symm (powerShift (fun _ : ι => C.degree) (piTorusEmbedding iA 0)) = 0 := by
    have : powerShift (fun _ : ι => C.degree) (0 : ∀ i, Af i) = 0 := by
      funext i
      change (1 + (0 : ∀ i, Af i) i) ^ C.degree - 1 = 0
      simp
    rw [map_zero, this, map_zero]
  have hB0 : eB.symm (piTorusEmbedding iB 0) = 0 := by rw [map_zero, map_zero]
  filter_upwards [hreg, hconvA, hpA.continuousAt.preimage_mem_nhds (by rw [hA0]; exact hVA),
    hpB.continuousAt.preimage_mem_nhds (by rw [hB0]; exact hVB)] with a hra hca haA haB hgen
  intro uA uB huA huB μCA _ _ μCB _ _ νA νB hcA hcB hTA hTB hconvB
  have huA' : uA.val - 1 = eA.symm (powerShift (fun _ : ι => C.degree) (piTorusEmbedding iA a)) :=
    by rw [← huA, RingEquiv.symm_apply_apply]
  have huB' : uB.val - 1 = eB.symm (piTorusEmbedding iB a) := by
    rw [← huB, RingEquiv.symm_apply_apply]
  have hvA : (uA : O[y]) = eA.symm (piTorusEmbedding iA ((1 + a) ^ C.degree)) := by
    rw [← sub_add_cancel (uA : O[y]) 1, huA', ← map_one eA.symm, ← map_add]
    congr 1
    funext i
    simp [powerShift]
  have hvB : (uB : S[z]) = eB.symm (piTorusEmbedding iB (1 + a)) := by
    rw [← sub_add_cancel (uB : S[z]) 1, huB', add_comm]
    simp only [map_add, map_one]
  -- the conjugation identity
  have hstab : J[z] uB ∈ sigmaCentralizer C.frobenius n (C.orderedProduct z) := by
    have hv := (mem_adjointFixedAlgebra_matrix_units C.frobenius (C.orderedProduct z)
      (J[z] uB)).mp uB.val.property
    apply (mem_sigmaCentralizer C.frobenius n _ _).mpr
    rw [mul_assoc, ← hv, ← mul_assoc, inv_mul_cancel, one_mul]
  have hconj : g⁻¹ * cyclicNorm C.frobenius C.degree (J[z] uB * C.orderedProduct z) * g =
      baseChange F L n (I[y] uA * y) := by
    rw [cyclicNorm_mul_left_of_sigmaCentralizer C.frobenius C.degree _ _ hstab]
    apply Units.ext
    have h1 : ((J[z] uB ^ C.degree * cyclicNorm C.frobenius C.degree (C.orderedProduct z) : G) :
        Matrix (Fin n) (Fin n) L) =
        ((eB.symm (piTorusEmbedding iB ((1 + a) ^ C.degree * κ)) : S[z]) :
          Matrix (Fin n) (Fin n) L) := by
      rw [Units.val_mul, ← hκB, map_mul, map_mul, map_pow, map_pow, ← hvB, Subalgebra.coe_mul,
        Subalgebra.coe_pow, Units.val_pow_eq_pow_val]
      rfl
    have h2 : ((I[y] uA * y : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) =
        ((eA.symm (piTorusEmbedding iA ((1 + a) ^ C.degree * κ)) : O[y]) :
          Matrix (Fin n) (Fin n) F) := by
      rw [Units.val_mul, ← hκA, map_mul, map_mul, ← hvA, Subalgebra.coe_mul]
      rfl
    rw [Units.val_mul, Units.val_mul, h1, hg]
    change _ = (((I[y] uA * y : GeneralLinear n F) : Matrix (Fin n) (Fin n) F)).map
      (algebraMap F L)
    rw [h2]
  -- the centralizer measures correspond
  let ΨA : (∀ i, Af i)ˣ → G := fun x => baseChange F L n (I[y] (Units.map eA.symm.toMonoidHom x))
  let ΨB : (∀ i, Bf i)ˣ → G := fun x => g⁻¹ * J[z] (Units.map eB.symm.toMonoidHom x) * g
  have hΨA : Continuous ΨA :=
    hbc.comp ((continuous_subtype_val.units_map _).comp (heA'.units_map _))
  have hΨB : Continuous ΨB :=
    ((continuous_const.mul ((continuous_subtype_val.units_map _).comp (heB'.units_map _))).mul
      continuous_const)
  have hEA : Continuous fun t : conjugationCentralizer (uA.val - 1) =>
      Units.map eA.toMonoidHom t.val := (heA.units_map _).comp continuous_subtype_val
  have hEB : Continuous fun t : conjugationCentralizer (uB.val - 1) =>
      Units.map eB.toMonoidHom t.val := (heB.units_map _).comp continuous_subtype_val
  have hTA' : (fun t : conjugationCentralizer (uA.val - 1) => baseChange F L n (I[y] t.val)) =
      ΨA ∘ fun t => Units.map eA.toMonoidHom t.val := by
    funext t
    simp only [Function.comp_apply, ΨA]
    congr 2
    ext
    simp
  have hTB' : (fun t : conjugationCentralizer (uB.val - 1) => g⁻¹ * J[z] t.val * g) =
      ΨB ∘ fun t => Units.map eB.toMonoidHom t.val := by
    funext t
    simp only [Function.comp_apply, ΨB]
    congr 3
    ext
    simp
  have hΨ : ΨB ∘ Units.map (piTorusEmbedding iB).toMonoidHom =
      ΨA ∘ Units.map (piTorusEmbedding iA).toMonoidHom := by
    funext t
    apply Units.ext
    exact hg t.val
  have hjA' : Continuous (Units.map (piTorusEmbedding iA).toMonoidHom) := hjA.units_map _
  have hjB' : Continuous (Units.map (piTorusEmbedding iB).toMonoidHom) := hjB.units_map _
  have hmeas : μCB.map (fun t => g⁻¹ * J[z] t.val * g) =
      μCA.map (fun t => baseChange F L n (I[y] t.val)) := by
    rw [hTA', hTB', ← Measure.map_map hΨA.measurable hEA.measurable,
      ← Measure.map_map hΨB.measurable hEB.measurable, hTA, hTB,
      Measure.map_map hΨA.measurable hjA'.measurable,
      Measure.map_map hΨB.measurable hjB'.measurable, hΨ]
  exact hm uA uB (huA' ▸ haA) (huB' ▸ haB) g hconj (hra hgen uA huA) μCA μCB νA νB hcA hcB
    hmeas (hca hgen uA huA μCA νA hcA) hconvB

end SplitChartCyclicFactor

end Langlands.Shimura.KottwitzLocal
