import Langlands.HarmonicAnalysis.UnitConjugation.ProductInnerFormEllipticGermStatement
import Langlands.HarmonicAnalysis.UnitConjugation.PowerShiftTestTransferStatement
import Langlands.HarmonicAnalysis.UnitConjugation.OrbitalIntegrandTransport
import Langlands.BaseChange.FiniteAlgebraUnits

/-! # The value at zero from regular orbital integrals after a power shift

On finite products `∏ A_i` and `∏ B_i` of central simple algebras with common elliptic tori
`T_i`, suppose that for regular `a ∈ ∏ T_i` near zero the orbital integrals of `g_A` at the
power shift `(1 + a)^d - 1` (embedded in `∏ A_i`) equal the orbital integrals of `g_B` at `a`
(embedded in `∏ B_i`), for torus-matched centralizer measures. If a test `f_A` with the same
value at zero transfers the orbital integrals at `Y` to those of `g_A` at the power shift of
`Y` near zero, and the power shift preserves centralizers there, the elliptic germ identity
for products compares `g_A(0)` and `g_B(0)`. -/

noncomputable section

open MeasureTheory Langlands.CentralSimple Langlands.QuotientIntegration
open scoped NNReal ENNReal

namespace Langlands.HarmonicAnalysis.UnitConjugation

universe u

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

local instance subgroupBorelSpace'' {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (J : Subgroup G) : BorelSpace J :=
  Subtype.borelSpace (· ∈ J)

/-- The componentwise embedding `∏ T_i → ∏ A_i` of a family of algebra maps. -/
abbrev piTorusEmbedding {ι : Type*} {K T A : ι → Type*} [∀ i, CommRing (K i)] [∀ i, CommRing (T i)]
    [∀ i, Ring (A i)] [∀ i, Algebra (K i) (T i)] [∀ i, Algebra (K i) (A i)]
    (iA : ∀ i, T i →ₐ[K i] A i) : (∀ i, T i) →+* ∀ i, A i :=
  RingHom.pi fun i => (iA i).toRingHom.comp (Pi.evalRingHom T i)

@[simp] theorem piTorusEmbedding_apply {ι : Type*} {K T A : ι → Type*} [∀ i, CommRing (K i)]
    [∀ i, CommRing (T i)] [∀ i, Ring (A i)] [∀ i, Algebra (K i) (T i)]
    [∀ i, Algebra (K i) (A i)] (iA : ∀ i, T i →ₐ[K i] A i) (a : ∀ i, T i) (i : ι) :
    piTorusEmbedding iA a i = iA i (a i) := rfl

theorem continuous_piTorusEmbedding {ι : Type*} [Finite ι] {K T A : ι → Type*}
    [∀ i, Field (K i)] [∀ i, TopologicalSpace (K i)] [∀ i, IsTopologicalRing (K i)]
    [∀ i, CommRing (T i)] [∀ i, Ring (A i)] [∀ i, Algebra (K i) (T i)]
    [∀ i, Algebra (K i) (A i)] [∀ i, TopologicalSpace (T i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, IsModuleTopology (K i) (T i)] [∀ i, IsModuleTopology (K i) (A i)]
    [∀ i, FiniteDimensional (K i) (T i)] [∀ i, ContinuousAdd (A i)]
    (iA : ∀ i, T i →ₐ[K i] A i) : Continuous (piTorusEmbedding iA) :=
  continuous_pi fun i =>
    (IsModuleTopology.continuous_of_linearMap (iA i).toLinearMap).comp (continuous_apply i)

/-- **Germ values after a power shift.** Let the fields `K_i` have characteristic zero and let
`d > 0`. Under the product elliptic germ identity, matching of the orbital integrals of `g_A` at
the power shifts `(1 + a)^d - 1` with those of `g_B` at `a`,
for regular `a` near zero in the common tori, forces `g_A(0) = ∏ (-1)^{n_i - m_i} g_B(0)`. -/
theorem germ_value_of_powerShift_matching
    (hGerm : ProductInnerFormEllipticGermIdentityStatement.{u})
    (hShift : PowerShiftTestTransferStatement.{u})
    (ι : Type u) [Fintype ι] (K : ι → Type u) [∀ i, Field (K i)] [∀ i, ValuativeRel (K i)]
    [∀ i, TopologicalSpace (K i)] [∀ i, IsNonarchimedeanLocalField (K i)] [∀ i, CharZero (K i)]
    (A B : ι → Type u) [∀ i, Ring (A i)] [∀ i, Ring (B i)] [∀ i, Algebra (K i) (A i)]
    [∀ i, Algebra (K i) (B i)] [∀ i, FiniteDimensional (K i) (A i)]
    [∀ i, FiniteDimensional (K i) (B i)] [∀ i, Algebra.IsCentral (K i) (A i)]
    [∀ i, Algebra.IsCentral (K i) (B i)] [∀ i, IsSimpleRing (A i)] [∀ i, IsSimpleRing (B i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)]
    [∀ i, IsModuleTopology (K i) (A i)] [∀ i, IsModuleTopology (K i) (B i)]
    [∀ i, LocallyCompactSpace (A i)] [∀ i, LocallyCompactSpace (B i)]
    [∀ i, T2Space (A i)] [∀ i, T2Space (B i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)]
    [∀ i, BorelSpace (A i)] [∀ i, BorelSpace (B i)]
    [∀ i, MeasurableSpace (A i)ˣ] [∀ i, MeasurableSpace (B i)ˣ]
    [∀ i, BorelSpace (A i)ˣ] [∀ i, BorelSpace (B i)ˣ]
    [MeasurableSpace (∀ i, A i)ˣ] [MeasurableSpace (∀ i, B i)ˣ]
    [BorelSpace (∀ i, A i)ˣ] [BorelSpace (∀ i, B i)ˣ]
    [∀ i, IsTopologicalRing (A i)] [∀ i, IsTopologicalRing (B i)]
    (n m : ι → ℕ) (D : ι → Type u) [∀ i, DivisionRing (D i)] [∀ i, Algebra (K i) (D i)]
    (hA : ∀ i, Nonempty (A i ≃ₐ[K i] Matrix (Fin (n i)) (Fin (n i)) (K i)))
    (hB : ∀ i, Nonempty (B i ≃ₐ[K i] Matrix (Fin (m i)) (Fin (m i)) (D i)))
    (hdeg : ∀ i, reducedDegree (K i) (B i) = n i)
    (T : ι → Type u) [∀ i, Field (T i)] [∀ i, Algebra (K i) (T i)]
    [∀ i, FiniteDimensional (K i) (T i)] [∀ i, TopologicalSpace (T i)]
    [∀ i, IsModuleTopology (K i) (T i)] [MeasurableSpace (∀ i, T i)ˣ]
    [BorelSpace (∀ i, T i)ˣ]
    (hT : ∀ i, Module.finrank (K i) (T i) = n i)
    (iA : ∀ i, T i →ₐ[K i] A i) (iB : ∀ i, T i →ₐ[K i] B i)
    (ψ : ∀ i, UnitaryAdditiveCharacter (K i))
    [∀ i, SigmaFinite (reducedTraceUnitHaar (K i) (A i) (ψ i))]
    [∀ i, SigmaFinite (reducedTraceUnitHaar (K i) (B i) (ψ i))]
    (μT : Measure (∀ i, T i)ˣ) [μT.IsHaarMeasure]
    (μA : Measure (∀ i, A i)ˣ) (μB : Measure (∀ i, B i)ˣ)
    (hμA : μA.map MulEquiv.piUnits = Measure.pi (fun i => reducedTraceUnitHaar (K i) (A i) (ψ i)))
    (hμB : μB.map MulEquiv.piUnits = Measure.pi (fun i => reducedTraceUnitHaar (K i) (B i) (ψ i)))
    (d : ℕ) (hd : 0 < d) (gA : SchwartzBruhat (∀ i, A i)) (gB : SchwartzBruhat (∀ i, B i))
    (hmatch : ∀ᶠ a in nhds (0 : ∀ i, T i), (∀ i, Algebra.adjoin (K i) {a i} = ⊤) →
      ∀ (μCA : Measure (conjugationCentralizer
          (powerShift (fun _ : ι => d) (piTorusEmbedding iA a))))
        [μCA.IsHaarMeasure] [μCA.IsMulRightInvariant]
        (μCB : Measure (conjugationCentralizer (piTorusEmbedding iB a)))
        [μCB.IsHaarMeasure] [μCB.IsMulRightInvariant]
        (νA : Measure (LeftQuotient (conjugationCentralizer
          (powerShift (fun _ : ι => d) (piTorusEmbedding iA a)))))
        (νB : Measure (LeftQuotient (conjugationCentralizer (piTorusEmbedding iB a)))),
        IsCompatible _ μA μCA νA → IsCompatible _ μB μCB νB →
        μCA.map Subtype.val = μT.map (Units.map (piTorusEmbedding iA).toMonoidHom) →
        μCB.map Subtype.val = μT.map (Units.map (piTorusEmbedding iB).toMonoidHom) →
        OrbitalIntegralConverges (piTorusEmbedding iB a) νB →
        ∫ q, orbitalIntegrand (powerShift (fun _ : ι => d) (piTorusEmbedding iA a)) gA q ∂νA =
          ∫ q, orbitalIntegrand (piTorusEmbedding iB a) gB q ∂νB) :
    gA 0 = (∏ i, (-1 : ℂ) ^ ((n i : ℤ) - m i)) * gB 0 := by
  obtain ⟨N, hN, fA, hfA⟩ := hShift ι K A (fun _ => d) (fun _ => hd) gA
  have h0 : fA 0 = gA 0 := by
    have h := (hfA 0 (mem_of_mem_nhds hN)).1 1
    have hp : powerShift (fun _ : ι => d) (0 : ∀ i, A i) = 0 := by
      funext i
      simp [powerShift]
    simpa [hp] using h
  rw [← h0]
  have hjA : Filter.Tendsto (piTorusEmbedding iA) (nhds 0) (nhds 0) := by
    simpa using (continuous_piTorusEmbedding iA).tendsto 0
  refine hGerm ι K A B n m D hA hB hdeg T hT iA iB ψ μT μA μB hμA hμB fA gB ?_
  filter_upwards [hmatch, hjA hN] with a hm haN hgen
  dsimp only
  intro μCA _ _ μCB _ _ νA νB hcA hcB hTA hTB _ hconvB
  let Θ : (∀ i, A i)ˣ ≃ₜ* (∀ i, A i)ˣ := ContinuousMulEquiv.refl _
  have hH : ∀ g, Θ g ∈ conjugationCentralizer (powerShift (fun _ : ι => d) (piTorusEmbedding iA a)) ↔
      g ∈ conjugationCentralizer (piTorusEmbedding iA a) := by
    intro g
    rw [mem_conjugationCentralizer_iff, mem_conjugationCentralizer_iff]
    exact ((hfA _ haN).2 g).symm
  have hf : ∀ g : (∀ i, A i)ˣ, fA (((g⁻¹ : (∀ i, A i)ˣ) : ∀ i, A i) * piTorusEmbedding iA a * (g : ∀ i, A i)) =
      gA ((((Θ g)⁻¹ : (∀ i, A i)ˣ) : ∀ i, A i) *
        powerShift (fun _ : ι => d) (piTorusEmbedding iA a) * (Θ g : ∀ i, A i)) :=
    fun g => (hfA _ haN).1 g
  have hval : (μCA.map (subgroupEquiv Θ hH)).map Subtype.val = μCA.map Subtype.val := by
    rw [Measure.map_map continuous_subtype_val.measurable
      (map_continuous (subgroupEquiv Θ hH)).measurable]
    rfl
  have := isMulRightInvariant_map (subgroupEquiv Θ hH) μCA
  have hcA' := isCompatible_map_cosetHomeomorph Θ hH μA μCA νA hcA
  have hμAΘ : μA.map Θ = μA := Measure.map_id
  rw [hμAΘ] at hcA'
  rw [orbitalDistribution_apply, orbitalDistribution_apply,
    ← integral_orbitalIntegrand_map_cosetHomeomorph Θ hH fA gA hf νA]
  exact hm hgen (μCA.map (subgroupEquiv Θ hH)) μCB (νA.map (cosetHomeomorph Θ hH)) νB hcA' hcB
    (hval.trans hTA) hTB hconvB

/-- A ring isomorphism that is a homeomorphism induces an isomorphism of the topological unit
groups. -/
def unitsContinuousMulEquiv {R S : Type*} [Ring R] [Ring S] [TopologicalSpace R]
    [TopologicalSpace S] (e : R ≃+* S) (he : Continuous e) (he' : Continuous e.symm) :
    Rˣ ≃ₜ* Sˣ :=
  { Units.mapEquiv e.toMulEquiv with
    continuous_toFun := Continuous.units_map (e : R →* S) he
    continuous_invFun := Continuous.units_map (e.symm : S →* R) he' }

@[simp] theorem unitsContinuousMulEquiv_apply_val {R S : Type*} [Ring R] [Ring S]
    [TopologicalSpace R] [TopologicalSpace S] (e : R ≃+* S) (he : Continuous e)
    (he' : Continuous e.symm) (u : Rˣ) :
    ((unitsContinuousMulEquiv e he he' u : Sˣ) : S) = e u := rfl

@[simp] theorem unitsContinuousMulEquiv_symm_apply_val {R S : Type*} [Ring R] [Ring S]
    [TopologicalSpace R] [TopologicalSpace S] (e : R ≃+* S) (he : Continuous e)
    (he' : Continuous e.symm) (u : Sˣ) :
    (((unitsContinuousMulEquiv e he he').symm u : Rˣ) : R) = e.symm u := rfl

/-- A Schwartz–Bruhat function composed with a homeomorphism. -/
def schwartzBruhatCompHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : Y ≃ₜ X) (f : SchwartzBruhat X) : SchwartzBruhat Y :=
  ⟨(f : X → ℂ) ∘ h, f.locallyConstant.comp_continuous h.continuous,
    f.hasCompactSupport.comp_homeomorph h⟩

@[simp] theorem schwartzBruhatCompHomeomorph_apply {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (h : Y ≃ₜ X) (f : SchwartzBruhat X) (y : Y) :
    schwartzBruhatCompHomeomorph h f y = f (h y) := rfl

/-- **Germ values from slice matching.** Let the fields `K_i` have characteristic zero and let
`d > 0`. The algebras `S_A ≅ ∏ A_i` and `S_B ≅ ∏ B_i`, through
ring isomorphisms that are homeomorphisms, carry measures `μA`, `μB` on their unit groups that
correspond to the products of the reduced-trace unit Haar measures. Suppose that, for regular
`a ∈ ∏ T_i` near zero and units `u_A`, `u_B` with `u_A - 1` corresponding to the power shift
`(1 + a)^d - 1` and `u_B - 1` corresponding to `a`, the orbital integrals of `b_A` at `u_A - 1`
and of `b_B` at `u_B - 1` agree for torus-matched centralizer measures. Then, under the product
elliptic germ identity, `b_A(0) = ∏ (-1)^{n_i - m_i} b_B(0)`. -/
theorem germ_value_of_sliceMatching
    (hGerm : ProductInnerFormEllipticGermIdentityStatement.{u})
    (hShift : PowerShiftTestTransferStatement.{u})
    (ι : Type u) [Fintype ι] (K : ι → Type u) [∀ i, Field (K i)] [∀ i, ValuativeRel (K i)]
    [∀ i, TopologicalSpace (K i)] [∀ i, IsNonarchimedeanLocalField (K i)] [∀ i, CharZero (K i)]
    (A B : ι → Type u) [∀ i, Ring (A i)] [∀ i, Ring (B i)] [∀ i, Algebra (K i) (A i)]
    [∀ i, Algebra (K i) (B i)] [∀ i, FiniteDimensional (K i) (A i)]
    [∀ i, FiniteDimensional (K i) (B i)] [∀ i, Algebra.IsCentral (K i) (A i)]
    [∀ i, Algebra.IsCentral (K i) (B i)] [∀ i, IsSimpleRing (A i)] [∀ i, IsSimpleRing (B i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)]
    [∀ i, IsModuleTopology (K i) (A i)] [∀ i, IsModuleTopology (K i) (B i)]
    [∀ i, LocallyCompactSpace (A i)] [∀ i, LocallyCompactSpace (B i)]
    [∀ i, T2Space (A i)] [∀ i, T2Space (B i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)]
    [∀ i, BorelSpace (A i)] [∀ i, BorelSpace (B i)]
    [∀ i, MeasurableSpace (A i)ˣ] [∀ i, MeasurableSpace (B i)ˣ]
    [∀ i, BorelSpace (A i)ˣ] [∀ i, BorelSpace (B i)ˣ]
    [MeasurableSpace (∀ i, A i)ˣ] [MeasurableSpace (∀ i, B i)ˣ]
    [BorelSpace (∀ i, A i)ˣ] [BorelSpace (∀ i, B i)ˣ]
    [∀ i, IsTopologicalRing (A i)] [∀ i, IsTopologicalRing (B i)]
    (n m : ι → ℕ) (D : ι → Type u) [∀ i, DivisionRing (D i)] [∀ i, Algebra (K i) (D i)]
    (hA : ∀ i, Nonempty (A i ≃ₐ[K i] Matrix (Fin (n i)) (Fin (n i)) (K i)))
    (hB : ∀ i, Nonempty (B i ≃ₐ[K i] Matrix (Fin (m i)) (Fin (m i)) (D i)))
    (hdeg : ∀ i, reducedDegree (K i) (B i) = n i)
    (T : ι → Type u) [∀ i, Field (T i)] [∀ i, Algebra (K i) (T i)]
    [∀ i, FiniteDimensional (K i) (T i)] [∀ i, TopologicalSpace (T i)]
    [∀ i, IsModuleTopology (K i) (T i)] [MeasurableSpace (∀ i, T i)ˣ]
    [BorelSpace (∀ i, T i)ˣ]
    (hT : ∀ i, Module.finrank (K i) (T i) = n i)
    (iA : ∀ i, T i →ₐ[K i] A i) (iB : ∀ i, T i →ₐ[K i] B i)
    (ψ : ∀ i, UnitaryAdditiveCharacter (K i))
    [∀ i, SigmaFinite (reducedTraceUnitHaar (K i) (A i) (ψ i))]
    [∀ i, SigmaFinite (reducedTraceUnitHaar (K i) (B i) (ψ i))]
    (μT : Measure (∀ i, T i)ˣ) [μT.IsHaarMeasure]
    {SA SB : Type*} [Ring SA] [Ring SB] [TopologicalSpace SA] [TopologicalSpace SB]
    [IsTopologicalRing SA] [IsTopologicalRing SB]
    [MeasurableSpace SAˣ] [BorelSpace SAˣ] [MeasurableSpace SBˣ] [BorelSpace SBˣ]
    (eA : SA ≃+* ∀ i, A i) (heA : Continuous eA) (heA' : Continuous eA.symm)
    (eB : SB ≃+* ∀ i, B i) (heB : Continuous eB) (heB' : Continuous eB.symm)
    (μA : Measure SAˣ) (μB : Measure SBˣ)
    (hμA : (μA.map (Units.map eA.toMonoidHom)).map MulEquiv.piUnits =
      Measure.pi (fun i => reducedTraceUnitHaar (K i) (A i) (ψ i)))
    (hμB : (μB.map (Units.map eB.toMonoidHom)).map MulEquiv.piUnits =
      Measure.pi (fun i => reducedTraceUnitHaar (K i) (B i) (ψ i)))
    (d : ℕ) (hd : 0 < d) (bA : SchwartzBruhat SA) (bB : SchwartzBruhat SB)
    (hmatch : ∀ᶠ a in nhds (0 : ∀ i, T i), (∀ i, Algebra.adjoin (K i) {a i} = ⊤) →
      ∀ (uA : SAˣ) (uB : SBˣ),
        eA (uA.val - 1) = powerShift (fun _ : ι => d) (piTorusEmbedding iA a) →
        eB (uB.val - 1) = piTorusEmbedding iB a →
      ∀ (μCA : Measure (conjugationCentralizer (uA.val - 1)))
        [μCA.IsHaarMeasure] [μCA.IsMulRightInvariant]
        (μCB : Measure (conjugationCentralizer (uB.val - 1)))
        [μCB.IsHaarMeasure] [μCB.IsMulRightInvariant]
        (νA : Measure (LeftQuotient (conjugationCentralizer (uA.val - 1))))
        (νB : Measure (LeftQuotient (conjugationCentralizer (uB.val - 1)))),
        IsCompatible _ μA μCA νA → IsCompatible _ μB μCB νB →
        μCA.map (fun t => Units.map eA.toMonoidHom t.val) =
          μT.map (Units.map (piTorusEmbedding iA).toMonoidHom) →
        μCB.map (fun t => Units.map eB.toMonoidHom t.val) =
          μT.map (Units.map (piTorusEmbedding iB).toMonoidHom) →
        OrbitalIntegralConverges (uB.val - 1) νB →
        ∫ q, orbitalIntegrand (uA.val - 1) bA q ∂νA =
          ∫ q, orbitalIntegrand (uB.val - 1) bB q ∂νB) :
    bA 0 = (∏ i, (-1 : ℂ) ^ ((n i : ℤ) - m i)) * bB 0 := by
  let ΘA := unitsContinuousMulEquiv eA heA heA'
  let ΘB := unitsContinuousMulEquiv eB heB heB'
  let hA' : SA ≃ₜ (∀ i, A i) := ⟨eA.toEquiv, heA, heA'⟩
  let hB' : SB ≃ₜ (∀ i, B i) := ⟨eB.toEquiv, heB, heB'⟩
  let gA := schwartzBruhatCompHomeomorph hA'.symm bA
  let gB := schwartzBruhatCompHomeomorph hB'.symm bB
  have hgA : gA 0 = bA 0 := by
    show bA (eA.symm 0) = bA 0
    rw [map_zero]
  have hgB : gB 0 = bB 0 := by
    show bB (eB.symm 0) = bB 0
    rw [map_zero]
  rw [← hgA, ← hgB]
  have : ∀ i, ContinuousAdd (T i) := fun i => IsModuleTopology.toContinuousAdd (K i) (T i)
  have hcont : Continuous fun a : ∀ i, T i => 1 + a := continuous_const.add continuous_id
  have hU : ∀ᶠ a in nhds (0 : ∀ i, T i), IsUnit (1 + a) := by
    have hopen : IsOpen {x : ∀ i, T i | IsUnit x} := by
      have : {x : ∀ i, T i | IsUnit x} = Set.pi Set.univ fun i => {y : T i | IsUnit y} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Pi.isUnit_iff]
      rw [this]
      exact isOpen_set_pi Set.finite_univ fun i _ =>
        (Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := K i) (A := T i)).isOpen_range
    exact hcont.continuousAt.preimage_mem_nhds (by rw [add_zero]; exact hopen.mem_nhds isUnit_one)
  refine germ_value_of_powerShift_matching hGerm hShift ι K A B n m D hA hB hdeg T hT iA iB ψ μT
    (μA.map ΘA) (μB.map ΘB) hμA hμB d hd gA gB ?_
  filter_upwards [hmatch, hU] with a hm hu hgen
  intro μCA _ _ μCB _ _ νA νB hcA hcB hTA hTB hconvB
  obtain ⟨w, hw⟩ := hu
  let uA : SAˣ := ΘA.symm (Units.map (piTorusEmbedding iA).toMonoidHom (w ^ d))
  let uB : SBˣ := ΘB.symm (Units.map (piTorusEmbedding iB).toMonoidHom w)
  have huA : eA (uA.val - 1) = powerShift (fun _ : ι => d) (piTorusEmbedding iA a) := by
    rw [map_sub, map_one]
    change eA (eA.symm (piTorusEmbedding iA (w ^ d).val)) - 1 = _
    rw [RingEquiv.apply_symm_apply, Units.val_pow_eq_pow_val, hw, map_pow, map_add, map_one]
    rfl
  have huB : eB (uB.val - 1) = piTorusEmbedding iB a := by
    rw [map_sub, map_one]
    change eB (eB.symm (piTorusEmbedding iB w.val)) - 1 = _
    rw [RingEquiv.apply_symm_apply, hw, map_add, map_one, add_sub_cancel_left]
  have hHA : ∀ g, ΘA.symm g ∈ conjugationCentralizer (uA.val - 1) ↔
      g ∈ conjugationCentralizer (powerShift (fun _ : ι => d) (piTorusEmbedding iA a)) := by
    intro g
    rw [mem_conjugationCentralizer_iff, mem_conjugationCentralizer_iff, ← huA]
    constructor
    · intro h
      have := congrArg eA h
      rw [map_mul, map_mul, show eA (ΘA.symm g : SA) = (g : ∀ i, _) from
        eA.apply_symm_apply _] at this
      exact this
    · intro h
      apply eA.injective
      rw [map_mul, map_mul, show eA (ΘA.symm g : SA) = (g : ∀ i, _) from
        eA.apply_symm_apply _]
      exact h
  have hHB : ∀ g, ΘB.symm g ∈ conjugationCentralizer (uB.val - 1) ↔
      g ∈ conjugationCentralizer (piTorusEmbedding iB a) := by
    intro g
    rw [mem_conjugationCentralizer_iff, mem_conjugationCentralizer_iff, ← huB]
    constructor
    · intro h
      have := congrArg eB h
      rw [map_mul, map_mul, show eB (ΘB.symm g : SB) = (g : ∀ i, _) from
        eB.apply_symm_apply _] at this
      exact this
    · intro h
      apply eB.injective
      rw [map_mul, map_mul, show eB (ΘB.symm g : SB) = (g : ∀ i, _) from
        eB.apply_symm_apply _]
      exact h
  have hfA : ∀ g : (∀ i, A i)ˣ,
      gA (((g⁻¹ : (∀ i, A i)ˣ) : ∀ i, A i) *
          powerShift (fun _ : ι => d) (piTorusEmbedding iA a) * (g : ∀ i, A i)) =
        bA ((((ΘA.symm g)⁻¹ : SAˣ) : SA) * (uA.val - 1) * (ΘA.symm g : SA)) := by
    intro g
    rw [← huA]
    show bA (eA.symm _) = _
    simp only [map_mul, RingEquiv.symm_apply_apply]
    rfl
  have hfB : ∀ g : (∀ i, B i)ˣ,
      gB (((g⁻¹ : (∀ i, B i)ˣ) : ∀ i, B i) * piTorusEmbedding iB a * (g : ∀ i, B i)) =
        bB ((((ΘB.symm g)⁻¹ : SBˣ) : SB) * (uB.val - 1) * (ΘB.symm g : SB)) := by
    intro g
    rw [← huB]
    show bB (eB.symm _) = _
    simp only [map_mul, RingEquiv.symm_apply_apply]
    rfl
  have := isMulRightInvariant_map (subgroupEquiv ΘA.symm hHA) μCA
  have := isMulRightInvariant_map (subgroupEquiv ΘB.symm hHB) μCB
  have := (subgroupEquiv ΘA.symm hHA).isHaarMeasure_map μCA
  have := (subgroupEquiv ΘB.symm hHB).isHaarMeasure_map μCB
  have hcA' := isCompatible_map_cosetHomeomorph ΘA.symm hHA (μA.map ΘA) μCA νA hcA
  have hcB' := isCompatible_map_cosetHomeomorph ΘB.symm hHB (μB.map ΘB) μCB νB hcB
  have hμA' : (μA.map ΘA).map ΘA.symm = μA := by
    rw [Measure.map_map (map_continuous ΘA.symm).measurable (map_continuous ΘA).measurable]
    convert Measure.map_id
    ext g
    simp
  have hμB' : (μB.map ΘB).map ΘB.symm = μB := by
    rw [Measure.map_map (map_continuous ΘB.symm).measurable (map_continuous ΘB).measurable]
    convert Measure.map_id
    ext g
    simp
  rw [hμA'] at hcA'
  rw [hμB'] at hcB'
  have hTA' : (μCA.map (subgroupEquiv ΘA.symm hHA)).map
      (fun t => Units.map eA.toMonoidHom t.val) =
        μT.map (Units.map (piTorusEmbedding iA).toMonoidHom) := by
    rw [Measure.map_map (show Measurable fun t : conjugationCentralizer (uA.val - 1) =>
        Units.map eA.toMonoidHom t.val from
          ((map_continuous ΘA).comp continuous_subtype_val).measurable)
      (map_continuous (subgroupEquiv ΘA.symm hHA)).measurable, ← hTA]
    congr 1
    funext t
    ext
    exact congrFun (eA.apply_symm_apply _) _
  have hTB' : (μCB.map (subgroupEquiv ΘB.symm hHB)).map
      (fun t => Units.map eB.toMonoidHom t.val) =
        μT.map (Units.map (piTorusEmbedding iB).toMonoidHom) := by
    rw [Measure.map_map (show Measurable fun t : conjugationCentralizer (uB.val - 1) =>
        Units.map eB.toMonoidHom t.val from
          ((map_continuous ΘB).comp continuous_subtype_val).measurable)
      (map_continuous (subgroupEquiv ΘB.symm hHB)).measurable, ← hTB]
    congr 1
    funext t
    ext
    exact congrFun (eB.apply_symm_apply _) _
  have hconvB' : OrbitalIntegralConverges (uB.val - 1) (νB.map (cosetHomeomorph ΘB.symm hHB)) := by
    intro c
    refine (integrable_orbitalIntegrand_map_cosetHomeomorph_iff ΘB.symm hHB
      (schwartzBruhatCompHomeomorph hB'.symm c) c ?_ νB).2 (hconvB _)
    intro g
    rw [← huB]
    show c (eB.symm _) = _
    simp only [map_mul, RingEquiv.symm_apply_apply]
    rfl
  rw [← integral_orbitalIntegrand_map_cosetHomeomorph ΘA.symm hHA gA bA hfA νA,
    ← integral_orbitalIntegrand_map_cosetHomeomorph ΘB.symm hHB gB bB hfB νB]
  exact hm hgen uA uB huA huB _ _ _ _ hcA' hcB' hTA' hTB' hconvB'

end Langlands.HarmonicAnalysis.UnitConjugation
