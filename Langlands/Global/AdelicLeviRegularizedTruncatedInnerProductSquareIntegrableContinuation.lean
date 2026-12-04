import Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductConverseFactorization
import Langlands.Global.AdelicLeviTwistedPairingSquareIntegrableConvergenceStatement
import Langlands.Global.AdelicRegularizedTruncatedInnerProductPolyExpStatement
import Langlands.Global.AdelicIwasawaCompatibleMeasureProof
import Langlands.Global.AdelicWavePacketCentreCoordinates
import Langlands.Global.AdelicNormalizedExponentDecompositionReduction
import Langlands.Automorphic.GroupSchemeHarishChandraFinitenessProof
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicEisensteinFamilyLinearity
import Langlands.Global.AdelicAutomorphicExponentDecompositionReduction
import Langlands.Global.AdelicLeadingCuspidalInjectivityReduction

/-! # A value of the continuation of the Levi integral of square-integrable forms

Lapid 2011, §5.2 (p.320) and Lemma 5 (2) (p.321). For forms `φ`, `ψ ∈ A^2_Q` on a standard parabolic
subgroup `Q`, the Levi integral `∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk` with the `A_Q`-central
exponents `ρ_Q` has a meromorphic continuation in `ω`: the theorem
`exists_hasRegularizedLeviTruncatedInnerProduct_of_squareIntegrable` gives a value of it at some
point (`HasRegularizedLeviTruncatedInnerProduct`), for every Haar measure on `M_Q(𝔸)` and every
continuous compactly supported weight, for `T` beyond a threshold. It assumes two propositions:
`RegularizedTruncatedInnerProductPolyExpStatement` (Lapid's Lemma 5 (2), which gives a value of the
continuation of `I_Q` off finitely many affine hyperplanes) and
`LeviTwistedTruncatedInnerProductSquareIntegrableConvergenceStatement` (absolute convergence of
the Levi integral near `ω = 0`).

Auxiliary results: the Levi integral is linear in the weight and in the measure
(`leviTwistedTruncatedInnerProduct_smul_weight_add`); coordinates on the centre
(`exists_normOneCentreCoordinates`); decompositions of all constant terms of an automorphic form
into polynomial orbits with one degree bound
(`StandardParabolicFamily.exists_constantTerm_polynomialOrbitDecomposition`); and a point off
finitely many affine hyperplanes (`exists_forall_apply_ne`). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Module TensorProduct Set
open scoped CategoryTheory.MonObj TensorProduct Classical CompactlySupported NNReal ENNReal

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  PositiveRealTorus ArthurParabolicSpaces SplitCentreCoordinates
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

section Linearity

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T

variable {n : ℕ}

/-- The integrand of the Levi integral is linear in the weight. -/
theorem leviTwistedPairingIntegrand_weight_add (SR SQ : Finset Roots) (Tp : V T)
    (e : (Fin n → ℝ) ≃ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set Roots)))
    (β₁ β₀ : (Fin n → ℝ) → ℝ) (a : ℝ)
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set Roots)))
    (ω : V T →ₗ[ℝ] ℂ) (φ ψ : AdelicGroupPoints F G → ℂ) (k : K)
    (q : AdelicGroupPoints F (Standard.leviScheme i ν (SQ : Set Roots))) :
    leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e (fun y => β₁ y + a * β₀ y) x x' ω φ ψ
        k q =
      leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e β₁ x x' ω φ ψ k q +
        (a : ℂ) * leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e β₀ x x' ω φ ψ k q := by
  simp only [leviTwistedPairingIntegrand]
  push_cast
  ring

/-- **The Levi integral is linear in the weight and in the measure.** If the Levi integrals for
the weights `β₁` and `β₀` converge absolutely at `ω` for the measure `μ_M`, then the Levi integral
for the weight `β₁ + a β₀` and the measure `r μ_M` is `r` times the corresponding combination. -/
theorem leviTwistedTruncatedInnerProduct_smul_weight_add (SQ : Finset Roots)
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν (SQ : Set Roots)))) [SFinite μM]
    (r : ℝ≥0) (Tp : V T)
    (e : (Fin n → ℝ) ≃ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set Roots)))
    (β₁ β₀ : (Fin n → ℝ) → ℝ) (a : ℝ)
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set Roots)))
    (φ ψ : AdelicGroupPoints F G → ℂ) (ω : V T →ₗ[ℝ] ℂ)
    (h₁ : IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK hρ SQ μM Tp e β₁ x x' φ ψ ω)
    (h₀ : IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK hρ SQ μM Tp e β₀ x x' φ ψ ω) :
    leviTwistedTruncatedInnerProduct hG hi D hK hρ SQ ((r : ℝ≥0∞) • μM) Tp e
        (fun y => β₁ y + a * β₀ y) x x' φ ψ ω =
      (r : ℂ) * (leviTwistedTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β₁ x x' φ ψ ω +
        (a : ℂ) * leviTwistedTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β₀ x x' φ ψ ω) := by
  simp only [leviTwistedTruncatedInnerProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun SR hSR => ?_
  have hsm : leviParabolicQuotientMeasure i ν (SR : Set Roots) (SQ : Set Roots)
      ((r : ℝ≥0∞) • μM) =
      (r : ℝ≥0∞) • leviParabolicQuotientMeasure i ν (SR : Set Roots) (SQ : Set Roots) μM := by
    unfold leviParabolicQuotientMeasure LeftCosetSpace.discreteQuotientMeasure
    exact LeftCosetSpace.quotientMeasure_smul _ μM _ _
  rw [hsm]
  set κ := compactHaarProbability F G K hK.isCompact
  set ν' := leviParabolicQuotientMeasure i ν (SR : Set Roots) (SQ : Set Roots) μM
  have : SFinite ν' := by
    unfold ν' leviParabolicQuotientMeasure LeftCosetSpace.discreteQuotientMeasure
      LeftCosetSpace.quotientMeasure
    infer_instance
  have hI₁ := h₁ SR hSR
  have hI₀ := h₀ SR hSR
  have hsplit : ∀ z : K × LeftCosetSpace (leviParabolicRationalSubgroup i ν
      (SR : Set Roots) (SQ : Set Roots)),
      leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e (fun y => β₁ y + a * β₀ y) x x' ω φ ψ
          z.1 z.2.out =
        leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e β₁ x x' ω φ ψ z.1 z.2.out +
          (a : ℂ) * leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e β₀ x x' ω φ ψ
            z.1 z.2.out := fun z =>
    leviTwistedPairingIntegrand_weight_add hG hi D hK hρ SR SQ Tp e β₁ β₀ a x x' ω φ ψ z.1
      z.2.out
  have hIa : Integrable (fun z : K × LeftCosetSpace (leviParabolicRationalSubgroup i ν
      (SR : Set Roots) (SQ : Set Roots)) =>
      leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e (fun y => β₁ y + a * β₀ y) x x' ω φ ψ
        z.1 z.2.out) (κ.prod ν') := by
    simp only [hsplit]
    exact hI₁.add (hI₀.const_mul _)
  have hinner : ∀ k : K,
      ∫ q, leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e (fun y => β₁ y + a * β₀ y) x x'
          ω φ ψ k q.out ∂((r : ℝ≥0∞) • ν') =
        (r : ℂ) * ∫ q, leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e
          (fun y => β₁ y + a * β₀ y) x x' ω φ ψ k q.out ∂ν' := by
    intro k
    rw [integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul]
  simp only [hinner]
  rw [integral_const_mul, ← integral_prod _ hIa, ← integral_prod _ hI₁, ← integral_prod _ hI₀]
  congr 1
  rw [← integral_const_mul, ← integral_add hI₁ (hI₀.const_mul _)]
  exact integral_congr_ae (Filter.Eventually.of_forall hsplit)

end Linearity

section Centre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]

/-- **Coordinates on the centre.** A basis `c` of `𝔞_G`, a Haar measure `μ₁` on
`G(𝔸)^1` and a map `s : ℝ^m → G(𝔸)` with `H_G(s(y)) = ∑_r y_r c_r` such that Haar measure on
`G(𝔸)` is `∫_{ℝ^m} ∫_{G(𝔸)^1} f(x s(y)) dμ₁(x) dy`: the data of
`RegularizedTruncatedInnerProductFactorizationStatement`, obtained from
`Langlands.Global.wavePacketCentreCoordinates`. -/
theorem exists_normOneCentreCoordinates (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) :
    ∃ (m : ℕ) (c : Fin m → V T), LinearIndependent ℝ c ∧
      Submodule.span ℝ (Set.range c) = relativeCentralDirections i ∧
    ∃ μ₁ : Measure (normOneSubgroup F G), μ₁.IsHaarMeasure ∧
    ∃ s : (Fin m → ℝ) → AdelicGroupPoints F G,
      (∀ (y : Fin m → ℝ) (χ : rationalCharacters G), characterLog F G (s y) χ =
        pair T (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] χ)) (∑ r, y r • c r)) ∧
      ∀ f : C_c(AdelicGroupPoints F G, ℂ), ∫ g, f g ∂(Measure.haar : Measure (AdelicGroupPoints F G)) =
        ∫ y, ∫ x, f ((x : AdelicGroupPoints F G) * s y) ∂μ₁ ∂(volume : Measure (Fin m → ℝ)) := by
  have hT := hi.isSplitSubtorus.1
  let : Module.Finite ℝ (V T) := hT.finite_realCocharacterSpace
  let : Module.Free ℝ (relativeCentralDirections i) := Module.Free.of_divisionRing ℝ _
  let m := finrank ℝ (relativeCentralDirections i)
  let bd := Module.finBasis ℝ (relativeCentralDirections i)
  let cd (j : Fin m) := (bd j : V T)
  have hcd : LinearIndependent ℝ cd :=
    bd.linearIndependent.map' (relativeCentralDirections i).subtype (Submodule.ker_subtype _)
  have hcdSpan : Submodule.span ℝ (Set.range cd) = relativeCentralDirections i :=
    (Submodule.span_range_subtype_eq_top_iff _ (fun j => (bd j).2)).mp bd.span_eq
  obtain ⟨fZ, aZ, hfZ, hlog, μ₁, hμ₁, hHaar, -⟩ :=
    Langlands.Global.wavePacketCentreCoordinates F G hG T i hi m bd
  let Z := RestrictionSplitCentre.canonicalTorus F G
  let iZ := RestrictionSplitCentre.canonicalComponent F G
  let sZ (y : Fin m → ℝ) := PositiveRealTorus.positivePointMap F G Z iZ (aZ y)
  have hsZ (y : Fin m → ℝ) :
      sZ y = map F Z.toGrp G (CommGroupScheme.groupHom fZ ≫ i) (aZ y) := by
    change map F Z.toGrp G iZ (aZ y).val =
      map F Z.toGrp G (CommGroupScheme.groupHom fZ ≫ i) (aZ y).val
    rw [hfZ]
  refine ⟨m, cd, hcd, hcdSpan, μ₁, hμ₁, sZ, fun y χ => ?_, fun f => hHaar f⟩
  rw [hsZ, InducedInnerProductIntegrable.map_comp_apply, characterLog_map, hlog y]
  rfl

end Centre

end Langlands.Global.ArthurTruncation

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  PositiveRealTorus Langlands.Automorphic.GroupSchemeFunctions

section Decomposition

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]

/-- The constant term along `S ≤ P` of an automorphic form on `U_P(𝔸) M_P(F) \ G(𝔸)` is a finite
sum of polynomial orbits with one degree bound. -/
theorem StandardParabolicFamily.exists_constantTerm_sum_polynomialOrbit
    (fam : StandardParabolicFamily F G) {K : Subgroup (AdelicGroupPoints F G)}
    (hKmax : IsMaximalCompactSubgroup F G K)
    (hKiw : IsIwasawaCompact (fam.p ⟨∅, Set.empty_subset _⟩) K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hrho : IsClosedSubgroup rho)
    {P S : StandardIndex F G fam.i fam.ν} (hS : S ≤ P)
    {φ : AdelicGroupPoints F G → ℂ}
    (hφ : fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho P φ) :
    ∃ (s : Finset (ComplexCharacterParameter F (fam.P S)))
      (c : ComplexCharacterParameter F (fam.P S) → AdelicGroupPoints F G → ℂ) (m : ℕ),
      fam.constantTerm S φ = ∑ lam ∈ s, c lam ∧
        ∀ lam ∈ s, fam.HasPolynomialOrbit S lam m (c lam) := by
  have hC := constantTermAutomorphy F G fam (K.comap (ofInfinite F G).toMonoidHom) rho
    hsmooth hrho P S hS φ hφ
  obtain ⟨s, c, hsum, hc⟩ :=
    fam.exists_exponentDecomposition_of_parabolicHarishChandraFiniteness
      parabolicHarishChandraFiniteness hKmax hKiw rho hsmooth hrho S hC
  have hex : ∀ lam : s, ∃ m : ℕ, fam.HasPolynomialOrbit S lam.1 m (c lam.1) :=
    fun lam => (hc lam.1 lam.2).2.1
  choose m hm using hex
  refine ⟨s, c, Finset.univ.sup m, hsum, fun lam hlam => ?_⟩
  have h1 := hm ⟨lam, hlam⟩
  have h2 : m ⟨lam, hlam⟩ ≤ Finset.univ.sup m := Finset.le_sup (f := m) (Finset.mem_univ _)
  exact fam.hasPolynomialOrbit_of_degree_le S h2 h1

/-- **Constant terms as finite sums of polynomial orbits.** Let `K` be a maximal compact subgroup
of `G(𝔸)` with `G(𝔸) = P₀(𝔸) K`, and `φ` automorphic on `U_P(𝔸) M_P(F) \ G(𝔸)` for a standard
parabolic `P` of a standard family. Then there are numbers `k_S`, unnormalized exponents
`λ_{S,j}` and functions `f_{S,j}` (`j < k_S`) and one degree bound `n` such that for every
standard `S ≤ P` the constant term `φ_S` is `∑_j f_{S,j}` and each `f_{S,j}` has the polynomial
orbit of exponent `λ_{S,j}` and degree at most `n` (`HasPolynomialOrbit`). The constant terms are
automorphic (`constantTermAutomorphy`) and decompose by Harish-Chandra's finiteness theorem
(`StandardParabolicFamily.exists_exponentDecomposition_of_parabolicHarishChandraFiniteness`);
there are finitely many standard parabolics, so one degree bound serves all of them. -/
theorem StandardParabolicFamily.exists_constantTerm_polynomialOrbitDecomposition
    (fam : StandardParabolicFamily F G) {K : Subgroup (AdelicGroupPoints F G)}
    (hKmax : IsMaximalCompactSubgroup F G K)
    (hKiw : IsIwasawaCompact (fam.p ⟨∅, Set.empty_subset _⟩) K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hrho : IsClosedSubgroup rho)
    (P : Langlands.Global.StandardIndex F G fam.i fam.ν) {φ : AdelicGroupPoints F G → ℂ}
    (hφ : fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho P φ) :
    ∃ (k : Langlands.Global.StandardIndex F G fam.i fam.ν → ℕ)
      (lam : ∀ S : Langlands.Global.StandardIndex F G fam.i fam.ν, Fin (k S) →
        ComplexCharacterParameter F (fam.P S))
      (f : ∀ S : Langlands.Global.StandardIndex F G fam.i fam.ν, Fin (k S) →
        AdelicGroupPoints F G → ℂ) (n : ℕ),
      (∀ S, S ≤ P → ∀ j, fam.HasPolynomialOrbit S (lam S j) n (f S j)) ∧
      (∀ S, S ≤ P → fam.constantTerm S φ = ∑ j, f S j) := by
  classical
  have hdata : ∀ S : Langlands.Global.StandardIndex F G fam.i fam.ν,
      ∃ (s : Finset (ComplexCharacterParameter F (fam.P S)))
        (c : ComplexCharacterParameter F (fam.P S) → AdelicGroupPoints F G → ℂ) (m : ℕ),
        S ≤ P → (fam.constantTerm S φ = ∑ lam ∈ s, c lam ∧
          ∀ lam ∈ s, fam.HasPolynomialOrbit S lam m (c lam)) := by
    intro S
    by_cases hS : S ≤ P
    · obtain ⟨s, c, m, h₁, h₂⟩ := fam.exists_constantTerm_sum_polynomialOrbit hKmax hKiw rho
        hsmooth hrho hS hφ
      exact ⟨s, c, m, fun _ => ⟨h₁, h₂⟩⟩
    · refine ⟨∅, fun _ _ => 0, 0, fun h => (hS h).elim⟩
  choose s c m hsc using hdata
  have : Finite (Langlands.Global.StandardIndex F G fam.i fam.ν) := fam.finite_standardIndex
  let : Fintype (Langlands.Global.StandardIndex F G fam.i fam.ν) := Fintype.ofFinite _
  refine ⟨fun S => (s S).card, fun S j => ((s S).equivFin.symm j).1,
    fun S j => c S ((s S).equivFin.symm j).1, Finset.univ.sup m, ?_, ?_⟩
  · intro S hS j
    exact fam.hasPolynomialOrbit_of_degree_le S (Finset.le_sup (f := m) (Finset.mem_univ S))
      ((hsc S hS).2 _ ((s S).equivFin.symm j).2)
  · intro S hS
    rw [(hsc S hS).1, ← Finset.sum_coe_sort (s S)]
    exact (Equiv.sum_comp (s S).equivFin.symm (fun lam => c S lam.1)).symm

end Decomposition

end Langlands.Global

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  PositiveRealTorus ArthurParabolicSpaces SplitCentreCoordinates
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

section Generic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **A point off finitely many affine hyperplanes.** For finitely many pairs `(v, c)` with
`v ≠ 0` in a finite-dimensional real vector space `V`, some `ω ∈ Hom_ℝ(V, ℂ)` has `ω(v) ≠ c` for
all of them. -/
theorem exists_forall_apply_ne (H : Finset (V × ℂ)) (hH : ∀ h ∈ H, h.1 ≠ 0) :
    ∃ ω : V →ₗ[ℝ] ℂ, ∀ h ∈ H, ω h.1 ≠ h.2 := by
  have : FiniteDimensional ℂ (V →ₗ[ℝ] ℂ) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  let L : H → (V →ₗ[ℝ] ℂ) →ₗ[ℂ] ℂ := fun h =>
    { toFun := fun ω => ω h.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : ∀ h, L h ≠ 0 := by
    intro h hz
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℝ (hH h.1 h.2)
    have h0 := LinearMap.congr_fun hz (Complex.ofRealLI.toLinearMap.comp f)
    apply hf
    simpa [L] using h0
  have hd := isOpenDenseInCoordinates_affineNonvanishing L (fun h => -h.1.2) hL
  let eC : (Fin (Module.finrank ℂ (V →ₗ[ℝ] ℂ)) → ℂ) ≃ₗ[ℂ] (V →ₗ[ℝ] ℂ) :=
    (Module.finBasis ℂ (V →ₗ[ℝ] ℂ)).equivFun.symm
  obtain ⟨z, hz⟩ := (hd _ eC).2.nonempty
  refine ⟨eC z, fun h hh => ?_⟩
  have := (mem_affineNonvanishing.mp hz) ⟨h, hh⟩
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk] at this
  intro heq
  exact this (by rw [heq, add_neg_cancel])

end Generic

end Langlands.Global.ArthurTruncation

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  PositiveRealTorus Langlands.Automorphic.GroupSchemeFunctions ArthurTruncation
  ArthurParabolicSpaces SplitCentreCoordinates Langlands.Analysis.Meromorphic

section Value

set_option maxHeartbeats 1000000 in
/-- **A value of the continuation of the Levi integral of square-integrable forms.** Assume
`RegularizedTruncatedInnerProductPolyExpStatement` and
`LeviTwistedTruncatedInnerProductSquareIntegrableConvergenceStatement`. For the data of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement` there is a threshold `c₀` such that,
for every standard parabolic `Q` (indexed by `S`), Haar measure `μ_M` on `M_Q(𝔸)`, linear
isomorphism `e : ℝⁿ ≃ X^*(Q) ⊗ ℝ`, continuous compactly supported weight `β`, forms
`φ`, `ψ ∈ A^2_Q` and `T` with `c₀ < α(T)` for all simple relative roots `α`, the meromorphic
continuation of the Levi integral of `φ`, `ψ` with the exponents `x = x' = ρ_Q` has a value
`v₁` at some point `ω₁`. -/
theorem exists_hasRegularizedLeviTruncatedInnerProduct_of_squareIntegrable
    (hPE : RegularizedTruncatedInnerProductPolyExpStatement)
    (hS1 : LeviTwistedTruncatedInnerProductSquareIntegrableConvergenceStatement)
    {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
    {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    {K : Subgroup (AdelicGroupPoints F G)} (hKmax : IsMaximalCompactSubgroup F G K)
    (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν,
      IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
    (hpos : ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      AdelicSiegelFactors.IsSiegelAlgebraicSetup F G T i ν T₀ j →
        AdelicSiegelFactors.IsPositiveTorusCompatible F G T i ν T₀ j K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (hrho : IsClosedSubgroup rho) :
    ∃ c₀ : ℝ,
    ∀ (S : ArthurTruncation.StandardIndex hG hi ν)
      (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν S.roots))), μM.IsHaarMeasure →
    ∀ (n : ℕ) (e : (Fin n → ℝ) ≃ₗ[ℝ]
        RealCharacterParameter F (Standard.parabolicScheme i ν S.roots))
      (β : (Fin n → ℝ) → ℝ), Continuous β → HasCompactSupport β →
    ∀ (φ ψ : AdelicGroupPoints F G → ℂ),
      IsSquareIntegrableInducedForm K (hK S).isCompact rho hsmooth hcalc
        (Standard.parabolicHom i ν S.roots) (Standard.unipotentToParabolic i ν S.roots)
        (Standard.leviToParabolic i ν S.roots) φ →
      IsSquareIntegrableInducedForm K (hK S).isCompact rho hsmooth hcalc
        (Standard.parabolicHom i ν S.roots) (Standard.unipotentToParabolic i ν S.roots)
        (Standard.leviToParabolic i ν S.roots) ψ →
    ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) →
    ∃ (ω₁ : V T →ₗ[ℝ] ℂ) (v₁ : ℂ),
      HasRegularizedLeviTruncatedInnerProduct hG hi D hK₀ hρ S.1 μM Tp e β
        (halfModulusParameter F _) (halfModulusParameter F _) φ ψ ω₁ v₁ := by
  classical
  let 𝓕 := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  have hT := hi.isSplitSubtorus.1
  let : Module.Finite ℝ (V T) := hT.finite_realCocharacterSpace
  have : FiniteDimensional ℂ (V T →ₗ[ℝ] ℂ) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  obtain ⟨m, c, hc, hcspan, μ₁, hμ₁, s, hs, hCc⟩ := exists_normOneCentreCoordinates hG hi
  have := hμ₁
  obtain ⟨c₁, H, hH, hPE'⟩ := hPE F G T i ν hG hi hν D hρ K hKmax hK₀ hK hpos rho hsmooth hrho
    μ₁ hμ₁
  obtain ⟨c₂, hS1'⟩ := hS1 F G T i ν hG hi hν D hρ K hKmax hK₀ hK hpos rho hsmooth hcalc hrho
  refine ⟨max c₁ c₂, fun S μM hμM n e β hβc hβs φ ψ hφ hψ Tp hTp => ?_⟩
  have := hμM
  have hT₁ : ∀ α ∈ simpleRelativeRoots i ν, c₁ < eval T α Tp :=
    fun α hα => (le_max_left _ _).trans_lt (hTp α hα)
  have hT₂ : ∀ α ∈ simpleRelativeRoots i ν, c₂ < eval T α Tp :=
    fun α hα => (le_max_right _ _).trans_lt (hTp α hα)
  have hSQ : S.1 ⊆ simpleFinset ν hG hi := Finset.mem_powerset.mp S.2
  have hSr : S.roots ⊆ simpleRelativeRoots i ν := fun α hα =>
    (mem_simpleFinset hG hi).mp (hSQ hα)
  -- the forms are automorphic on the standard parabolic subgroup `Q` of the family
  let I : Langlands.Global.StandardIndex F G i ν := ⟨S.roots, hSr⟩
  have hIdx : 𝓕.finsetIndex S.1 = I := Subtype.ext (finsetIndex_val_eq hG hi hν hSQ)
  have hφa : 𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex S.1) φ := by
    rw [hIdx]
    exact hφ.1
  have hψa : 𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex S.1) ψ := by
    rw [hIdx]
    exact hψ.1
  have hφc : Continuous φ := hφ.1.2.1.1
  have hψc : Continuous ψ := hψ.1.2.1.1
  -- finite decompositions of the constant terms into polynomial orbits
  obtain ⟨k, lam, f, n₁, hf, hfsum⟩ :=
    𝓕.exists_constantTerm_polynomialOrbitDecomposition hKmax hK₀ rho hsmooth hrho
      (𝓕.finsetIndex S.1) hφa
  obtain ⟨k', lam', f', n₂, hf', hfsum'⟩ :=
    𝓕.exists_constantTerm_polynomialOrbitDecomposition hKmax hK₀ rho hsmooth hrho
      (𝓕.finsetIndex S.1) hψa
  have : Finite (Langlands.Global.StandardIndex F G 𝓕.i 𝓕.ν) := 𝓕.finite_standardIndex
  let : Fintype (Langlands.Global.StandardIndex F G 𝓕.i 𝓕.ν) := Fintype.ofFinite _
  have : Finite (Langlands.Global.StandardIndex F G i ν) := 𝓕.finite_standardIndex
  let : Fintype (Langlands.Global.StandardIndex F G i ν) := Fintype.ofFinite _
  -- a value of the continuation of `I_Q` at a point `ω₀` off the hyperplanes
  obtain ⟨l, hl⟩ := hPE' (max (Finset.univ.sup k) (Finset.univ.sup k')) (max n₁ n₂)
  obtain ⟨ω₀, hω₀⟩ := ArthurTruncation.exists_forall_apply_ne (H S.1 k k' lam lam')
    (hH S.1 k k' lam lam')
  have hPEv := hl S.1 hSQ k k'
    (fun S' => (Finset.le_sup (f := k) (Finset.mem_univ S')).trans (le_max_left _ _))
    (fun S' => (Finset.le_sup (f := k') (Finset.mem_univ S')).trans (le_max_right _ _))
    lam lam' φ ψ hφa hψa f f'
    (fun S' hS' j => 𝓕.hasPolynomialOrbit_of_degree_le S' (le_max_left _ _) (hf S' hS' j))
    (fun S' hS' j => 𝓕.hasPolynomialOrbit_of_degree_le S' (le_max_right _ _) (hf' S' hS' j))
    hfsum hfsum' ω₀ hω₀
  obtain ⟨u, hu⟩ := hPEv.1 Tp hT₁
  -- a Haar measure on `M_Q(𝔸)` compatible with the Iwasawa decomposition, and the comparison
  have : IsClosedImmersion (𝓕.p I).hom.hom.left := 𝓕.isClosedImmersion_p I
  have : IsClosedImmersion (𝓕.iU I ≫ 𝓕.p I).hom.hom.left := 𝓕.closedU I
  have : IsAffine (𝓕.P I).X.left := 𝓕.affineP I
  have : IsAffine (𝓕.M I).X.left := 𝓕.affineM I
  have : LocallyOfFiniteType (𝓕.M I).X.hom := 𝓕.finiteTypeM I
  have : IsAffine (𝓕.U I).X.left := 𝓕.affineU I
  obtain ⟨μM', hμM'h, hμM'⟩ : ∃ μM' : Measure (AdelicGroupPoints F
      (Standard.leviScheme i ν S.roots)), μM'.IsHaarMeasure ∧
      IsIwasawaCompatibleMeasure K (hK S).isCompact (Standard.parabolicHom i ν S.roots)
        (Standard.unipotentToParabolic i ν S.roots) (Standard.leviToParabolic i ν S.roots) μM' :=
    iwasawaCompatibleMeasureExistence F G (𝓕.P I) (𝓕.M I) (𝓕.U I) (𝓕.A I) (𝓕.p I) (𝓕.iU I)
      (𝓕.l I) (𝓕.a I) (𝓕.rootPresentation I) hG (𝓕.isUnipotentRadical I) K (hK S) hKmax
  have := hμM'h
  set r : ℝ≥0 := Measure.haarScalarFactor μM μM' with hr
  have hμeq : μM = (r : ℝ≥0∞) • μM' := by
    rw [hr, ← ENNReal.smul_def]
    exact Measure.isMulLeftInvariant_eq_smul μM μM'
  -- the weight `β` as a combination of two weights of integral `1`
  let bump : ContDiffBump (0 : Fin n → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let β₀ : (Fin n → ℝ) → ℝ := bump.normed volume
  have hβ₀c : Continuous β₀ := bump.continuous_normed
  have hβ₀s : HasCompactSupport β₀ := bump.hasCompactSupport_normed
  have hβ₀1 : ∫ y, β₀ y = 1 := bump.integral_normed
  let a : ℝ := (∫ y, β y) - 1
  obtain ⟨β₁, hβ₁⟩ : ∃ β₁ : (Fin n → ℝ) → ℝ, β₁ = fun y => β y - a * β₀ y := ⟨_, rfl⟩
  have hβ₁c : Continuous β₁ := hβ₁ ▸ hβc.sub (continuous_const.mul hβ₀c)
  have hβ₁s : HasCompactSupport β₁ := hβ₁ ▸ hβs.sub (hβ₀s.mul_left (f := fun _ => a))
  have hβ₁1 : ∫ y, β₁ y = 1 := by
    rw [hβ₁, integral_sub (hβc.integrable_of_hasCompactSupport hβs)
      ((hβ₀c.integrable_of_hasCompactSupport hβ₀s).const_mul a), integral_const_mul, hβ₀1]
    ring
  have hβeq : β = fun y => β₁ y + a * β₀ y := by
    funext y
    rw [hβ₁]
    ring
  -- convergence near `0`
  obtain ⟨W₁, hW₁o, hW₁0, hW₁⟩ := hS1' S μM' hμM'h n e β₁ hβ₁c hβ₁s φ ψ hφ hψ Tp hT₂
  obtain ⟨W₀, hW₀o, hW₀0, hW₀⟩ := hS1' S μM' hμM'h n e β₀ hβ₀c hβ₀s φ ψ hφ hψ Tp hT₂
  obtain ⟨W, hWo, hW0, hW⟩ := hS1' S μM hμM n e β hβc hβs φ ψ hφ hψ Tp hT₂
  -- values of the continuations of the Levi integrals for `μM'` and the weights `β₁`, `β₀`
  have hv₁ := hasRegularizedLeviTruncatedInnerProduct_of_hasRegularizedTruncatedInnerProduct hG hi
    hν D hK₀ hρ hSQ Tp hφc hψc hφa.1 hψa.1 (halfModulusParameter F _)
    (halfModulusParameter F _) hφ.2.1 hψ.2.1 hc hcspan μ₁ s hs hCc μM' hμM'h hμM' e
    hβ₁c.measurable hβ₁1 hW₁o ⟨0, hW₁0⟩ hW₁ hu
  have hv₀ := hasRegularizedLeviTruncatedInnerProduct_of_hasRegularizedTruncatedInnerProduct hG hi
    hν D hK₀ hρ hSQ Tp hφc hψc hφa.1 hψa.1 (halfModulusParameter F _)
    (halfModulusParameter F _) hφ.2.1 hψ.2.1 hc hcspan μ₁ s hs hCc μM' hμM'h hμM' e
    hβ₀c.measurable hβ₀1 hW₀o ⟨0, hW₀0⟩ hW₀ hu
  -- the combination
  have hsum := hasContinuationValue_sum (Finset.univ : Finset (Fin 2))
    (J := ![fun ω => leviTwistedTruncatedInnerProduct hG hi D hK₀ hρ S.1 μM' Tp e β₁
        (halfModulusParameter F _) (halfModulusParameter F _) φ ψ ω,
      fun ω => leviTwistedTruncatedInnerProduct hG hi D hK₀ hρ S.1 μM' Tp e β₀
        (halfModulusParameter F _) (halfModulusParameter F _) φ ψ ω])
    (C := ![{ω | IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK₀ hρ S.1 μM' Tp e β₁
        (halfModulusParameter F _) (halfModulusParameter F _) φ ψ ω},
      {ω | IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK₀ hρ S.1 μM' Tp e β₀
        (halfModulusParameter F _) (halfModulusParameter F _) φ ψ ω}])
    (fun j _ => by
      fin_cases j
      · exact isConvexHolomorphicOn_leviTwistedTruncatedInnerProduct hG hi hν D hK₀ hρ μM' Tp e
          β₁ _ _ hSQ φ ψ
      · exact isConvexHolomorphicOn_leviTwistedTruncatedInnerProduct hG hi hν D hK₀ hρ μM' Tp e
          β₀ _ _ hSQ φ ψ)
    ![(r : ℂ), (r : ℂ) * a] (ω₀ := ω₀) (v := ![_, _])
    (fun j _ => by
      fin_cases j
      · exact hv₁
      · exact hv₀)
    (J' := fun ω => leviTwistedTruncatedInnerProduct hG hi D hK₀ hρ S.1 μM Tp e β
      (halfModulusParameter F _) (halfModulusParameter F _) φ ψ ω)
    (C' := {ω | IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK₀ hρ S.1 μM Tp e β
      (halfModulusParameter F _) (halfModulusParameter F _) φ ψ ω})
    (W := W ∩ W₁ ∩ W₀)
    (fun N e' => by
      rw [preimage_inter, preimage_inter]
      exact ((hWo N e').inter (hW₁o N e')).inter (hW₀o N e'))
    ⟨0, ⟨hW0, hW₁0⟩, hW₀0⟩
    (fun ω hω j _ => by
      fin_cases j
      · exact hW₁ ω hω.1.2
      · exact hW₀ ω hω.2)
    (fun ω hω => hW ω hω.1.1)
    (fun ω hω => by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hμeq, hβeq, leviTwistedTruncatedInnerProduct_smul_weight_add hG hi D hK₀ hρ S.1 μM' r
        Tp e β₁ β₀ a _ _ φ ψ ω (hW₁ ω hω.1.2) (hW₀ ω hω.2)]
      ring)
  exact ⟨ω₀, _, (hasRegularizedLeviTruncatedInnerProduct_iff hG hi D hK₀ hρ μM Tp e β _ _ φ ψ ω₀
    _).mpr hsum⟩

end Value

end Langlands.Global
