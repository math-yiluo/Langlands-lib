import Langlands.Shimura.PEL.HarrisCMAutomorphicMatsushimaHeckeStatement
import Langlands.Shimura.PEL.HarrisCentralAdjoint
import Langlands.Shimura.PEL.HarrisKottwitzCohomologyFiniteness
import Langlands.Shimura.LocallyFiniteIntertwinerCount
import Langlands.Shimura.RelativeCohomologyHeckeDecomposition
import Langlands.Shimura.Unitary.HarrisUnitaryCoefficientCohomology
import Langlands.Representation.Archimedean.RelativeCohomologyCharacter

/-! # Hecke multiplicities in the cohomology of automorphic forms as a count

Let `K` be a number field embedded in `ℂ`, and let `ρ` act on a finite-dimensional `K`-space `W`
with central character `χ` on the real centre; let `χ₀ = (χ|_{ℝ>0})⁻¹` on the positive real
scalars. In `⊕_χ' H^i(𝔤_ℂ, K_∞; 𝒜_χ' ⊗ W_{χ'⁻¹})` every summand with `χ' ≠ χ₀` vanishes; the
summand `χ' = χ₀` is the one possibly nonzero summand, and its coefficient space `W_{χ₀⁻¹}` is
all of `ξ = ℂ ⊗_K W`. Let `𝒜_χ₀` be the internal direct sum of the images of injective maps
`Ψ_t : (P_t)_K ⊗ U_t → 𝒜_χ₀` intertwining the three actions, with irreducible admissible `σ_t`
on `U_t`, let `J` be compact open and `π` irreducible admissible with `π^J ≠ 0`. For a finite set
`F` of indices `t` with `σ_t ≅ π` containing every such `t` with `H^i(𝔤_ℂ, K_∞; P_t ⊗ ξ) ≠ 0`,
the multiplicity of `π` in the `J`-fixed vectors is `∑_{t ∈ F} dim H^i(𝔤_ℂ, K_∞; P_t ⊗ ξ)`:

* `scalarCharacter`: the restriction `a ↦ χ(a)` of a central character to the positive real
  scalars;
* `coefficientCharacterVectors_eq_top`, `coefficientCharacterVectors_eq_bot`;
* `finrank_heckeHom_automorphicCohomology_eq_sum`: the count.

See `HarrisAutomorphicHeckeCohomologyCount.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 60000
set_option synthInstance.maxSize 128

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra KottwitzReal Langlands.Archimedean Langlands.Shimura.LevelHecke

attribute [local instance 100] LieRing.ofAssociativeRing
-- `AlternatingMap.instModuleAddCommGroup` (imported through `ExteriorAlgebra.OfAlternating`) gives
-- the cochain spaces a module structure that is not syntactically the one in the statement of
-- Matsushima's formula, which makes matching against that statement very slow.
attribute [-instance] AlternatingMap.instModuleAddCommGroup
set_option backward.isDefEq.respectTransparency false

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- The restriction `a ↦ χ(a)` of a character of the real centre to the positive real scalars. -/
def scalarCharacter (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ) :
    positiveRealScalars →* ℂˣ :=
  MonoidHom.mk' (fun a => χ (scalarCentral D.rationalInvolution a.1)) fun a b => by
    rw [← map_mul]
    exact congrArg χ (Subtype.ext (map_mul (scalarPoint D.rationalInvolution) a.1 b.1))

omit [IsScalarTower E F A] in
theorem scalarCharacter_apply (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)
    (a : positiveRealScalars) :
    scalarCharacter D χ a = χ (scalarCentral D.rationalInvolution a.1) :=
  rfl

/-- Relative cohomology of a tensor product with a zero coefficient module vanishes. -/
theorem _root_.Langlands.Archimedean.HarishChandraPair.tensorCohomology_subsingleton_of_subsingleton_right
    {K L V W : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [Subsingleton W] (P : HarishChandraPair K L)
    (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (σK : Representation ℂ K W)
    (σ : L →ₗ⁅ℂ⁆ Module.End ℂ W) (q : ℕ) : Subsingleton (P.tensorCohomology ρ π σK σ q) := by
  have : Subsingleton (V ⊗[ℂ] W) := by
    constructor
    intro x y
    have h0 : ∀ x : V ⊗[ℂ] W, x = 0 := fun x => by
      induction x using TensorProduct.inductionOn with
      | tmul v e => rw [Subsingleton.elim e 0, TensorProduct.tmul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    rw [h0 x, h0 y]
  exact P.cohomology_subsingleton_of_subsingleton _ _ q

/-- **Hecke multiplicity in a direct sum with one possibly nonzero summand.** Let `σ i` be
representations on quotient modules `M i ⧸ p i`, all zero except the summand `i₀`, and let the
summand `i₀` be decomposed into irreducible admissible representations `N t` by inclusions
intertwining the group actions. If `π` is irreducible admissible with `π^J ≠ 0` and the set `S`
of summands equivalent to `π` is finite, then `dim Hom_{H(J)}(π^J, (⨁ i, M i ⧸ p i)^J) = |S|`. -/
theorem _root_.Langlands.Shimura.LevelHecke.finrank_heckeHom_quotientDirectSumFixedVectors_eq_card
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (J : CompactOpenLevel G)
    {U' : Type*} [AddCommGroup U'] [Module ℂ U'] (π : Representation ℂ G U')
    {ι : Type*} [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    {p : ∀ i, Submodule ℂ (M i)} (σ : ∀ i, Representation ℂ G (M i ⧸ p i)) (i₀ : ι)
    (hsub : ∀ i, i ≠ i₀ → Subsingleton (M i ⧸ p i))
    {T : Type*} {N : T → Type*} [∀ t, AddCommGroup (N t)] [∀ t, Module ℂ (N t)]
    {σN : ∀ t, Representation ℂ G (N t)} (d : LocallyFiniteDecomposition ℂ (M i₀ ⧸ p i₀) N)
    (hi : ∀ t g, d.inclusion t ∘ₗ σN t g = σ i₀ g ∘ₗ d.inclusion t)
    (hπ : IsAdmissible π) (hπi : π.IsIrreducible) (hJ : fixedVectors π J.subgroup ≠ ⊥)
    (hN : ∀ t, IsAdmissible (σN t)) (hNi : ∀ t, (σN t).IsIrreducible)
    (S : Finset T) (hS : ∀ t, t ∈ S ↔ Nonempty (π.Equiv (σN t))) :
    Module.finrank ℂ (fixedVectors π J.subgroup →ₗ[LevelHeckeAlgebra ℂ J.subgroup]
      quotientDirectSumFixedVectors σ J.subgroup) = S.card := by
  let := quotientDirectSumAddCommGroup p
  let e := directSumSingleEquiv (R := ℂ) (β := fun i => M i ⧸ p i) i₀ hsub
  have hi' : ∀ t g, (d.congr e).inclusion t ∘ₗ σN t g =
      Representation.directSum σ g ∘ₗ (d.congr e).inclusion t := by
    intro t g
    refine LinearMap.ext fun u => ?_
    refine (congrArg (DirectSum.lof ℂ ι (fun i => M i ⧸ p i) i₀)
      (LinearMap.congr_fun (hi t g) u)).trans ?_
    exact (DirectSum.lmap_lof (ι := ι) (R := ℂ) (fun i => σ i g) i₀ (d.inclusion t u)).symm
  exact finrank_heckeHom_fixedVectors_eq_card J π (d.congr e) hi' hπ hπi hJ hN hNi S hS

/-- **Hecke multiplicity in a direct sum with one possibly nonzero summand, as a sum.** In the
situation of `finrank_heckeHom_quotientDirectSumFixedVectors_eq_card`, let the summand `i₀` be decomposed
into `n t` copies of `N t` for each `t`. If `F` is a finite set of indices `t` with `N t ≅ π`
containing every such `t` with `n t ≠ 0`, then
`dim Hom_{H(J)}(π^J, (⨁ i, M i ⧸ p i)^J) = ∑_{t ∈ F} n t`. -/
theorem _root_.Langlands.Shimura.LevelHecke.finrank_heckeHom_quotientDirectSumFixedVectors_eq_sum
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (J : CompactOpenLevel G)
    {U' : Type*} [AddCommGroup U'] [Module ℂ U'] (π : Representation ℂ G U')
    {ι : Type*} [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    {p : ∀ i, Submodule ℂ (M i)} (σ : ∀ i, Representation ℂ G (M i ⧸ p i)) (i₀ : ι)
    (hsub : ∀ i, i ≠ i₀ → Subsingleton (M i ⧸ p i))
    {T : Type*} {n : T → ℕ} {N : T → Type*} [∀ t, AddCommGroup (N t)] [∀ t, Module ℂ (N t)]
    {σN : ∀ t, Representation ℂ G (N t)}
    (d : LocallyFiniteDecomposition ℂ (M i₀ ⧸ p i₀) (fun s : Σ t, Fin (n t) => N s.1))
    (hi : ∀ s g, d.inclusion s ∘ₗ σN s.1 g = σ i₀ g ∘ₗ d.inclusion s)
    (hπ : IsAdmissible π) (hπi : π.IsIrreducible) (hJ : fixedVectors π J.subgroup ≠ ⊥)
    (hN : ∀ t, IsAdmissible (σN t)) (hNi : ∀ t, (σN t).IsIrreducible)
    (F : Finset T) (hF : ∀ t ∈ F, Nonempty (π.Equiv (σN t)))
    (hF' : ∀ t, Nonempty (π.Equiv (σN t)) → n t ≠ 0 → t ∈ F) :
    Module.finrank ℂ (fixedVectors π J.subgroup →ₗ[LevelHeckeAlgebra ℂ J.subgroup]
      quotientDirectSumFixedVectors σ J.subgroup) = ∑ t ∈ F, n t := by
  refine (finrank_heckeHom_quotientDirectSumFixedVectors_eq_card J π σ i₀ hsub
    (σN := fun s => σN s.1) d hi hπ hπi hJ (fun s => hN s.1) (fun s => hNi s.1)
    (F.sigma fun _ => Finset.univ) fun s => ⟨fun h => hF s.1 (Finset.mem_sigma.mp h).1,
      fun h => Finset.mem_sigma.mpr ⟨hF' s.1 h (Fin.pos s.2).ne', Finset.mem_univ _⟩⟩).trans ?_
  rw [Finset.card_sigma]
  exact Finset.sum_congr rfl fun t _ => Finset.card_fin _

section Coefficients

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}

/-- A positive real scalar acts on the complexified coefficients through the central
character. -/
theorem coefficientKRepresentation_positiveRealScalar
    (hχ : HasCentralCharacter D.rationalInvolution (D.coefficientRepresentation ρ) χ)
    (a : positiveRealScalars) (v : ℂ ⊗[K] W) :
    D.coefficientKRepresentation C ρ (D.positiveRealScalarStabilizer C a) v =
      (scalarCharacter D χ a : ℂ) • v :=
  hχ (scalarCentral D.rationalInvolution a.1) v

/-- The coefficient vectors on which the positive real scalars act by the restriction of the
central character are all coefficient vectors. -/
theorem coefficientCharacterVectors_eq_top
    (hχ : HasCentralCharacter D.rationalInvolution (D.coefficientRepresentation ρ) χ)
    (χ' : positiveRealScalars →* ℂˣ) (h : χ' = scalarCharacter D χ) :
    D.coefficientCharacterVectors C (D.positiveRealScalarStabilizer C) χ' ρ = ⊤ := by
  subst h
  exact eq_top_iff.mpr fun v _ => (mem_characterVectors _ _ _).mpr fun a =>
    coefficientKRepresentation_positiveRealScalar D C ρ hχ a v

/-- For any other character of the positive real scalars there are no nonzero coefficient
vectors. -/
theorem coefficientCharacterVectors_eq_bot
    (hχ : HasCentralCharacter D.rationalInvolution (D.coefficientRepresentation ρ) χ)
    (χ' : positiveRealScalars →* ℂˣ) (h : χ' ≠ scalarCharacter D χ) :
    D.coefficientCharacterVectors C (D.positiveRealScalarStabilizer C) χ' ρ = ⊥ := by
  obtain ⟨a, ha⟩ : ∃ a, χ' a ≠ scalarCharacter D χ a :=
    not_forall.mp fun hne => h (MonoidHom.ext hne)
  refine eq_bot_iff.mpr fun v hv => ?_
  have h1 := (mem_characterVectors _ _ _).mp hv a
  have h2 := coefficientKRepresentation_positiveRealScalar D C ρ hχ a v
  have h3 : ((χ' a : ℂ) - (scalarCharacter D χ a : ℂ)) • v = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr (h1.symm.trans h2)
  rcases smul_eq_zero.mp h3 with h4 | h4
  · exact absurd (Units.ext (sub_eq_zero.mp h4)) ha
  · exact (Submodule.mem_bot ℂ).mpr h4

/-- For the restriction `χ'` of the central character, the cohomology of `P` with coefficients
in the `χ'`-eigenvectors of `ξ` is the relative cohomology of `P` with coefficients `ξ`. -/
def coefficientCharacterCohomologyEquiv
    (hχ : HasCentralCharacter D.rationalInvolution (D.coefficientRepresentation ρ) χ)
    (χ' : positiveRealScalars →* ℂˣ) (h : χ' = scalarCharacter D χ)
    (P : RealRepresentation.{0,0,0,0} D C) (i : ℕ) :
    (D.archimedeanPair C).tensorCohomology P.compactAction P.lie
      (D.coefficientCharacterKAction C (D.positiveRealScalarStabilizer C) χ'
        (D.positiveRealScalarStabilizer_commute C) ρ)
      (D.coefficientCharacterLieAction C (D.positiveRealScalarStabilizer C) χ'
        (D.positiveRealScalarStabilizer_ad C) ρ) i ≃ₗ[ℂ]
      relativeCohomology D C ρ P i :=
  have htop := coefficientCharacterVectors_eq_top D C ρ hχ χ' h
  have hσ : ∀ a k, D.coefficientKRepresentation C ρ (D.positiveRealScalarStabilizer C a) *
      D.coefficientKRepresentation C ρ k =
        D.coefficientKRepresentation C ρ k *
          D.coefficientKRepresentation C ρ (D.positiveRealScalarStabilizer C a) := fun a k => by
    rw [← map_mul, ← map_mul, (D.positiveRealScalarStabilizer_commute C a k).eq]
  (D.archimedeanPair C).cohomologyEquivOfBijective
    (HarishChandraPair.tensorCharacterInclusion (ρ := P.compactAction) (π := P.lie)
      (D.coefficientKRepresentation C ρ) (D.coefficientLie ρ) (D.positiveRealScalarStabilizer C)
      χ' hσ (D.coefficientCentralKAction_commute_lie C (D.positiveRealScalarStabilizer C)
        (D.positiveRealScalarStabilizer_ad C) ρ))
    (by
      have h' : (HarishChandraPair.tensorCharacterInclusion (ρ := P.compactAction) (π := P.lie)
          (D.coefficientKRepresentation C ρ) (D.coefficientLie ρ)
          (D.positiveRealScalarStabilizer C) χ' hσ
          (D.coefficientCentralKAction_commute_lie C (D.positiveRealScalarStabilizer C)
            (D.positiveRealScalarStabilizer_ad C) ρ)).1 =
          ((LinearEquiv.ofTop _ htop).lTensor P.finitePart.toSubmodule).toLinearMap :=
        TensorProduct.ext' fun _ _ => rfl
      rw [h']
      exact LinearEquiv.bijective _) i

theorem finrank_coefficientCharacterCohomology
    (hχ : HasCentralCharacter D.rationalInvolution (D.coefficientRepresentation ρ) χ)
    (χ' : positiveRealScalars →* ℂˣ) (h : χ' = scalarCharacter D χ)
    (P : RealRepresentation.{0,0,0,0} D C) (i : ℕ) :
    Module.finrank ℂ ((D.archimedeanPair C).tensorCohomology P.compactAction P.lie
      (D.coefficientCharacterKAction C (D.positiveRealScalarStabilizer C) χ'
        (D.positiveRealScalarStabilizer_commute C) ρ)
      (D.coefficientCharacterLieAction C (D.positiveRealScalarStabilizer C) χ'
        (D.positiveRealScalarStabilizer_ad C) ρ) i) =
      Module.finrank ℂ (relativeCohomology D C ρ P i) :=
  (coefficientCharacterCohomologyEquiv D C ρ hχ χ' h P i).finrank_eq

theorem finiteDimensional_coefficientCharacterCohomology [Module.Finite K W]
    (hχ : HasCentralCharacter D.rationalInvolution (D.coefficientRepresentation ρ) χ)
    (χ' : positiveRealScalars →* ℂˣ) (h : χ' = scalarCharacter D χ)
    (P : RealRepresentation.{0,0,0,0} D C) (i : ℕ) :
    FiniteDimensional ℂ ((D.archimedeanPair C).tensorCohomology P.compactAction P.lie
      (D.coefficientCharacterKAction C (D.positiveRealScalarStabilizer C) χ'
        (D.positiveRealScalarStabilizer_commute C) ρ)
      (D.coefficientCharacterLieAction C (D.positiveRealScalarStabilizer C) χ'
        (D.positiveRealScalarStabilizer_ad C) ρ) i) := by
  have := finiteDimensional_relativeCohomology D C ρ P i
  exact (coefficientCharacterCohomologyEquiv D C ρ hχ χ' h P i).symm.finiteDimensional

/-- For a character `χ'` of the positive real scalars other than the inverse of the restricted
central character, the summand `χ'` of the cohomology of automorphic forms vanishes. -/
theorem automorphicCharacterCohomology_subsingleton
    (hχ : HasCentralCharacter D.rationalInvolution (D.coefficientRepresentation ρ) χ) (i : ℕ)
    (χ' : positiveRealScalars →* ℂˣ) (hχ' : χ' ≠ (scalarCharacter D χ)⁻¹) :
    Subsingleton ((D.archimedeanPair C).tensorCohomology
      (V := ↥(D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ'))
      (W := ↥(D.coefficientCharacterVectors C (D.positiveRealScalarStabilizer C) χ'⁻¹ ρ))
      (D.automorphicCharacterKAction C (D.positiveRealScalarStabilizer C) χ'
        (D.positiveRealScalarStabilizer_commute C))
      (D.automorphicCharacterLieAction C (D.positiveRealScalarStabilizer C) χ'
        (D.positiveRealScalarStabilizer_ad C))
      (D.coefficientCharacterKAction C (D.positiveRealScalarStabilizer C) χ'⁻¹
        (D.positiveRealScalarStabilizer_commute C) ρ)
      (D.coefficientCharacterLieAction C (D.positiveRealScalarStabilizer C) χ'⁻¹
        (D.positiveRealScalarStabilizer_ad C) ρ) i) := by
  have hbot := coefficientCharacterVectors_eq_bot D C ρ hχ χ'⁻¹ fun h =>
    hχ' (MonoidHom.ext fun a => by rw [← h]; exact (inv_inv (χ' a)).symm)
  have hE : Subsingleton
      (D.coefficientCharacterVectors C (D.positiveRealScalarStabilizer C) χ'⁻¹ ρ) :=
    ⟨fun a b => by
      have ha : (a : ℂ ⊗[K] W) = 0 := (Submodule.mem_bot ℂ).mp (by rw [← hbot]; exact a.2)
      have hb : (b : ℂ ⊗[K] W) = 0 := (Submodule.mem_bot ℂ).mp (by rw [← hbot]; exact b.2)
      exact Subtype.ext (ha.trans hb.symm)⟩
  exact HarishChandraPair.tensorCohomology_subsingleton_of_subsingleton_right
    (D.archimedeanPair C) _ _ _ _ i

/-- **The Hecke multiplicity in the cohomology of automorphic forms.** Let `ρ` act on a
finite-dimensional `K`-space `W` with central character `χ` and `χ₀ = (scalarCharacter χ)⁻¹`. Let
`𝒜_χ₀` be the internal direct sum of the images of injective maps `Ψ_t : (P_t)_K ⊗ U_t → 𝒜_χ₀`
intertwining the actions of `K_∞`, `𝔤_ℂ` and `GG(𝔸_f)`, with irreducible admissible `σ_t`. Let
`J` be compact open, `π` irreducible admissible with `π^J ≠ 0`, and let `F` be a finite set of indices `t` with `σ_t ≅ π` containing every such `t` with
`H^i(𝔤_ℂ, K_∞; P_t ⊗ ξ) ≠ 0`. Then `dim Hom_{H(J)}(π^J, M^i_J) = ∑_{t ∈ F} dim H^i(𝔤_ℂ, K_∞; P_t ⊗ ξ)`.
-/
theorem finrank_heckeHom_automorphicCohomology_eq_sum [Module.Finite K W]
    (hχ : HasCentralCharacter D.rationalInvolution (D.coefficientRepresentation ρ) χ)
    {T : Type*} [DecidableEq T] (P : T → RealRepresentation.{0,0,0,0} D C) {U : T → Type*}
    [∀ t, AddCommGroup (U t)] [∀ t, Module ℂ (U t)]
    (σU : ∀ t, Representation ℂ D.rationalInvolution.FiniteAdelicPoints (U t))
    (Ψ : ∀ t, (P t).finitePart.toSubmodule ⊗[ℂ] U t →ₗ[ℂ]
      D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) (scalarCharacter D χ)⁻¹)
    (hinj : ∀ t, Function.Injective (Ψ t))
    (hint : DirectSum.IsInternal fun t => LinearMap.range (Ψ t))
    (hK : ∀ t k, Ψ t ∘ₗ ((P t).compactAction k).rTensor (U t) =
      D.automorphicCharacterKAction C (D.positiveRealScalarStabilizer C) (scalarCharacter D χ)⁻¹
        (D.positiveRealScalarStabilizer_commute C) k ∘ₗ Ψ t)
    (hL : ∀ t X, Ψ t ∘ₗ ((P t).lie X).rTensor (U t) =
      D.automorphicCharacterLieAction C (D.positiveRealScalarStabilizer C) (scalarCharacter D χ)⁻¹
        (D.positiveRealScalarStabilizer_ad C) X ∘ₗ Ψ t)
    (hG : ∀ t g, Ψ t ∘ₗ (σU t g).lTensor (P t).finitePart.toSubmodule =
      D.automorphicCharacterFiniteAction C (D.positiveRealScalarStabilizer C)
        (scalarCharacter D χ)⁻¹ g ∘ₗ Ψ t)
    (hσa : ∀ t, IsAdmissible (σU t)) (hσi : ∀ t, (σU t).IsIrreducible)
    {U' : Type*} [AddCommGroup U'] [Module ℂ U']
    (π : Representation ℂ D.rationalInvolution.FiniteAdelicPoints U') (hπa : IsAdmissible π)
    (hπi : π.IsIrreducible) (J : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints)
    (hJ : fixedVectors π J.subgroup ≠ ⊥) (i : ℕ) (F : Finset T)
    (hF : ∀ t ∈ F, Nonempty (π.Equiv (σU t)))
    (hF' : ∀ t, Nonempty (π.Equiv (σU t)) →
      Module.finrank ℂ (relativeCohomology D C ρ (P t) i) ≠ 0 → t ∈ F) :
    Module.finrank ℂ (fixedVectors π J.subgroup →ₗ[LevelHeckeAlgebra ℂ J.subgroup]
        quotientDirectSumFixedVectors (fun χ' : positiveRealScalars →* ℂˣ =>
          D.automorphicCharacterCohomologyAction C (D.positiveRealScalarStabilizer C) χ'
            (D.positiveRealScalarStabilizer_commute C) (D.positiveRealScalarStabilizer_ad C) ρ
            i) J.subgroup) =
      ∑ t ∈ F, Module.finrank ℂ (relativeCohomology D C ρ (P t) i) := by
  classical
  have := D.finite_complexLieAlgebra
  have : Module.Finite ℚ A := D.finite_rat
  have hχ₀ : ((scalarCharacter D χ)⁻¹)⁻¹ = scalarCharacter D χ :=
    MonoidHom.ext fun a => inv_inv _
  have hfinX := fun t => finiteDimensional_coefficientCharacterCohomology D C ρ hχ _ hχ₀ (P t) i
  -- the decomposition of the summand `χ₀`
  let d0 := HarishChandraPair.tensorCohomologyHeckeDecomposition (D.archimedeanPair C)
    (K := ↥(D.archimedeanCentralizer C)) (L := D.complexLieAlgebra) (T := T)
    (E := ↥(D.coefficientCharacterVectors C (D.positiveRealScalarStabilizer C)
      ((scalarCharacter D χ)⁻¹)⁻¹ ρ))
    (V := ↥(D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C)
      (scalarCharacter D χ)⁻¹))
    (ρ := D.automorphicCharacterKAction C (D.positiveRealScalarStabilizer C)
      (scalarCharacter D χ)⁻¹ (D.positiveRealScalarStabilizer_commute C))
    (π := D.automorphicCharacterLieAction C (D.positiveRealScalarStabilizer C)
      (scalarCharacter D χ)⁻¹ (D.positiveRealScalarStabilizer_ad C))
    (N := fun t => ↥(P t).finitePart.toSubmodule) (ρN := fun t => (P t).compactAction)
    (πN := fun t => (P t).lie) (U := U) (Ψ := Ψ) (by exact hinj) (by exact hint) (by exact hK)
    (by exact hL)
    (D.coefficientCharacterKAction C (D.positiveRealScalarStabilizer C)
      ((scalarCharacter D χ)⁻¹)⁻¹ (D.positiveRealScalarStabilizer_commute C) ρ)
    (D.coefficientCharacterLieAction C (D.positiveRealScalarStabilizer C)
      ((scalarCharacter D χ)⁻¹)⁻¹ (D.positiveRealScalarStabilizer_ad C) ρ) i
  -- the decomposition intertwines the actions of `GG(𝔸_f)`
  have h0 := fun s g => HarishChandraPair.tensorCohomologyHeckeDecomposition_intertwining
    (D.archimedeanPair C)
    (K := ↥(D.archimedeanCentralizer C)) (L := D.complexLieAlgebra) (T := T)
    (E := ↥(D.coefficientCharacterVectors C (D.positiveRealScalarStabilizer C)
      ((scalarCharacter D χ)⁻¹)⁻¹ ρ))
    (V := ↥(D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C)
      (scalarCharacter D χ)⁻¹))
    (ρ := D.automorphicCharacterKAction C (D.positiveRealScalarStabilizer C)
      (scalarCharacter D χ)⁻¹ (D.positiveRealScalarStabilizer_commute C))
    (π := D.automorphicCharacterLieAction C (D.positiveRealScalarStabilizer C)
      (scalarCharacter D χ)⁻¹ (D.positiveRealScalarStabilizer_ad C))
    (N := fun t => ↥(P t).finitePart.toSubmodule) (ρN := fun t => (P t).compactAction)
    (πN := fun t => (P t).lie) (U := U) (Ψ := Ψ) (by exact hinj) (by exact hint) (by exact hK)
    (by exact hL)
    (D.coefficientCharacterKAction C (D.positiveRealScalarStabilizer C)
      ((scalarCharacter D χ)⁻¹)⁻¹ (D.positiveRealScalarStabilizer_commute C) ρ)
    (D.coefficientCharacterLieAction C (D.positiveRealScalarStabilizer C)
      ((scalarCharacter D χ)⁻¹)⁻¹ (D.positiveRealScalarStabilizer_ad C) ρ) i
    (D.automorphicCharacterFiniteAction C (D.positiveRealScalarStabilizer C)
      (scalarCharacter D χ)⁻¹)
    (D.automorphicCharacterFiniteAction_commute_k C (D.positiveRealScalarStabilizer C)
      (scalarCharacter D χ)⁻¹ (D.positiveRealScalarStabilizer_commute C))
    (D.automorphicCharacterFiniteAction_commute_lie C (D.positiveRealScalarStabilizer C)
      (scalarCharacter D χ)⁻¹ (D.positiveRealScalarStabilizer_ad C))
    σU (by exact hG) s g
  have eXF := fun t => finrank_coefficientCharacterCohomology D C ρ hχ _ hχ₀ (P t) i
  -- every summand other than `χ₀` vanishes, and the decomposition of the `χ₀` summand is counted
  have key := finrank_heckeHom_quotientDirectSumFixedVectors_eq_sum J π
    (fun χ' : positiveRealScalars →* ℂˣ =>
      D.automorphicCharacterCohomologyAction C (D.positiveRealScalarStabilizer C) χ'
        (D.positiveRealScalarStabilizer_commute C) (D.positiveRealScalarStabilizer_ad C) ρ i)
    (scalarCharacter D χ)⁻¹ (automorphicCharacterCohomology_subsingleton D C ρ hχ i) d0 h0
    hπa hπi hJ hσa hσi F hF (by exact fun t h hn => hF' t h fun h0 => hn ((eXF t).trans h0))
  exact key.trans (Finset.sum_congr rfl fun t _ => eXF t)

end Coefficients

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
