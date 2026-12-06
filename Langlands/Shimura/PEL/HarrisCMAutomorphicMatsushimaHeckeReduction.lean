import Langlands.Shimura.PEL.HarrisAutomorphicHeckeCohomologyCount
import Langlands.Shimura.PEL.HarrisAutomorphicMultiplicityCount
import Langlands.Shimura.PEL.HarrisCMAutomorphicMatsushimaHeckeInputs
import Langlands.Shimura.PEL.HarrisCohomologyInfinitesimalCharacterProof
import Langlands.Shimura.PEL.HarrisFinitePartInfinitesimalCharacterProof
import Langlands.Shimura.PEL.HarrisFiniteVectorsNontrivial
import Langlands.Shimura.PEL.HarrisDiscreteSeriesFinitenessReduction
import Langlands.Representation.Category.ClassInvariants

/-! # Matsushima's formula for Harris Hecke multiplicities from its analytic inputs

`CMHarrisAutomorphicMatsushimaHeckeStatement` follows from the discrete decomposition of the
automorphic forms of a positive real central character
(`HarrisAutomorphicCharacterSpectralDecompositionStatement`), Harish-Chandra's finiteness theorem
(`HarrisAutomorphicCharacterFiniteLengthStatement`) and the irreducibility of the
`K_∞`-finite vectors (`HarrisRealFinitePartIrreducibilityStatement`):

* `exists_dualInfinitesimalScalar`: the scalars by which the centre of `U(𝔤_ℂ)` acts on a
  representation with the infinitesimal character of the contragredient of `ξ` depend only
  on `ξ`;
* `finite_of_infinitesimalScalar`: only finitely many summands of the decomposition have a
  `J`-fixed finite part and a fixed infinitesimal character;
* `cmHarrisAutomorphicMatsushimaHecke_of_inputs`: the formula.

See `HarrisCMAutomorphicMatsushimaHeckeReduction.md`.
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

/-- **Finitely many summands at a fixed level and infinitesimal character.** Assume the
fixed-level finiteness statement `h2`, that `A` is a division algebra, and let `J` be a compact
open subgroup of `GG(𝔸_f)`. Let `Ψ_t : (P_t)_K ⊗ U_t → 𝒜_χ₀` be injective maps with independent
ranges, intertwining the actions of `K_∞`, `𝔤_ℂ` and `GG(𝔸_f)`. Then a set of indices `t` with
`(P_t)_K ≠ 0`, `U_t^J ≠ 0`, and on whose `(P_t)_K` the centre of `U(𝔤_ℂ)` acts by the same
scalars `c` is finite. -/
theorem finite_of_infinitesimalScalar
    (h2 : HarrisAutomorphicCharacterFiniteLengthStatement D C) (hdiv : D.IsDivision)
    (χ₀ : positiveRealScalars →* ℂˣ) (J : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints)
    {T : Type} (P : T → RealRepresentation.{0,0,0,0} D C) {U : T → Type}
    [∀ t, AddCommGroup (U t)] [∀ t, Module ℂ (U t)]
    (σU : ∀ t, Representation ℂ D.rationalInvolution.FiniteAdelicPoints (U t))
    (Ψ : ∀ t, (P t).finitePart.toSubmodule ⊗[ℂ] U t →ₗ[ℂ]
      D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ₀)
    (hinj : ∀ t, Function.Injective (Ψ t))
    (hind : iSupIndep fun t => LinearMap.range (Ψ t))
    (hK : ∀ t k, Ψ t ∘ₗ ((P t).compactAction k).rTensor (U t) =
      D.automorphicCharacterKAction C (D.positiveRealScalarStabilizer C) χ₀
        (D.positiveRealScalarStabilizer_commute C) k ∘ₗ Ψ t)
    (hL : ∀ t X, Ψ t ∘ₗ ((P t).lie X).rTensor (U t) =
      D.automorphicCharacterLieAction C (D.positiveRealScalarStabilizer C) χ₀
        (D.positiveRealScalarStabilizer_ad C) X ∘ₗ Ψ t)
    (hG : ∀ t g, Ψ t ∘ₗ (σU t g).lTensor (P t).finitePart.toSubmodule =
      D.automorphicCharacterFiniteAction C (D.positiveRealScalarStabilizer C) χ₀ g ∘ₗ Ψ t)
    (c : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra) → ℂ)
    (Fs : Set T) (hP : ∀ t ∈ Fs, Nontrivial (P t).finitePart.toSubmodule)
    (hJ : ∀ t ∈ Fs, fixedVectors (σU t) J.subgroup ≠ ⊥)
    (hc : ∀ t ∈ Fs, ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra),
      UniversalEnvelopingAlgebra.lift ℂ (P t).lie z = c z • 1) :
    Fs.Finite := by
  let A₀ := D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ₀
  let R : ∀ t, Submodule ℂ ((P t).finitePart.toSubmodule ⊗[ℂ] U t) := fun t =>
    LinearMap.range ((fixedVectors (σU t) J.subgroup).subtype.lTensor
      (P t).finitePart.toSubmodule)
  have hR : ∀ t (f : Module.End ℂ (P t).finitePart.toSubmodule), ∀ w ∈ R t,
      f.rTensor (U t) w ∈ R t := by
    rintro t f _ ⟨w', rfl⟩
    exact ⟨f.rTensor _ w', (LinearMap.congr_fun (LinearMap.lTensor_comp_rTensor _ _ _) w').trans
      (LinearMap.congr_fun (LinearMap.rTensor_comp_lTensor _ _ _) w').symm⟩
  refine Set.finite_coe_iff.mp (h2 hdiv χ₀ J c
    (fun x : Fs => (R x).map (A₀.subtype ∘ₗ Ψ x)) ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · -- independence
    refine (LinearMap.iSupIndep_map A₀.subtype A₀.injective_subtype
      (hind.comp Subtype.val_injective)).mono fun x => ?_
    show (R x).map (A₀.subtype ∘ₗ Ψ x) ≤ (LinearMap.range (Ψ x)).map A₀.subtype
    rw [Submodule.map_comp]
    exact Submodule.map_mono LinearMap.map_le_range
  · -- the summands are nonzero
    intro x
    have := hP x x.2
    obtain ⟨v, hv⟩ := exists_ne (0 : (P x).finitePart.toSubmodule)
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hJ x x.2)
    refine (Submodule.ne_bot_iff _).mpr ⟨_, Submodule.mem_map_of_mem
      (LinearMap.mem_range_self _ (v ⊗ₜ ⟨u, hu⟩)), fun h0 => ?_⟩
    change A₀.subtype (Ψ x (v ⊗ₜ u)) = 0 at h0
    have h1 : Ψ x (v ⊗ₜ u) = 0 := A₀.injective_subtype (h0.trans (map_zero _).symm)
    exact TensorMultiplicity.tmul_ne_zero hv hu0 (hinj x (h1.trans (map_zero _).symm))
  · -- contained in `𝒜_χ₀`
    rintro x _ ⟨w, -, rfl⟩
    exact (Ψ x w).2
  · -- stable under `K_∞`
    rintro x k _ ⟨w, hw, rfl⟩
    exact ⟨_, hR x _ w hw, congrArg Subtype.val (LinearMap.congr_fun (hK x k) w)⟩
  · -- stable under `𝔤_ℂ`
    rintro x X _ ⟨w, hw, rfl⟩
    exact ⟨_, hR x _ w hw, congrArg Subtype.val (LinearMap.congr_fun (hL x X) w)⟩
  · -- fixed by `J`
    rintro x _ ⟨_, ⟨w', rfl⟩, rfl⟩ g hg
    have h1 := LinearMap.congr_fun (hG x g)
      ((fixedVectors (σU x) J.subgroup).subtype.lTensor _ w')
    have h2 : (σU x g).lTensor (P x).finitePart.toSubmodule
        ((fixedVectors (σU x) J.subgroup).subtype.lTensor _ w') =
        (fixedVectors (σU x) J.subgroup).subtype.lTensor _ w' := by
      have h3 : σU x g ∘ₗ (fixedVectors (σU x) J.subgroup).subtype =
          (fixedVectors (σU x) J.subgroup).subtype :=
        LinearMap.ext fun u => u.2 ⟨g, hg⟩
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h3]
    exact (congrArg Subtype.val h1).symm.trans
      (congrArg (fun w => ((Ψ x w : A₀) : D.automorphicForms C)) h2)
  · -- the centre of `U(𝔤_ℂ)` acts by `c`
    rintro x _ ⟨w, -, rfl⟩ z
    induction w using TensorProduct.inductionOn with
    | tmul v u =>
      let f : (P x).finitePart.toSubmodule →ₗ[ℂ] D.automorphicForms C :=
        A₀.subtype ∘ₗ Ψ x ∘ₗ (TensorProduct.mk ℂ _ (U x)).flip u
      have hf : ∀ X v, f ((P x).lie X v) = D.automorphicLie C X (f v) := fun X v =>
        congrArg Subtype.val (LinearMap.congr_fun (hL x X) (v ⊗ₜ u))
      have h1 := lift_apply_of_intertwines (P x).lie (D.automorphicLie C) f hf z v
      rw [hc x x.2 z, LinearMap.smul_apply, Module.End.one_apply, map_smul] at h1
      exact h1.symm
    | add a b ha hb => rw [map_add, map_add, ha, hb, smul_add]

/-- Representatives of the classes of an equivalence relation on a finite set: finitely many
elements of the set, pairwise inequivalent, to one of which every element is equivalent. -/
theorem exists_classRepresentatives {T : Type*} (F : Finset T) (R : T → T → Prop)
    (hR : Equivalence R) :
    ∃ (r : ℕ) (x : Fin r → T), (∀ j, x j ∈ F) ∧ (∀ j k, R (x j) (x k) → j = k) ∧
      ∀ t ∈ F, ∃ j, R (x j) t := by
  classical
  let s : Setoid F := ⟨fun a b => R a b, ⟨fun a => hR.refl _, hR.symm, hR.trans⟩⟩
  let e : Fin (Fintype.card (Quotient s)) ≃ Quotient s := (Fintype.equivFin _).symm
  refine ⟨_, fun j => (e j).out.1, fun j => (e j).out.2, fun j k h => e.injective ?_,
    fun t ht => ⟨e.symm (Quotient.mk s ⟨t, ht⟩), ?_⟩⟩
  · rw [← Quotient.out_eq (e j), ← Quotient.out_eq (e k)]
    exact Quotient.sound h
  · show R (e (e.symm (Quotient.mk s ⟨t, ht⟩))).out.1 t
    rw [e.apply_symm_apply]
    exact Quotient.mk_out (s := s) (⟨t, ht⟩ : F)

/-- A sum over a finite set split along a partition into the classes `p j`, on each of which the
summand is the constant `g j`. -/
theorem sum_eq_sum_card_filter_mul {T ι : Type*} [Fintype ι] (F : Finset T)
    (p : ι → T → Prop) [∀ j, DecidablePred (p j)]
    (hdisj : ∀ t ∈ F, ∀ j k, p j t → p k t → j = k) (hcover : ∀ t ∈ F, ∃ j, p j t)
    (f : T → ℕ) (g : ι → ℕ) (hfg : ∀ j, ∀ t ∈ F, p j t → f t = g j) :
    ∑ t ∈ F, f t = ∑ j, (F.filter (p j)).card * g j := by
  classical
  have hcov : F = Finset.univ.biUnion fun j => F.filter (p j) := by
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨fun ht => (hcover t ht).imp fun j hj => ⟨ht, hj⟩, fun ⟨_, ht, _⟩ => ht⟩
  have hd : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint fun j => F.filter (p j) := by
    intro j _ k _ hjk
    exact Finset.disjoint_left.mpr fun t htj htk => hjk (hdisj t (Finset.mem_filter.mp htj).1 j k
      (Finset.mem_filter.mp htj).2 (Finset.mem_filter.mp htk).2)
  refine (congrArg (fun s => ∑ t ∈ s, f t) hcov).trans ?_
  rw [Finset.sum_biUnion hd]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_const_nat fun t ht =>
    hfg j t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2

section Coefficients

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

/-- **The dual infinitesimal character is a fixed character.** For irreducible coefficients `ξ`
there are scalars `c z`, for `z` in the centre of `U(𝔤_ℂ)`, such that `z` acts by `c z` on every
real representation with the infinitesimal character of the contragredient of `ξ`. -/
theorem exists_dualInfinitesimalScalar (hρ : IsIrreducibleCoefficient D ρ) :
    ∃ c : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra) → ℂ,
      ∀ P : RealRepresentation.{0,0,0,0} D C, HasDualInfinitesimalCharacter D C ρ P →
        ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra),
          UniversalEnvelopingAlgebra.lift ℂ P.lie z = c z • 1 := by
  have := nontrivial_of_isIrreducibleCoefficient D ρ hρ
  refine ⟨fun z => Classical.epsilon fun c : ℂ => UniversalEnvelopingAlgebra.lift ℂ
      (contragredientLie (D.coefficientLie ρ)) z = c • 1, fun P hP z => ?_⟩
  obtain ⟨c, h1, h2⟩ := hP z
  have h3 := Classical.epsilon_spec (⟨c, h1⟩ : ∃ c' : ℂ, UniversalEnvelopingAlgebra.lift ℂ
      (contragredientLie (D.coefficientLie ρ)) z = c' • 1)
  have h4 : c = Classical.epsilon fun c' : ℂ => UniversalEnvelopingAlgebra.lift ℂ
      (contragredientLie (D.coefficientLie ρ)) z = c' • 1 := by
    have h5 := h1.symm.trans h3
    exact smul_left_injective ℂ (M := type_of% (UniversalEnvelopingAlgebra.lift ℂ
      (contragredientLie (D.coefficientLie ρ)) z)) one_ne_zero h5
  exact h2.trans (congrArg (· • (1 : Module.End ℂ P.finitePart.toSubmodule)) h4)

/-- A real representation with a central character and nonzero cohomology with coefficients in
`ξ` has central character `χ⁻¹` and the infinitesimal character of the contragredient of `ξ`. -/
theorem relevant_of_finrank_ne_zero [Module.Finite K W] (hρ : IsIrreducibleCoefficient D ρ)
    {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
    (hχ : HasCentralCharacter D.rationalInvolution (D.coefficientRepresentation ρ) χ)
    (Q : RealRepresentation.{0,0,0,0} D C)
    {ω : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
    (hω : HasCentralCharacter D.rationalInvolution Q.linearAction ω) (i : ℕ)
    (hne : Module.finrank ℂ (relativeCohomology D C ρ Q i) ≠ 0) :
    HasCentralCharacter D.rationalInvolution Q.linearAction χ⁻¹ ∧
      HasDualInfinitesimalCharacter D C ρ Q := by
  have hcc : ω = χ⁻¹ := by
    by_contra hne'
    have := relativeCohomology_subsingleton_of_centralCharacter_ne D C ρ χ ω hχ Q hω hne' i
    exact hne Module.finrank_zero_of_subsingleton
  subst hcc
  exact ⟨hω, harrisCohomologyInfinitesimalCharacter D C ρ hρ χ hχ Q hω
    (harrisFinitePartInfinitesimalCharacter D C χ⁻¹ Q hω) i
    (Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hne))⟩

/-- A real representation unitary on the norm-one slice with a central character, infinitesimally
equivalent to one with central character `χ⁻¹` and the infinitesimal character of the
contragredient of `ξ`, has the same central and infinitesimal characters. -/
theorem relevant_of_infinitesimallyEquivalent
    {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
    (Q P' : RealRepresentation.{0,0,0,0} D C)
    (hQω : HasCentralCharacter D.rationalInvolution Q.linearAction χ⁻¹)
    (hQd : HasDualInfinitesimalCharacter D C ρ Q) (hunit : P'.IsUnitaryOnNormOne)
    {ω : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
    (hω : HasCentralCharacter D.rationalInvolution P'.linearAction ω)
    (h : Q.IsInfinitesimallyEquivalent P') :
    HasCentralCharacter D.rationalInvolution P'.linearAction χ⁻¹ ∧
      HasDualInfinitesimalCharacter D C ρ P' := by
  have := RealRepresentation.nontrivial_finitePart D C P' hunit ω hω
  have hcc : ω = χ⁻¹ := h.symm.centralCharacter_eq hω hQω
  subst hcc
  exact ⟨hω, h.symm.hasDualInfinitesimalCharacter ρ hQd⟩

omit [Algebra K ℂ] in
/-- The automorphic multiplicity of a representation `Q` with central character `χ⁻¹` and the
infinitesimal character of the contragredient of `ξ` is the number of the relevant summands
`P_t ⊗ U_t` of the decomposition of `𝒜_χ₀` with `P_t` infinitesimally equivalent to `Q`. -/
theorem automorphicMultiplicity_eq_card_of_relevant [Algebra K ℂ]
    (h4 : HarrisRealFinitePartIrreducibilityStatement.{0,0,0,0} D C)
    (hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
    {T : Type} [DecidableEq T] (P : T → RealRepresentation.{0,0,0,0} D C) {U : T → Type}
    [∀ t, AddCommGroup (U t)] [∀ t, Module ℂ (U t)]
    (σU : ∀ t, Representation ℂ D.rationalInvolution.FiniteAdelicPoints (U t))
    (Ψ : ∀ t, (P t).finitePart.toSubmodule ⊗[ℂ] U t →ₗ[ℂ]
      D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) (scalarCharacter D χ)⁻¹)
    (hunit : ∀ t, (P t).IsUnitaryOnNormOne)
    (ω : T → Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)
    (hω : ∀ t, HasCentralCharacter D.rationalInvolution (P t).linearAction (ω t))
    (hσi : ∀ t, (σU t).IsIrreducible)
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
    {U' : Type} [AddCommGroup U'] [Module ℂ U']
    (π : Representation ℂ D.rationalInvolution.FiniteAdelicPoints U') (hπa : IsAdmissible π)
    (hπi : π.IsIrreducible) (F : Finset T)
    (hF : ∀ t, t ∈ F ↔ Nonempty (π.Equiv (σU t)) ∧
      HasCentralCharacter D.rationalInvolution (P t).linearAction χ⁻¹ ∧
      HasDualInfinitesimalCharacter D C ρ (P t))
    (Q : RealRepresentation.{0,0,0,0} D C)
    (hQω : HasCentralCharacter D.rationalInvolution Q.linearAction χ⁻¹)
    (hQd : HasDualInfinitesimalCharacter D C ρ Q) (S : Finset T)
    (hS : ∀ t, t ∈ S ↔ t ∈ F ∧ Q.IsInfinitesimallyEquivalent (P t)) :
    automorphicMultiplicity D C Q π = S.card := by
  classical
  refine automorphicMultiplicity_eq_card (scalarCharacter D χ)⁻¹ P σU Ψ hinj hint
    (fun t => realTensorOperators_intertwining _ (P t) (σU t) (Ψ t) (hK t) (hL t) (hG t))
    (fun t => h4 hn (ω t) (P t) (hω t)) hσi Q (h4 hn χ⁻¹ Q hQω) hQω (fun _ => rfl) π hπa hπi S
    fun t => ?_
  rw [hS, hF]
  exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, relevant_of_infinitesimallyEquivalent D C ρ Q (P t)
    hQω hQd (hunit t) (hω t) h.1⟩, h.1⟩⟩

omit [Algebra K ℂ] in
/-- **Matsushima's formula from a discrete decomposition.** Let `𝒜_χ₀`, for
`χ₀ = (χ ∘ scalarCentral)⁻¹`, be the internal direct sum of the images of injective maps
`Ψ_t : (P_t)_K ⊗ U_t → 𝒜_χ₀` intertwining the actions of `K_∞`, `𝔤_ℂ` and `GG(𝔸_f)`, with `P_t`
unitary on the norm-one slice with a central character and `U_t` irreducible admissible. Assume
in addition the hypotheses of the target statement, the fixed-level finiteness `h2`, the
finite-part irreducibility `h4`, and a common scalar `c` by which the centre of `U(𝔤_ℂ)` acts on
every `P` with the dual infinitesimal character (`hc`). Then the conclusion of
`CMHarrisAutomorphicMatsushimaHeckeStatement` holds for `π` and `J`: the representatives `P_j` are
unitary on the norm-one slice with central character `χ⁻¹` and the dual infinitesimal
character, and every `Q` with these two characters and `m(Q, π) ≠ 0` is infinitesimally
equivalent to one of them. -/
theorem matsushimaHecke_of_decomposition [Module.Finite K W] [Algebra K ℂ]
    (h2 : HarrisAutomorphicCharacterFiniteLengthStatement D C)
    (h4 : HarrisRealFinitePartIrreducibilityStatement.{0,0,0,0} D C) (hdiv : D.IsDivision)
    (hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) (hρ : IsIrreducibleCoefficient D ρ)
    {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
    (hχ : HasCentralCharacter D.rationalInvolution (D.coefficientRepresentation ρ) χ)
    (c : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra) → ℂ)
    (hc : ∀ P : RealRepresentation.{0,0,0,0} D C, HasDualInfinitesimalCharacter D C ρ P →
      ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra),
        UniversalEnvelopingAlgebra.lift ℂ P.lie z = c z • 1)
    {T : Type} [DecidableEq T] (P : T → RealRepresentation.{0,0,0,0} D C) {U : T → Type}
    [∀ t, AddCommGroup (U t)] [∀ t, Module ℂ (U t)]
    (σU : ∀ t, Representation ℂ D.rationalInvolution.FiniteAdelicPoints (U t))
    (Ψ : ∀ t, (P t).finitePart.toSubmodule ⊗[ℂ] U t →ₗ[ℂ]
      D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) (scalarCharacter D χ)⁻¹)
    (hunit : ∀ t, (P t).IsUnitaryOnNormOne)
    (ω : T → Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)
    (hω : ∀ t, HasCentralCharacter D.rationalInvolution (P t).linearAction (ω t))
    (hσa : ∀ t, IsAdmissible (σU t)) (hσi : ∀ t, (σU t).IsIrreducible)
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
    {U' : Type} [AddCommGroup U'] [Module ℂ U']
    (π : Representation ℂ D.rationalInvolution.FiniteAdelicPoints U') (hπa : IsAdmissible π)
    (hπi : π.IsIrreducible) (J : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints)
    (hJ : fixedVectors π J.subgroup ≠ ⊥) :
    ∃ (r : ℕ) (Pj : Fin r → RealRepresentation.{0,0,0,0} D C),
      (Pairwise fun j k => ¬ (Pj j).IsInfinitesimallyEquivalent (Pj k)) ∧
      (∀ j, (Pj j).IsUnitaryOnNormOne ∧
        HasCentralCharacter D.rationalInvolution (Pj j).linearAction χ⁻¹ ∧
        HasDualInfinitesimalCharacter D C ρ (Pj j)) ∧
      (∀ Q : RealRepresentation.{0,0,0,0} D C,
        HasCentralCharacter D.rationalInvolution Q.linearAction χ⁻¹ →
        HasDualInfinitesimalCharacter D C ρ Q → automorphicMultiplicity D C Q π ≠ 0 →
        ∃ j, Q.IsInfinitesimallyEquivalent (Pj j)) ∧
      ∀ i : ℕ,
        Module.finrank ℂ (fixedVectors π J.subgroup →ₗ[LevelHeckeAlgebra ℂ J.subgroup]
          quotientDirectSumFixedVectors (fun χ' : positiveRealScalars →* ℂˣ =>
            D.automorphicCharacterCohomologyAction C (D.positiveRealScalarStabilizer C) χ'
              (D.positiveRealScalarStabilizer_commute C) (D.positiveRealScalarStabilizer_ad C) ρ
              i) J.subgroup) =
          ∑ j, automorphicMultiplicity D C (Pj j) π *
            Module.finrank ℂ (relativeCohomology D C ρ (Pj j) i) := by
  classical
  have : Module.Finite ℚ A := D.finite_rat
  -- the relevant summands form a finite set
  have hfin : {t | Nonempty (π.Equiv (σU t)) ∧
      HasCentralCharacter D.rationalInvolution (P t).linearAction χ⁻¹ ∧
      HasDualInfinitesimalCharacter D C ρ (P t)}.Finite :=
    finite_of_infinitesimalScalar D C h2 hdiv _ J P σU Ψ hinj hint.submodule_iSupIndep hK hL hG c
      _ (fun t _ => RealRepresentation.nontrivial_finitePart D C (P t) (hunit t) (ω t) (hω t))
      (fun t ht => (fixedVectors_ne_bot_iff_of_equiv ht.1.some J.subgroup).mp hJ)
      (fun t ht => hc (P t) ht.2.2)
  have hF : ∀ t, t ∈ hfin.toFinset ↔ Nonempty (π.Equiv (σU t)) ∧
      HasCentralCharacter D.rationalInvolution (P t).linearAction χ⁻¹ ∧
      HasDualInfinitesimalCharacter D C ρ (P t) := fun t => hfin.mem_toFinset
  -- representatives of the classes of infinitesimal equivalence
  -- (`Exists.elim` rather than `obtain`: case analysis with this goal is very slow)
  refine (exists_classRepresentatives hfin.toFinset
    (fun t t' => (P t).IsInfinitesimallyEquivalent (P t'))
    ⟨fun t => RealRepresentation.IsInfinitesimallyEquivalent.refl _, fun h => h.symm,
      fun h h' => h.trans h'⟩).elim fun r hr => hr.elim fun x hx => ?_
  have hxF := hx.1
  have hxinj := hx.2.1
  have hxcov := hx.2.2
  have hmult := automorphicMultiplicity_eq_card_of_relevant D C ρ h4 hn P σU Ψ hunit ω hω hσi
    hinj hint hK hL hG π hπa hπi hfin.toFinset hF
  refine ⟨r, fun j => P (x j), fun j k hjk h => hjk (hxinj j k h),
    fun j => ⟨hunit _, ((hF (x j)).mp (hxF j)).2⟩, ?_, ?_⟩
  · -- every relevant representation of nonzero multiplicity is some `P j`
    intro Q hQω hQd hm
    rw [hmult Q hQω hQd _ fun t => Finset.mem_filter] at hm
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hm)
    rw [Finset.mem_filter] at ht
    obtain ⟨j, hj⟩ := hxcov t ht.1
    exact ⟨j, ht.2.trans hj.symm⟩
  · -- the formula
    intro i
    refine (finrank_heckeHom_automorphicCohomology_eq_sum D C ρ hχ P σU Ψ hinj hint hK hL hG
      hσa hσi π hπa hπi J hJ i hfin.toFinset (fun t ht => ((hF t).mp ht).1)
      fun t hπt hne => (hF t).mpr ⟨hπt, relevant_of_finrank_ne_zero D C ρ hρ hχ (P t) (hω t) i
        hne⟩).trans ?_
    have hcard : ∀ j, automorphicMultiplicity D C (P (x j)) π =
        (hfin.toFinset.filter fun t => (P (x j)).IsInfinitesimallyEquivalent (P t)).card :=
      fun j => hmult (P (x j)) ((hF (x j)).mp (hxF j)).2.1 ((hF (x j)).mp (hxF j)).2.2 _
        fun t => Finset.mem_filter
    refine Eq.trans ?_ (Finset.sum_congr rfl fun j _ => congrArg (· * _) (hcard j).symm)
    exact sum_eq_sum_card_filter_mul hfin.toFinset
      (fun j t => (P (x j)).IsInfinitesimallyEquivalent (P t))
      (fun t _ j k hj hk => hxinj j k (hj.trans hk.symm)) hxcov _ _
      fun j t _ h => h.symm.finrank_relativeCohomology_eq ρ i

set_option maxHeartbeats 1000000 in
omit [Algebra K ℂ] in
/-- **Matsushima's formula for the Hecke multiplicities of Harris automorphic forms**, from the
discrete decomposition of the automorphic forms of a positive real central character,
Harish-Chandra's finiteness theorem and the irreducibility of the `K_∞`-finite vectors. -/
theorem cmHarrisAutomorphicMatsushimaHecke_of_inputs [Module.Finite K W]
    (h13 : HarrisAutomorphicCharacterSpectralDecompositionStatement D C)
    (h2 : HarrisAutomorphicCharacterFiniteLengthStatement D C)
    (h4 : HarrisRealFinitePartIrreducibilityStatement.{0,0,0,0} D C) :
    CMHarrisAutomorphicMatsushimaHeckeStatement D C ρ := by
  intro hdiv hn _ hρ χ hχ U' _ _ π hπa hπi J hJ
  classical
  -- (`Exists.elim` rather than `obtain`: case analysis with this goal is very slow)
  refine (exists_dualInfinitesimalScalar D C ρ hρ).elim fun c hc => ?_
  refine (h13 hdiv (scalarCharacter D χ)⁻¹).elim fun T hT => ?_
  refine hT.elim fun P hP => ?_
  refine hP.elim fun U hU => ?_
  refine hU.elim fun _ hU => ?_
  refine hU.elim fun _ hU => ?_
  refine hU.elim fun σU hU => ?_
  refine hU.elim fun Ψ hU => ?_
  have hprop := hU.1
  have hint := hU.2
  choose ω hω using fun t => (hprop t).2.1
  exact matsushimaHecke_of_decomposition D C ρ h2 h4 hdiv hn hρ hχ c hc P σU Ψ (fun t => (hprop t).1)
    ω hω (fun t => (hprop t).2.2.1) (fun t => (hprop t).2.2.2.1) (fun t => (hprop t).2.2.2.2.1)
    hint (fun t => (hprop t).2.2.2.2.2.1) (fun t => (hprop t).2.2.2.2.2.2.1)
    (fun t => (hprop t).2.2.2.2.2.2.2) π hπa hπi J hJ

end Coefficients

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
