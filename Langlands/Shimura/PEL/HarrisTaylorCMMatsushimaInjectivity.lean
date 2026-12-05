import Langlands.Representation.Archimedean.RelativeCohomologyCasimirRetraction
import Langlands.Shimura.Unitary.HarrisUnitaryFiniteSmoothFamily
import Langlands.Shimura.Unitary.SimilitudeNormOneRelativeCohomology
import Langlands.Shimura.PEL.HarrisTaylorCMAutomorphicInvariantComplements
import Langlands.Shimura.Unitary.SimilitudeAutomorphicGKModule

/-! # Injectivity of the restriction to compact components on relative cohomology

The generic theorem `cohomologyMap_injective_of_central_finiteKernels` uses finite polynomial
kernels to construct, for each finite-dimensional subspace of the source, a retraction fixing
that subspace, and deduces injectivity on relative cohomology. Its hypotheses, stated in full in
its docstring, include an injective factorization of the map through a module containing the
`K`-finite vectors of the target, and an operator on the source that is locally finite and has
finite-dimensional monic polynomial kernels. The Harris tower specialization
`cmHarrisComponentRestriction_cohomologyMap_injective` verifies these hypotheses for restriction
of fixed-level forms of a positive central character to the components of a compact atlas, for
the norm-one pair. -/

noncomputable section

open NumberField Algebra
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.Archimedean.HarishChandraPair

open Langlands.Archimedean.GKModuleOrthogonal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L A M M' W₁ W₂ : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
  [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
  (P : HarishChandraPair K L)
  {ρA : Representation ℂ K A} {πA : L →ₗ⁅ℂ⁆ Module.End ℂ A}
  {ρM : Representation ℂ K M} {πM : L →ₗ⁅ℂ⁆ Module.End ℂ M}
  {ρM' : Representation ℂ K M'} {πM' : L →ₗ⁅ℂ⁆ Module.End ℂ M'}
  {σ₁ : Representation ℂ K W₁} {τ₁ : L →ₗ⁅ℂ⁆ Module.End ℂ W₁}
  {σ₂ : Representation ℂ K W₂} {τ₂ : L →ₗ⁅ℂ⁆ Module.End ℂ W₂}

omit [Group K] in
/-- A linear map intertwining two operators intertwines every polynomial in them. -/
theorem intertwines_aeval_of_intertwines {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W) {S : Module.End ℂ V} {T : Module.End ℂ W}
    (h : ∀ v, f (S v) = T (f v)) (p : Polynomial ℂ) (v : V) :
    f (Polynomial.aeval S p v) = Polynomial.aeval T p (f v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial k c =>
    simp only [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
      map_smul]
    congr 1
    induction k generalizing v with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]

/-- **Injectivity from a central operator with finite polynomial kernels.** Let the Lie algebra `L`
be finite-dimensional and let `ι : A → M` be a map of `(𝔤, K)`-modules factoring as `j ∘ ι'` through
injective maps `ι' : A → M'` and `j : M' → M`, where the image of `j` contains every `K`-finite
vector of `M`, the action of `K` on `A` is covariant for `P.ad`, and every vector of `A` is
`K`-finite. Let `B` be a definite `K`-invariant form on `M'` for which every Lie operator has an
adjoint up to a scalar, and let `Z_j` be finitely many Lie elements such that
`H' = ∑_j π_{M'}(Z_j)²` is self-adjoint for `B` and locally finite. Let `T` be an operator on `A`,
every vector of which is killed by a monic polynomial in `T`, whose monic polynomial kernels are
finite-dimensional, and such that `T − c H` commutes with the Lie action, where `H = ∑_j π_A(Z_j)²`.
Then for every coefficient map `g : W₁ → W₂` of finite-dimensional modules with an intertwining left
inverse, `ι ⊗ g` induces injective maps on relative cohomology. -/
theorem cohomologyMap_injective_of_central_finiteKernels [Module.Finite ℂ L]
    [Module.Finite ℂ W₁] [Module.Finite ℂ W₂]
    (ι : coefficientIntertwiners ρA πA ρM πM) (ι' : coefficientIntertwiners ρA πA ρM' πM')
    (hι' : Function.Injective ι'.1)
    (j : coefficientIntertwiners ρM' πM' ρM πM) (hj : Function.Injective j.1)
    (hrange : ∀ v, FiniteVectors.IsFiniteVector ρM v → v ∈ LinearMap.range j.1)
    (hι : ∀ a, j.1 (ι'.1 a) = ι.1 a)
    (hAcov : ∀ k X a, ρA k (πA X a) = πA (P.ad k X) (ρA k a))
    (hAfin : ∀ a, FiniteVectors.IsFiniteVector ρA a)
    (B : M' →ₗ[ℂ] M' →ₗ⋆[ℂ] ℂ) (hB : ∀ v, B v v = 0 → v = 0)
    (hBK : ∀ k v w, B (ρM' k v) (ρM' k w) = B v w)
    (hBL : ∀ X : L, ∃ (Y : L) (c : ℂ), ∀ v w, B (πM' X v) w = B v (πM' Y w) + c * B v w)
    {J : Type*} [Fintype J] (Z : J → L)
    (hHM : ∀ x y, B ((∑ j, πM' (Z j) ^ 2) x) y = B x ((∑ j, πM' (Z j) ^ 2) y))
    (hHMfin : ∀ v, ∃ p : Polynomial ℂ, p.Monic ∧ Polynomial.aeval (∑ j, πM' (Z j) ^ 2) p v = 0)
    (T : Module.End ℂ A) (c : ℂ)
    (hΩ : ∀ X a, (T - c • ∑ j, πA (Z j) ^ 2) (πA X a) = πA X ((T - c • ∑ j, πA (Z j) ^ 2) a))
    (hTfin : ∀ p : Polynomial ℂ, p.Monic →
      FiniteDimensional ℂ (LinearMap.ker (Polynomial.aeval T p)))
    (hTann : ∀ a, ∃ p : Polynomial ℂ, p.Monic ∧ Polynomial.aeval T p a = 0)
    (g : coefficientIntertwiners σ₁ τ₁ σ₂ τ₂) (s : coefficientIntertwiners σ₂ τ₂ σ₁ τ₁)
    (hs : ∀ w, s.1 (g.1 w) = w) (q : ℕ) :
    Function.Injective (P.cohomologyMap (tensorMapCoefficientIntertwiners ι g) q) := by
  set HA : Module.End ℂ A := ∑ j, πA (Z j) ^ 2 with hHA
  set HM : Module.End ℂ M' := ∑ j, πM' (Z j) ^ 2 with hHMdef
  set Ω : Module.End ℂ A := T - c • HA with hΩdef
  have hι'L := (mem_coefficientIntertwiners.mp ι'.2).2
  have hιH (a : A) : ι'.1 (HA a) = HM (ι'.1 a) := by
    simp only [hHA, hHMdef, LinearMap.sum_apply, map_sum, pow_two, Module.End.mul_apply, hι'L]
  have hHApres (U : Submodule ℂ A) (hU : ∀ X, ∀ a ∈ U, πA X a ∈ U) : ∀ a ∈ U, HA a ∈ U := by
    intro a ha
    simp only [hHA, LinearMap.sum_apply, pow_two, Module.End.mul_apply]
    exact U.sum_mem fun j _ => hU _ _ (hU _ _ ha)
  have hΩHA : Commute Ω HA := by
    apply LinearMap.ext
    intro a
    change Ω (HA a) = HA (Ω a)
    simp only [hHA, LinearMap.sum_apply, map_sum, pow_two, Module.End.mul_apply, hΩ]
  have hTHA : Commute T HA := by
    have hT : T = Ω + c • HA := by rw [hΩdef, sub_add_cancel]
    rw [hT]
    exact hΩHA.add_left ((Commute.refl HA).smul_left c)
  have hHAann (a : A) : ∃ p : Polynomial ℂ, p.Monic ∧ Polynomial.aeval HA p a = 0 := by
    obtain ⟨p, hp, hpv⟩ := hHMfin (ι'.1 a)
    refine ⟨p, hp, hι' ?_⟩
    rw [intertwines_aeval_of_intertwines ι'.1 hιH, map_zero]
    exact hpv
  have hΩann (a : A) : ∃ p : Polynomial ℂ, p.Monic ∧ Polynomial.aeval Ω p a = 0 := by
    obtain ⟨p, hp, hpa⟩ := hTann a
    obtain ⟨q', hq', hqa⟩ := hHAann a
    obtain ⟨r, hr, hrv⟩ := exists_monic_aeval_add_smul_eq_zero hTHA (-c) hp hq'
    refine ⟨r, hr, ?_⟩
    have hΩ' : Ω = T + (-c) • HA := by rw [hΩdef, neg_smul, sub_eq_add_neg]
    rw [hΩ']
    exact hrv a hpa hqa
  have hfin (p q' : Polynomial ℂ) (hp : p.Monic) (hq' : q'.Monic) : FiniteDimensional ℂ
      ↥(LinearMap.ker (Polynomial.aeval Ω p) ⊓ LinearMap.ker (Polynomial.aeval HA q')) := by
    obtain ⟨r, hr, hrv⟩ := exists_monic_aeval_add_smul_eq_zero hΩHA c hp hq'
    have hT : Ω + c • HA = T := by rw [hΩdef, sub_add_cancel]
    have := hTfin r hr
    refine Submodule.finiteDimensional_of_le (fun v hv => ?_)
      (S₂ := LinearMap.ker (Polynomial.aeval T r))
    rw [LinearMap.mem_ker, ← hT]
    exact hrv v (LinearMap.mem_ker.mp hv.1) (LinearMap.mem_ker.mp hv.2)
  have hΩL (X : L) (a : A) : Ω (πA X a) = πA X (Ω a) := hΩ X a
  refine cohomologyMap_injective_of_finite_retractions P ι ι' j hj hrange hι g s hs
    (fun G hG => ?_) q
  classical
  let b := Module.finBasis ℂ G
  let W : Submodule ℂ A := ⨆ i, FiniteVectors.orbitSpan ρA (b i : A)
  have hWfin : FiniteDimensional ℂ W := by
    have (i : Fin (Module.finrank ℂ G)) :
        FiniteDimensional ℂ (FiniteVectors.orbitSpan ρA (b i : A)) := hAfin _
    exact Submodule.finiteDimensional_iSup _
  have hGW : ∀ a ∈ G, ∀ k, ρA k a ∈ W := by
    intro a ha k
    have hv : (⟨a, ha⟩ : G) = ∑ i, b.repr ⟨a, ha⟩ i • b i := (b.sum_repr _).symm
    have ha' : a = ∑ i, b.repr ⟨a, ha⟩ i • (b i : A) := by
      calc a = ((⟨a, ha⟩ : G) : A) := rfl
        _ = ((∑ i, b.repr ⟨a, ha⟩ i • b i : G) : A) := by rw [← hv]
        _ = ∑ i, b.repr ⟨a, ha⟩ i • (b i : A) := by
          simp only [Submodule.coe_sum, Submodule.coe_smul]
    rw [ha', map_sum]
    refine W.sum_mem fun i _ => ?_
    rw [map_smul]
    exact W.smul_mem _ (Submodule.mem_iSup_of_mem i (FiniteVectors.action_mem_orbitSpan ρA k _))
  obtain ⟨p, hp, hpW⟩ := exists_monic_forall_aeval_eq_zero Ω W fun v _ => hΩann v
  obtain ⟨r, hr⟩ := exists_retraction_of_finite_casimirKernels P ι' hι' hAcov B hB hBK hBL HM
    hHM hHMfin HA hιH hHApres Ω hΩL hfin p hp
  exact ⟨r, fun a ha => hr a (mem_translateKernel.mpr fun k => hpW _ (hGW a ha k))⟩

end Langlands.Archimedean.HarishChandraPair

/-! ## Finite vectors along injective intertwiners and restriction of the group -/

section FiniteVectorsTransfer

open Langlands

variable {k G H V W : Type*} [Field k] [Monoid G] [Monoid H] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- A vector is finite when its image under an injective linear intertwiner is finite. -/
private theorem isFiniteVector_of_injective_intertwines {ρ : Representation k G V}
    {σ : Representation k G W} (f : V →ₗ[k] W) (hf : Function.Injective f)
    (h : ∀ g v, f (ρ g v) = σ g (f v)) {v : V} (hv : FiniteVectors.IsFiniteVector σ (f v)) :
    FiniteVectors.IsFiniteVector ρ v :=
  (FiniteVectors.isFiniteVector_map_iff
    { toLinearMap := f, isIntertwining' := fun g => LinearMap.ext fun w => h g w } hf v).mp hv

/-- A linear intertwiner takes finite vectors to finite vectors. -/
private theorem isFiniteVector_map_of_intertwines {ρ : Representation k G V}
    {σ : Representation k G W} (f : V →ₗ[k] W) (h : ∀ g v, f (ρ g v) = σ g (f v)) {v : V}
    (hv : FiniteVectors.IsFiniteVector ρ v) : FiniteVectors.IsFiniteVector σ (f v) :=
  hv.map { toLinearMap := f, isIntertwining' := fun g => LinearMap.ext fun w => h g w }

/-- A finite vector stays finite for the restriction of the group along a homomorphism. -/
private theorem isFiniteVector_comp_monoidHom {ρ : Representation k G V} (φ : H →* G) {v : V}
    (hv : FiniteVectors.IsFiniteVector ρ v) : FiniteVectors.IsFiniteVector (ρ.comp φ) v := by
  have : Module.Finite k (FiniteVectors.orbitSpan ρ v) := hv
  change Module.Finite k (FiniteVectors.orbitSpan (ρ.comp φ) v)
  exact Submodule.finiteDimensional_of_le (Submodule.span_le.mpr (Set.range_subset_iff.mpr
    fun h => FiniteVectors.action_mem_orbitSpan ρ (φ h) v))

end FiniteVectorsTransfer

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution LevelHecke KottwitzReal Langlands.QuotientIntegration
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A subspace of a subspace is an additive group. The instance is stated explicitly because
instance search does not find `Submodule.addCommGroup` for nested subspaces. -/
local instance cmHarrisMatsushimaNestedAddCommGroup {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Submodule ℂ V) (T : Submodule ℂ S) : AddCommGroup T :=
  Submodule.addCommGroup T

local instance cmHarrisMatsushimaSmoothSubmoduleAddCommGroup {n : ℕ} {I : Type} [Fintype I]
    [DecidableEq I] {d : I} (Δ : Subgroup (HarrisUnitaryGroup n I d))
    (S : Submodule ℂ (harrisUnitarySmoothQuotient n I d Δ)) : AddCommGroup S :=
  Submodule.addCommGroup S

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (χ : positiveRealScalars →* ℂˣ) {U : SmallCMLevel D}

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "ν" => (D.rationalInvolution.baseChange ℝ).lieMultiplier D.injective_algebraMap_real
local notation "z" => D.positiveRealScalarStabilizer C
local notation "Kf" => (inverseOpposite U.obj).subgroup
local notation "Aχ" => D.automorphicCharacterForms C z χ
local notation "Forms" => fixedVectors (R := ℂ) (V := D.automorphicCharacterForms C z χ)
  (D.automorphicCharacterFiniteAction C z χ) Kf
local notation "πf" => D.automorphicCharacterLevelLieAction C z χ
  (D.positiveRealScalarStabilizer_ad C) Kf
local notation "ρf" => D.automorphicCharacterLevelKAction C z χ
  (D.positiveRealScalarStabilizer_commute C) Kf
local notation "Q" => harrisUnitaryStabilizerPair n I d
local notation "ιQ" => D.actualUnitaryPairInclusion C
local notation "Kc" => harrisUnitaryCompact n I d
local notation "𝔤¹" => HarrisUnitaryLieAlgebra n I

local instance cmHarrisMatsushimaFintypeEmb : Fintype I := Fintype.ofFinite I

/-- The forms of character `χ` are an additive group. The instance is stated explicitly
because instance search does not find `Submodule.addCommGroup` for nested subspaces. -/
local instance cmHarrisMatsushimaCharacterFormsAddCommGroup : AddCommGroup Aχ :=
  Submodule.addCommGroup _

/-- The fixed-level forms of character `χ` are an additive group. -/
local instance cmHarrisMatsushimaFormsAddCommGroup : AddCommGroup Forms :=
  Submodule.addCommGroup _

/-- The compact group `K_c` of the norm-one pair acting on fixed-level forms of character `χ`,
through the inclusion of the norm-one pair into the archimedean pair. -/
abbrev cmHarrisLevelUnitaryKAction : Representation ℂ Kc Forms :=
  (ρf).comp (ιQ).groupHom

/-- The complexified norm-one Lie algebra `𝔤¹` acting on fixed-level forms of character `χ`,
through the inclusion of the norm-one pair into the archimedean pair. -/
abbrev cmHarrisLevelUnitaryLieAction : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ Forms :=
  (πf).comp (ιQ).lieHom

local notation "ρQ" => cmHarrisLevelUnitaryKAction D C χ (U := U)
local notation "πQ" => cmHarrisLevelUnitaryLieAction D C χ (U := U)

omit [IsCMField F] in
/-- Every fixed-level form of character `χ` is `K_c`-finite. -/
theorem cmHarrisLevelForm_isFiniteVector (f : Forms) : FiniteVectors.IsFiniteVector ρQ f := by
  have h₁ : FiniteVectors.IsFiniteVector ρf f :=
    isFiniteVector_of_injective_intertwines (σ := D.automorphicKAction C)
      ((Aχ).subtype ∘ₗ (fixedVectors (R := ℂ) (V := Aχ)
        (D.automorphicCharacterFiniteAction C z χ) Kf).subtype)
      (fun a b h => Subtype.ext (Subtype.ext h)) (fun _ _ => rfl)
      (D.isFiniteVector_automorphicKAction C f.1.1)
  exact isFiniteVector_comp_monoidHom (ιQ).groupHom h₁

variable (S : CMHarrisCompactComponents D C U)

local instance cmHarrisMatsushimaFintypeIndex : Fintype S.index := @Fintype.ofFinite _ S.finite_index

local notation "Δ(" S "," i ")" => cmHarrisComponentLattice D C U ((S).archimedean i) ((S).finiteAdelic i)

local instance cmHarrisMatsushimaCompact (i : S.index) :
    CompactSpace (LeftQuotient (Δ(S, i))) := S.compact i

/-- The arithmetic lattices `Δ_i ⊆ G¹` of the components of a compact atlas. -/
abbrev cmHarrisComponentLatticeFamily : S.index → Subgroup (HarrisUnitaryGroup n I d) :=
  fun i => Δ(S, i)

/-- On each component, restriction intertwines the `K_c`-action on forms with right
translation. -/
theorem cmHarrisAutomorphicSmoothRestriction_unitaryCompact (k : Kc) (f : Forms) (i : S.index) :
    cmHarrisAutomorphicSmoothRestriction D C χ S (ρQ k f) i =
      harrisUnitarySmoothCompactAction n I d (Δ(S, i)) k
        (cmHarrisAutomorphicSmoothRestriction D C χ S f i) :=
  cmHarrisAutomorphicSmoothRestriction_compact D C χ S k f i

/-- On each component, restriction intertwines the `𝔤¹`-action on forms with the complexified
differential. -/
theorem cmHarrisAutomorphicSmoothRestriction_unitaryLie (X : 𝔤¹) (f : Forms) (i : S.index) :
    cmHarrisAutomorphicSmoothRestriction D C χ S (πQ X f) i =
      harrisUnitarySmoothDifferential (Δ(S, i)) X
        (cmHarrisAutomorphicSmoothRestriction D C χ S f i) :=
  cmHarrisAutomorphicSmoothRestriction_lie D C χ S X f i

/-- Restriction of fixed-level forms of character `χ` to the components of a compact atlas,
as a map of `(𝔤¹, K_c)`-modules into the smooth functions on the quotients `Δ_i \ G¹`. -/
def cmHarrisComponentRestrictionIntertwiner :
    coefficientIntertwiners ρQ πQ
      (harrisUnitaryFamilyCompactAction (cmHarrisComponentLatticeFamily D C S))
      (harrisUnitaryFamilyDifferential (cmHarrisComponentLatticeFamily D C S)) :=
  ⟨cmHarrisAutomorphicSmoothRestriction D C χ S, mem_coefficientIntertwiners.mpr
    ⟨fun k f => funext fun i => cmHarrisAutomorphicSmoothRestriction_unitaryCompact D C χ S k f i,
      fun X f => funext fun i => cmHarrisAutomorphicSmoothRestriction_unitaryLie D C χ S X f i⟩⟩

@[simp]
theorem cmHarrisComponentRestrictionIntertwiner_apply (f : Forms) :
    (cmHarrisComponentRestrictionIntertwiner D C χ S).1 f =
      cmHarrisAutomorphicSmoothRestriction D C χ S f :=
  rfl

/-- Restriction to one component takes fixed-level forms to `K_c`-finite smooth functions. -/
theorem cmHarrisAutomorphicSmoothRestriction_mem_finite (f : Forms) (i : S.index) :
    cmHarrisAutomorphicSmoothRestriction D C χ S f i ∈ harrisUnitaryFiniteSmooth (Δ(S, i)) :=
  isFiniteVector_map_of_intertwines (ρ := ρQ)
    (σ := harrisUnitarySmoothCompactAction n I d (Δ(S, i)))
    ((LinearMap.proj i).comp (cmHarrisAutomorphicSmoothRestriction D C χ S))
    (fun k f => cmHarrisAutomorphicSmoothRestriction_unitaryCompact D C χ S k f i)
    (cmHarrisLevelForm_isFiniteVector D C χ f)

/-- Restriction of fixed-level forms to the `K_c`-finite smooth functions on the components. -/
def cmHarrisComponentFiniteRestriction (hn : 0 < n) :
    coefficientIntertwiners ρQ πQ
      (harrisUnitaryFiniteFamilyCompactAction (cmHarrisComponentLatticeFamily D C S))
      (harrisUnitaryFiniteFamilyDifferential (cmHarrisComponentLatticeFamily D C S) hn) :=
  ⟨LinearMap.pi fun i => ((LinearMap.proj i).comp
      (cmHarrisAutomorphicSmoothRestriction D C χ S)).codRestrict
      (harrisUnitaryFiniteSmooth (Δ(S, i)))
      fun f => cmHarrisAutomorphicSmoothRestriction_mem_finite D C χ S f i,
    mem_coefficientIntertwiners.mpr
      ⟨fun k f => funext fun i => Subtype.ext
          (cmHarrisAutomorphicSmoothRestriction_unitaryCompact D C χ S k f i),
        fun X f => funext fun i => Subtype.ext
          (cmHarrisAutomorphicSmoothRestriction_unitaryLie D C χ S X f i)⟩⟩

theorem cmHarrisComponentFiniteRestriction_injective (hn : 0 < n) :
    Function.Injective (cmHarrisComponentFiniteRestriction D C χ S hn).1 := by
  intro f f' h
  apply cmHarrisAutomorphicSmoothRestriction_injective D C χ S
  funext i
  exact congrArg Subtype.val (congrFun h i)

omit [IsCMField F] in
/-- The norm-one pair acts covariantly on fixed-level forms of character `χ`. -/
theorem cmHarrisLevelUnitary_covariant (k : Kc) (x : 𝔤¹) (a : Forms) :
    ρQ k (πQ x a) = πQ ((Q).ad k x) (ρQ k a) := by
  change ρf ((ιQ).groupHom k) (πf ((ιQ).lieHom x) a) =
    πf ((ιQ).lieHom ((Q).ad k x)) (ρf ((ιQ).groupHom k) a)
  rw [(ιQ).map_ad]
  apply Subtype.ext
  apply Subtype.ext
  exact D.automorphicKAction_automorphicLie_apply C _ _ a.1.1

include S in
/-- **A central operator with finite polynomial kernels.** There are finitely many real
compact directions `Y_j` of the norm-one Lie algebra and an operator `T` on the fixed-level
forms of character `χ`, the sum of the squares of a spanning family of norm-one directions,
such that `T − 2 ∑_j (Y_j)²` commutes with the action of `𝔤¹`, every form is killed by a
monic polynomial in `T`, and the kernels of monic polynomials in `T` are finite-dimensional. -/
theorem exists_cmHarrisLevelForms_centralCasimir :
    ∃ (J : Type) (_ : Fintype J) (Y' : J → HarrisUnitaryLieModel n I d) (T : Module.End ℂ Forms),
      (∀ j, HarrisUnitaryLieAlgebra.mk (Y' j : M) ∈ harrisUnitaryCompactLie n I d) ∧
      (∀ (x : 𝔤¹) (b : Forms),
        (T - (2 : ℂ) • ∑ j, πQ (HarrisUnitaryLieAlgebra.mk (Y' j : M)) ^ 2) (πQ x b) =
          πQ x ((T - (2 : ℂ) • ∑ j, πQ (HarrisUnitaryLieAlgebra.mk (Y' j : M)) ^ 2) b)) ∧
      (∀ p : Polynomial ℂ, p.Monic →
        FiniteDimensional ℂ (LinearMap.ker (Polynomial.aeval T p))) ∧
      (∀ b : Forms, ∃ p : Polynomial ℂ, p.Monic ∧ Polynomial.aeval T p b = 0) := by
  classical
  have hn : 0 < n := Nat.zero_lt_of_lt C.rank_gt_one
  obtain ⟨m, Y, J, hspan, hJ, hcenter⟩ := D.exists_harrisNormOneAdaptedCasimir C hn
  have hYker (i : Fin m) : Y i ∈ LinearMap.ker ν := hspan ▸ Submodule.subset_span ⟨i, rfl⟩
  let X : Fin m → LinearMap.ker ν := fun i => ⟨Y i, hYker i⟩
  have hX : Submodule.span ℝ (Set.range X) = ⊤ := by
    apply Submodule.map_injective_of_injective (LinearMap.ker ν).injective_subtype
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    exact hspan
  let T : Module.End ℂ Forms := ∑ i, πf ((1 : ℂ) ⊗ₜ[ℝ] (X i).val) ^ 2
  have hTsmooth (v : Forms) : cmHarrisLevelFormToSmooth D C χ (T v) =
      D.smoothHarrisSquareSum C Y (cmHarrisLevelFormToSmooth D C χ v) := by
    rw [CentralSimpleUnitaryData.smoothHarrisSquareSum_eq]
    simp only [T, LinearMap.sum_apply, map_sum, pow_two, Module.End.mul_apply,
      cmHarrisLevelFormToSmooth_lie, CentralSimpleUnitaryData.smoothLie_tmul, one_smul]
    rfl
  have hTann (v : Forms) : ∃ p : Polynomial ℂ, p.Monic ∧ Polynomial.aeval T p v = 0 := by
    obtain ⟨⟨⟨_, _⟩, hK⟩, hZ'⟩ := D.automorphicToSmooth_mem C v.1.1
    obtain ⟨p, hp, hpv⟩ :=
      D.exists_monic_aeval_smoothHarrisSquareSum C Y J hJ hcenter _ hK hZ'
    refine ⟨p, hp, cmHarrisLevelFormToSmooth_injective D C χ ?_⟩
    rw [intertwines_aeval_of_intertwines (cmHarrisLevelFormToSmooth D C χ) hTsmooth, map_zero]
    exact hpv
  have hTfin (p : Polynomial ℂ) (hp : p.Monic) :
      FiniteDimensional ℂ (LinearMap.ker (Polynomial.aeval T p)) :=
    finiteDimensional_cmHarrisAutomorphic_squareSumKernel D C χ X S hX p hp
  let Y' : J → HarrisUnitaryLieModel n I d := fun j => D.normOneRealLieChart C (X j)
  have hZ (j : J) : (ιQ).lieHom (HarrisUnitaryLieAlgebra.mk (Y' j : M)) =
      (1 : ℂ) ⊗ₜ[ℝ] Y j := by
    change (D.complexLieChartEquiv C).symm
      (harrisUnitaryLieInclusion n I (HarrisUnitaryLieAlgebra.mk (Y' j : M))) = _
    rw [← D.normOneRealLieChart_complexInclusion C (X j)]
    exact (D.complexLieChartEquiv C).symm_apply_apply _
  have hZc (j : J) : HarrisUnitaryLieAlgebra.mk (Y' j : M) ∈ harrisUnitaryCompactLie n I d := by
    change harrisUnitaryLieInclusion n I (HarrisUnitaryLieAlgebra.mk (Y' j : M)) ∈
      harrisKAlgebra n I d
    rw [← D.normOneRealLieChart_complexInclusion C (X j),
      ← D.complexLieChartEquiv_map_centralizer C]
    exact ⟨_, LieSubalgebra.subset_lieSpan ⟨⟨Y j, hJ j j.2⟩, rfl⟩, rfl⟩
  refine ⟨J, inferInstance, Y', T, hZc, ?_, hTfin, hTann⟩
  have hπZ (j : J) (b : Forms) :
      cmHarrisLevelFormToSmooth D C χ (πQ (HarrisUnitaryLieAlgebra.mk (Y' j : M)) b) =
        D.smoothDerivative C (Y j) (cmHarrisLevelFormToSmooth D C χ b) := by
    change cmHarrisLevelFormToSmooth D C χ
      (πf ((ιQ).lieHom (HarrisUnitaryLieAlgebra.mk (Y' j : M))) b) = _
    rw [hZ j, cmHarrisLevelFormToSmooth_lie, CentralSimpleUnitaryData.smoothLie_tmul, one_smul]
  have hι (w : D.complexLieAlgebra) (b : Forms) : cmHarrisLevelFormToSmooth D C χ (πf w b) =
      D.envelopingAction C (UniversalEnvelopingAlgebra.ι ℂ w)
        (cmHarrisLevelFormToSmooth D C χ b) := by
    rw [CentralSimpleUnitaryData.envelopingAction_ι]
    rfl
  set zc := ∑ i, D.harrisEnvelopingSquare (Y i) -
    (2 : ℂ) • ∑ j ∈ J, D.harrisEnvelopingSquare (Y j) with hzc
  have hJs (b : Forms) : cmHarrisLevelFormToSmooth D C χ
      ((∑ j, πQ (HarrisUnitaryLieAlgebra.mk (Y' j : M)) ^ 2) b) =
        D.envelopingAction C (∑ j ∈ J, D.harrisEnvelopingSquare (Y j))
          (cmHarrisLevelFormToSmooth D C χ b) := by
    simp only [_root_.map_sum, LinearMap.sum_apply, pow_two, Module.End.mul_apply, hπZ,
      CentralSimpleUnitaryData.envelopingAction_harrisEnvelopingSquare]
    exact Finset.sum_coe_sort J (fun j => D.smoothDerivative C (Y j)
      (D.smoothDerivative C (Y j) (cmHarrisLevelFormToSmooth D C χ b)))
  have hΩs (b : Forms) : cmHarrisLevelFormToSmooth D C χ
      ((T - (2 : ℂ) • ∑ j, πQ (HarrisUnitaryLieAlgebra.mk (Y' j : M)) ^ 2) b) =
        D.envelopingAction C zc (cmHarrisLevelFormToSmooth D C χ b) := by
    rw [hzc]
    simp only [_root_.map_sub, _root_.map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      hTsmooth, hJs, CentralSimpleUnitaryData.smoothHarrisSquareSum]
  intro x b
  apply cmHarrisLevelFormToSmooth_injective D C χ
  change cmHarrisLevelFormToSmooth D C χ
      ((T - (2 : ℂ) • ∑ j, πQ (HarrisUnitaryLieAlgebra.mk (Y' j : M)) ^ 2)
        (πf ((ιQ).lieHom x) b)) =
    cmHarrisLevelFormToSmooth D C χ (πf ((ιQ).lieHom x)
      ((T - (2 : ℂ) • ∑ j, πQ (HarrisUnitaryLieAlgebra.mk (Y' j : M)) ^ 2) b))
  rw [hΩs, hι, hι, hΩs, ← Module.End.mul_apply, ← Module.End.mul_apply, ← _root_.map_mul,
    ← _root_.map_mul, Subalgebra.mem_center_iff.mp hcenter]

/-- **Injectivity on relative cohomology.** For finite-dimensional coefficient modules `W₁`,
`W₂` of the norm-one pair `(𝔤¹, K_c)` and a coefficient map `g : W₁ → W₂` with an intertwining
left inverse, restriction of the fixed-level forms of character `χ` to the components of a
compact atlas, tensored with `g`, induces injective maps on relative cohomology. -/
theorem cmHarrisComponentRestriction_cohomologyMap_injective
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    [Module.Finite ℂ W₁] [Module.Finite ℂ W₂]
    {σ₁ : Representation ℂ Kc W₁} {τ₁ : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ W₁}
    {σ₂ : Representation ℂ Kc W₂} {τ₂ : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ W₂}
    (g : coefficientIntertwiners σ₁ τ₁ σ₂ τ₂) (s : coefficientIntertwiners σ₂ τ₂ σ₁ τ₁)
    (hs : ∀ w, s.1 (g.1 w) = w) (q : ℕ) :
    Function.Injective ((Q).cohomologyMap
      (tensorMapCoefficientIntertwiners (cmHarrisComponentRestrictionIntertwiner D C χ S) g)
      q) := by
  have hn : 0 < n := Nat.zero_lt_of_lt C.rank_gt_one
  obtain ⟨J, _, Y', T, hZc, hΩ, hTfin, hTann⟩ := exists_cmHarrisLevelForms_centralCasimir D C χ S
  have hΔ (i : S.index) : IsDiscrete (Δ(S, i) : Set (HarrisUnitaryGroup n I d)) :=
    isDiscrete_iff_discreteTopology.mpr (S.discrete i)
  exact cohomologyMap_injective_of_central_finiteKernels (Q)
    (cmHarrisComponentRestrictionIntertwiner D C χ S)
    (cmHarrisComponentFiniteRestriction D C χ S hn)
    (cmHarrisComponentFiniteRestriction_injective D C χ S hn)
    (harrisUnitaryFiniteFamilyInclusion (cmHarrisComponentLatticeFamily D C S) hn)
    (harrisUnitaryFiniteFamilyInclusion_injective _ hn)
    (mem_range_harrisUnitaryFiniteFamilyInclusion _ hn) (fun _ => rfl)
    (cmHarrisLevelUnitary_covariant D C χ) (cmHarrisLevelForm_isFiniteVector D C χ)
    (harrisUnitaryFiniteFamilyPairing _ hΔ) (harrisUnitaryFiniteFamilyPairing_definite _ hΔ)
    (harrisUnitaryFiniteFamilyPairing_compact _ hΔ)
    (harrisUnitaryFiniteFamilyPairing_lie _ hΔ hn) (fun j => HarrisUnitaryLieAlgebra.mk (Y' j : M))
    (fun x y => harrisUnitaryFiniteFamilyCasimir_selfAdjoint _ hΔ hn Y' x y)
    (fun v => harrisUnitaryFiniteFamilyCasimir_locallyFinite _ hn Y' hZc v)
    T 2 hΩ hTfin hTann g s hs q

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
