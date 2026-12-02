import Langlands.Global.AdelicTruncatedEisensteinAsymptoticsStatement
import Langlands.Global.AdelicWavePacketRationalInvariance
import Langlands.Global.ArthurParabolicSpacesProof
import Langlands.Global.ArthurTruncationWeyl
import Langlands.Global.EisensteinConstantTerm.Height
import Langlands.Representation.LanglandsClassification.StandardParabolicDatum

/-! # Rational invariance of continued standard Eisenstein families -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct Set
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {J : Set (characterLattice T)} (hJ : J ⊆ simpleRelativeRoots i ν)

local notation "P" => Standard.parabolicScheme i ν J
local notation "p" => Standard.parabolicHom i ν J
local notation "l" => Standard.leviToParabolic i ν J
local notation "r" => Standard.unipotentToParabolic i ν J
local notation "A" => AdelicGroupPoints F G
local notation "Λ" => ComplexCharacterParameter F P

omit [NumberField F] in
include hG hi hν hJ in
/-- The standard convergence chamber for any threshold contains a parameter.
The fundamental weights outside the Levi give a real character of the parabolic. -/
theorem exists_isStandardRegularParameter (R : ℝ) :
    ∃ lam : Λ, IsStandardRegularParameter D J R lam := by
  classical
  let Δ := simpleRelativeRoots i ν
  let : Fintype Δ := (hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ν).fintype
  let s (β : Δ) : ℝ := if β.val ∈ J then 0 else max R 0 + 1
  let χ : Vstar T := ∑ β : Δ, s β • Idempotence.fundamentalWeight hG hi hν D β
  have hpair (α : Δ) : pair T χ (D.realCoroot (simpleToRelativeRoot i ν α)) = s α := by
    change ((pair T).flip (D.realCoroot (simpleToRelativeRoot i ν α))) χ = s α
    rw [map_sum, Finset.sum_eq_single α]
    · rw [map_smul, LinearMap.flip_apply, Idempotence.pair_fundamentalWeight_coroot]
      simp
    · intro β _ hβα
      rw [map_smul, LinearMap.flip_apply, Idempotence.pair_fundamentalWeight_coroot, ite_eq_right hβα,
        smul_zero]
    · simp
  have hχ : χ ∈ corootAnnihilator i D J := by
    rw [mem_corootAnnihilator]
    intro α hα
    let β : Δ := ⟨α.val, hJ hα⟩
    change pair T χ (D.realCoroot (simpleToRelativeRoot i ν β)) = 0
    rw [hpair]
    exact ite_eq_left hα
  rw [← (parabolicSpacesComparison F G hG T i hi ν hν D J hJ).2.1] at hχ
  obtain ⟨m, hm⟩ := hχ
  let complexify : RealCharacterParameter F P →ₗ[ℝ] Λ :=
    AlgebraTensorModule.map Complex.ofRealCLM.toLinearMap LinearMap.id
  have hreal : (parameterRealPart F P).comp complexify = LinearMap.id := by
    apply AlgebraTensorModule.ext
    intro u ψ
    change (u : ℂ).re ⊗ₜ[ℤ] ψ = u ⊗ₜ[ℤ] ψ
    rw [Complex.ofReal_re]
  refine ⟨complexify m, fun α hα hnJ => ?_⟩
  rw [show parameterRealPart F P (complexify m) = m from LinearMap.congr_fun hreal m, hm]
  rw [corootVector, dite_eq_left (simpleToRelativeRoot i ν ⟨α, hα⟩).property, hpair ⟨α, hα⟩]
  change R < if α ∈ J then 0 else max R 0 + 1
  rw [ite_eq_right hnJ]
  exact (le_max_left R 0).trans_lt (lt_add_of_pos_right _ zero_lt_one)

omit [NumberField F] in
include hi in
/-- In complex linear coordinates a standard convergence chamber is open,
as each inequality in its definition tests a real linear form. -/
theorem isOpen_setOf_isStandardRegularParameter (R : ℝ) {n : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] Λ) :
    IsOpen {t | IsStandardRegularParameter D J R (e t)} := by
  have hset : {t | IsStandardRegularParameter D J R (e t)} =
      ⋂ α ∈ (simpleRelativeRoots i ν \ J), {t |
        R < pair T (restrictToTorus F i ν J (parameterRealPart F P (e t))) (corootVector D α)} := by
    ext t
    simp only [mem_ofPred_eq, mem_iInter, IsStandardRegularParameter, mem_sdiff, and_imp]
  rw [hset]
  refine ((hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ν).subset sdiff_subset).isOpen_biInter
    fun α _ => isOpen_lt continuous_const ?_
  let L : (Fin n → ℂ) →ₗ[ℝ] ℝ :=
    (pair T).flip (corootVector D α) ∘ₗ restrictToTorus F i ν J ∘ₗ parameterRealPart F P ∘ₗ
      e.toLinearMap.restrictScalars ℝ
  exact L.continuous_of_finiteDimensional

variable {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν J) K)
  {q : ℕ} {v : Fin q → AdelicGroupPoints F G → ℂ}
  {b : Fin q → ComplexCharacterParameter F (Standard.parabolicScheme i ν J) → ℂ}
  {E : ComplexCharacterParameter F (Standard.parabolicScheme i ν J) → AdelicGroupPoints F G → ℂ}
  {DE : Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν J))} {R : ℝ}
  (hreg : ∀ lam, IsStandardRegularParameter D J R lam → ∀ g,
    E lam g = ∑ j, b j lam * hK.eisensteinSeries (v j) lam g)

/-- Left rational invariance on the common holomorphy domain of a finite
standard Eisenstein family. The rational invariance of the inducing functions
and agreement with the Eisenstein sums on the regular chamber suffice. -/
def StandardEisensteinFamilyRationalInvarianceStatement (v : Fin q → A → ℂ)
    (b : Fin q → Λ → ℂ) (E : Λ → A → ℂ) (DE : Set Λ) (R : ℝ) : Prop :=
  have := ‹LocallyOfFiniteType G.X.hom›;
  (∀ j, IsLeftInvariantUnder F G (parabolicQuotientSubgroup F p r l) (v j)) →
  (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE) →
  (∀ lam, IsStandardRegularParameter D J R lam → ∀ g,
    E lam g = ∑ j, b j lam * hK.eisensteinSeries (v j) lam g) →
  ∀ lam ∈ DE, IsLeftInvariantUnder F G (rationalSubgroup F G) (E lam)

include hG hi hν hJ in
/-- Reindex each series on the regular chamber and apply scalar meromorphic
uniqueness to the combination. -/
theorem standardEisensteinFamilyRationalInvariance :
    StandardEisensteinFamilyRationalInvarianceStatement D hK v b E DE R := by
  intro hv hE hagree lam hlam δ hδ g
  let : FiniteDimensional ℂ Λ := (hE g).1
  let e := (Module.finBasis ℂ Λ).equivFun.symm
  let O := {t | IsStandardRegularParameter D J R (e t)}
  obtain ⟨lam₀, h₀⟩ := exists_isStandardRegularParameter hG hi hν D hJ R
  have hO : O.Nonempty := ⟨e.symm lam₀, by simpa only [O, mem_ofPred_eq,
    LinearEquiv.apply_symm_apply] using h₀⟩
  have hstr := Standard.parabolicStructure i ν hG hi hν J hJ
  have heq := (hE (δ * g)).eqOn_of_eqOn_open (hE g) e
    (isOpen_setOf_isStandardRegularParameter hi D R e) hO
    (by
      intro t ht
      change E (e t) (δ * g) = E (e t) g
      rw [hagree (e t) ht.1 (δ * g), hagree (e t) ht.1 g]
      exact Finset.sum_congr rfl fun j _ => congrArg (b j (e t) * ·)
        (eisensteinSeries_leftRationalInvariant hK (hv j) hstr.2.2.1 hstr.2.1 (e t) δ hδ g))
  exact heq ⟨hlam, hlam⟩

include hreg in
/-- Each regular-chamber slice is Borel measurable. The height twists give
continuous summands, and the rational coset space is countable. -/
theorem measurable_standardEisensteinFamily_of_regular
    (hv : ∀ j, Continuous (v j)) {lam : Λ}
    (hlam : IsStandardRegularParameter D J R lam) :
    Measurable (E lam) := by
  have hsum : E lam = fun g => ∑ j, b j lam * hK.eisensteinSeries (v j) lam g :=
    funext (hreg lam hlam)
  rw [hsum]
  refine Finset.measurable_fun_sum _ fun j _ => measurable_const.mul ?_
  refine Measurable.tsum fun c => ?_
  exact ((hK.continuous_parameterTwist (hv j) lam).comp
    (continuous_const.mul continuous_id)).measurable

end Langlands.Global
