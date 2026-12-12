import Langlands.Representation.RealReductive.ComplexGroupGKModule
import Langlands.Representation.RealReductive.CasimirGL
import Langlands.Representation.RealReductive.ComplexDiracBoundStatement
import Langlands.Representation.Archimedean.ComplexStandardCentralCharacter
import Langlands.Representation.Archimedean.LowerVermaCentral
import Langlands.Representation.Archimedean.RealLargeLanglandsQuotientReduction
import Langlands.Representation.Archimedean.ComplexStandardSurjectionInjectiveReduction

/-!
# Central characters of unitary representations of `GL_n(ℂ)`

For `P : ComplexGroupRepresentation n` with the infinitesimal character of a highest weight
`wt` (`HasInfinitesimalCharacterOfWeight`):

* `factorCasimir_eq`: the Casimir operator of each factor of `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` acts by the
  real scalar `∑_p μ_p² + ∑_{p<q} (μ_p - μ_q)` with `μ = wt b`;
* `perm_zExponent`, `perm_zBarExponent`: if a nonzero intertwining map from the `U(n)`-finite
  functions of a complex standard module `X(ds)` to the `U(n)`-finite vectors of `P` exists,
  then the lists `(t_i + l_i/2)_i` and `(t_i - l_i/2)_i` of `ds` are rearrangements of
  `wt false + ρ` and `wt true + ρ`.
-/

noncomputable section

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open Langlands.LocalFactor.Archimedean
open scoped TensorProduct Matrix

set_option autoImplicit false

namespace Langlands.RealReductive.ComplexGroupGK

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

local notation "𝔘" => UniversalEnvelopingAlgebra ℂ (HarrisUnitaryLieAlgebra n Bool)

/-! ## The factors -/

/-- The factor of `Fin 2` corresponding to `b : Bool`. -/
def factorIndex (b : Bool) : Fin 2 := if b then 1 else 0

theorem lieEquiv_blockLie (b : Bool) (X : Matrix (Fin n) (Fin n) ℂ) :
    lieEquiv n (ComplexStandardCentralCharacter.blockLie n (factorIndex b) X) =
      HarrisUnitaryLieAlgebra.mk (Pi.single b X) := by
  rw [ComplexStandardCentralCharacter.blockLie_apply]
  change pairEquiv n (ComplexGenericLarge.tensorLieEquiv
    (ComplexGenericLarge.tensorLieEquiv.symm (Pi.single (factorIndex b) X))) = _
  rw [LieEquiv.apply_symm_apply]
  apply HarrisUnitaryLieAlgebra.ext
  funext c
  cases b <;> cases c <;> rfl

/-- The block inclusion `X ↦ (X in the factor b)`. -/
def blockHom (b : Bool) : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n Bool :=
  (lieEquiv n).toLieHom.comp (ComplexStandardCentralCharacter.blockLie n (factorIndex b))

theorem blockHom_apply (b : Bool) (X : Matrix (Fin n) (Fin n) ℂ) :
    blockHom b X = HarrisUnitaryLieAlgebra.mk (Pi.single b X) :=
  lieEquiv_blockLie b X

/-! ## Central elements from the factors -/

/-- The image of `U(ℂ ⊗_ℝ 𝔤𝔩_n(ℂ))` in `U(𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ))`. -/
def envEquiv : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ] 𝔘 :=
  UniversalEnvelopingAlgebra.lift ℂ
    ((UniversalEnvelopingAlgebra.ι ℂ).comp (lieEquiv n).toLieHom)

theorem envEquiv_mem_center {u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ)}
    (hu : u ∈ Subalgebra.center ℂ _) : envEquiv u ∈ Subalgebra.center ℂ 𝔘 := by
  refine Kostant.mem_center_of_commute ℂ _ fun Y => ?_
  have hY : UniversalEnvelopingAlgebra.ι ℂ Y =
      envEquiv (UniversalEnvelopingAlgebra.ι ℂ ((lieEquiv n).symm Y)) := by
    rw [envEquiv, UniversalEnvelopingAlgebra.lift_ι_apply]
    change _ = UniversalEnvelopingAlgebra.ι ℂ (lieEquiv n ((lieEquiv n).symm Y))
    rw [LieEquiv.apply_symm_apply]
  rw [hY, ← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp hu]

/-- The central element of `U(𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ))` given by `z ∈ Z(𝔤𝔩_n(ℂ))` in the factor `b`. -/
def centralElement (b : Bool) (z : VermaGL.center n) : Subalgebra.center ℂ 𝔘 :=
  ⟨envEquiv (ComplexStandardCentralCharacter.blockEnveloping n (factorIndex b) (z : VermaGL.glU n)),
    envEquiv_mem_center (ComplexStandardCentralCharacter.blockEnveloping_mem_center n _ z)⟩

theorem lift_centralElement {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ W) (b : Bool) (z : VermaGL.center n) :
    UniversalEnvelopingAlgebra.lift ℂ ρ (centralElement b z) =
      UniversalEnvelopingAlgebra.lift ℂ (ρ.comp (blockHom b)) (z : VermaGL.glU n) := by
  change ((UniversalEnvelopingAlgebra.lift ℂ ρ).comp
    (envEquiv.comp (ComplexStandardCentralCharacter.blockEnveloping n (factorIndex b))))
      (z : VermaGL.glU n) = _
  congr 1
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro X
  change UniversalEnvelopingAlgebra.lift ℂ ρ (envEquiv
    (ComplexStandardCentralCharacter.blockEnveloping n (factorIndex b)
      (UniversalEnvelopingAlgebra.ι ℂ X))) =
    UniversalEnvelopingAlgebra.lift ℂ (ρ.comp (blockHom b)) (UniversalEnvelopingAlgebra.ι ℂ X)
  rw [ComplexStandardCentralCharacter.blockEnveloping_ι, envEquiv,
    UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply,
    UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- The action of `z ∈ Z(𝔤𝔩_n(ℂ))` in the factor `b` on a highest weight vector. -/
theorem lift_blockHom_hw {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ W) (wt : Bool → Fin n → ℤ) (w : W)
    (hu : ∀ X : HarrisUnitaryLieAlgebra n Bool,
      (∀ (i : Bool) (a c : Fin n), c ≤ a → X.matrices i a c = 0) → ρ X w = 0)
    (hd : ∀ X : HarrisUnitaryLieAlgebra n Bool,
      (∀ (i : Bool) (a c : Fin n), a ≠ c → X.matrices i a c = 0) →
        ρ X w = (∑ i, ∑ k, (wt i k : ℂ) * X.matrices i k k) • w)
    (b : Bool) (z : VermaGL.center n) :
    UniversalEnvelopingAlgebra.lift ℂ (ρ.comp (blockHom b)) (z : VermaGL.glU n) w =
      VermaShifted.upperCharacter n (fun p => (wt b p : ℂ)) z • w := by
  refine VermaShifted.upperCharacter_action n _ _ w (fun p q hpq => ?_) (fun p => ?_) z
  · rw [UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, blockHom_apply]
    refine hu _ fun i a c hca => ?_
    change ((Pi.single b (Matrix.single p q (1 : ℂ)) : Bool → Matrix (Fin n) (Fin n) ℂ)) i a c = 0
    by_cases hib : i = b
    · subst hib
      rw [Pi.single_eq_same, Matrix.single_apply]
      have : ¬ (p = a ∧ q = c) := fun h => absurd (h.1 ▸ h.2 ▸ hpq) (not_lt.mpr hca)
      simp [this]
    · rw [Pi.single_eq_of_ne hib]
      rfl
  · rw [UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, blockHom_apply]
    rw [hd _ fun i a c hac => ?_]
    · congr 1
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single p]
        · change (wt b p : ℂ) * ((Pi.single b (Matrix.single p p (1 : ℂ)) : Bool → Matrix (Fin n) (Fin n) ℂ)) b p p = _
          simp
        · intro k _ hk
          change (wt b k : ℂ) * ((Pi.single b (Matrix.single p p (1 : ℂ)) : Bool → Matrix (Fin n) (Fin n) ℂ)) b k k = 0
          simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ p) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun k _ => ?_
        change (wt i k : ℂ) * ((Pi.single b (Matrix.single p p (1 : ℂ)) : Bool → Matrix (Fin n) (Fin n) ℂ)) i k k = 0
        rw [Pi.single_eq_of_ne hi]
        simp
      · intro h; exact absurd (Finset.mem_univ b) h
    · change ((Pi.single b (Matrix.single p p (1 : ℂ)) : Bool → Matrix (Fin n) (Fin n) ℂ)) i a c = 0
      by_cases hib : i = b
      · subst hib
        rw [Pi.single_eq_same, Matrix.single_apply]
        have : ¬ (p = a ∧ p = c) := fun h => hac (h.1.symm.trans h.2)
        simp [this]
      · rw [Pi.single_eq_of_ne hib]
        rfl

/-- A highest weight vector of `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` is one for each factor. -/
theorem isHighestWeightVector_blockHom {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ W) (wt : Bool → Fin n → ℤ) (w : W)
    (hw0 : w ≠ 0)
    (hu : ∀ X : HarrisUnitaryLieAlgebra n Bool,
      (∀ (i : Bool) (a c : Fin n), c ≤ a → X.matrices i a c = 0) → ρ X w = 0)
    (hd : ∀ X : HarrisUnitaryLieAlgebra n Bool,
      (∀ (i : Bool) (a c : Fin n), a ≠ c → X.matrices i a c = 0) →
        ρ X w = (∑ i, ∑ k, (wt i k : ℂ) * X.matrices i k k) • w)
    (b : Bool) :
    GLPRV.IsHighestWeightVector (ρ.comp (blockHom b)) (fun p => (wt b p : ℂ)) w := by
  have h := lift_blockHom_hw ρ wt w hu hd b
  refine ⟨hw0, fun p q hpq => ?_, fun p => ?_⟩
  · rw [LieHom.comp_apply, blockHom_apply]
    refine hu _ fun i a c hca => ?_
    change ((Pi.single b (Matrix.single p q (1 : ℂ)) : Bool → Matrix (Fin n) (Fin n) ℂ)) i a c = 0
    by_cases hib : i = b
    · subst hib
      rw [Pi.single_eq_same, Matrix.single_apply]
      have : ¬ (p = a ∧ q = c) := fun h => absurd (h.1 ▸ h.2 ▸ hpq) (not_lt.mpr hca)
      simp [this]
    · rw [Pi.single_eq_of_ne hib]
      rfl
  · have h1 := VermaShifted.upperAction_unitU_diag n (fun p => (wt b p : ℂ)) p
    rw [LieHom.comp_apply, blockHom_apply, hd _ fun i a c hac => ?_]
    · congr 1
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single p]
        · change (wt b p : ℂ) * ((Pi.single b (Matrix.single p p (1 : ℂ)) : Bool → Matrix (Fin n) (Fin n) ℂ)) b p p = _
          simp
        · intro k _ hk
          change (wt b k : ℂ) * ((Pi.single b (Matrix.single p p (1 : ℂ)) : Bool → Matrix (Fin n) (Fin n) ℂ)) b k k = 0
          simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ p) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun k _ => ?_
        change (wt i k : ℂ) * ((Pi.single b (Matrix.single p p (1 : ℂ)) : Bool → Matrix (Fin n) (Fin n) ℂ)) i k k = 0
        rw [Pi.single_eq_of_ne hi]
        simp
      · intro h; exact absurd (Finset.mem_univ b) h
    · change ((Pi.single b (Matrix.single p p (1 : ℂ)) : Bool → Matrix (Fin n) (Fin n) ℂ)) i a c = 0
      by_cases hib : i = b
      · subst hib
        rw [Pi.single_eq_same, Matrix.single_apply]
        have : ¬ (p = a ∧ p = c) := fun h => hac (h.1.symm.trans h.2)
        simp [this]
      · rw [Pi.single_eq_of_ne hib]
        rfl

/-! ## The infinitesimal character on the factors -/

/-- **The central elements of each factor act by upper highest-weight characters.** -/
theorem lift_centralElement_of_hasInfinitesimalCharacterOfWeight {V : Type*} [AddCommGroup V]
    [Module ℂ V] (π : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ V)
    (wt : Bool → Fin n → ℤ) (hπ : HasInfinitesimalCharacterOfWeight π wt) (b : Bool)
    (z : VermaGL.center n) :
    UniversalEnvelopingAlgebra.lift ℂ π (centralElement b z) =
      VermaShifted.upperCharacter n (fun p => (wt b p : ℂ)) z • 1 := by
  obtain ⟨W, _, _, ρ, -, -, ⟨w, hw0, hu, hd⟩, hcen⟩ := hπ
  obtain ⟨c, hcW, hcP⟩ := hcen (centralElement b z)
  have h1 := LinearMap.congr_fun hcW w
  rw [lift_centralElement, lift_blockHom_hw ρ wt w hu hd b z, LinearMap.smul_apply,
    Module.End.one_apply] at h1
  have hc : VermaShifted.upperCharacter n (fun p => (wt b p : ℂ)) z = c :=
    smul_left_injective ℂ hw0 h1
  rw [hcP, hc]

theorem lift_gel_two {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W) :
    UniversalEnvelopingAlgebra.lift ℂ ρ (VermaCentral.gel n 2) =
      ∑ p, ∑ q, ρ (Matrix.single p q 1) * ρ (Matrix.single q p 1) := by
  simp only [VermaCentral.gel, VermaCentral.Gm, sq, Matrix.mul_apply, Matrix.of_apply, map_sum,
    map_mul, VermaGL.unitU, UniversalEnvelopingAlgebra.lift_ι_apply]

/-- The value `∑_p μ_p² + ∑_{p<q} (μ_p - μ_q)` of the Casimir operator on a highest weight
vector of weight `μ`. -/
def casimirValue (μ : Fin n → ℤ) : ℝ :=
  ∑ p, (μ p : ℝ) ^ 2 + ∑ p, ∑ q, if p < q then ((μ p : ℝ) - μ q) else 0

/-- **The Casimir operators of the two factors act by real scalars.** -/
theorem factorCasimir_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ V)
    (wt : Bool → Fin n → ℤ) (hπ : HasInfinitesimalCharacterOfWeight π wt) (b : Bool) :
    Langlands.RealReductive.factorCasimir π b = ((casimirValue (wt b) : ℝ) : ℂ) • 1 := by
  have hz := lift_centralElement_of_hasInfinitesimalCharacterOfWeight π wt hπ b
    ⟨VermaCentral.gel n 2, VermaCentral.gel_mem_center n 2⟩
  have hF : Langlands.RealReductive.factorCasimir π b =
      UniversalEnvelopingAlgebra.lift ℂ π (centralElement b
        ⟨VermaCentral.gel n 2, VermaCentral.gel_mem_center n 2⟩) := by
    rw [lift_centralElement, lift_gel_two]
    simp only [LieHom.comp_apply, blockHom_apply]
    rfl
  rw [hF, hz]
  congr 1
  obtain ⟨W, _, _, ρ, -, -, ⟨w, hw0, hu, hd⟩, -⟩ := hπ
  have hhw := isHighestWeightVector_blockHom ρ wt w hw0 hu hd b
  have h1 := lift_blockHom_hw ρ wt w hu hd b ⟨VermaCentral.gel n 2, VermaCentral.gel_mem_center n 2⟩
  rw [lift_gel_two] at h1
  have h2 := DiracGL.casimir_hw (ρ.comp (blockHom b)) hhw
  simp only [LinearMap.sum_apply, Module.End.mul_apply] at h1
  rw [h1] at h2
  refine smul_left_injective ℂ hw0 (h2.trans ?_)
  congr 1
  simp only [casimirValue, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_intCast, apply_ite Complex.ofReal, Complex.ofReal_sub, Complex.ofReal_zero]

/-! ## Parameters of standard modules mapping to `P` -/

theorem lift_comp_lieEquiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ V)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ)) :
    UniversalEnvelopingAlgebra.lift ℂ (π.comp (lieEquiv n).toLieHom) u =
      UniversalEnvelopingAlgebra.lift ℂ π (envEquiv u) := by
  change _ = ((UniversalEnvelopingAlgebra.lift ℂ π).comp envEquiv) u
  congr 1
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro X
  change UniversalEnvelopingAlgebra.lift ℂ (π.comp (lieEquiv n).toLieHom)
      (UniversalEnvelopingAlgebra.ι ℂ X) =
    UniversalEnvelopingAlgebra.lift ℂ π (envEquiv (UniversalEnvelopingAlgebra.ι ℂ X))
  rw [envEquiv, UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply,
    LieHom.comp_apply, LieHom.comp_apply, UniversalEnvelopingAlgebra.lift_ι_apply]

/-- **The parameters of a standard module mapping to `P`.** If a nonzero map from the
`U(n)`-finite functions of the standard module of `ds` to the `U(n)`-finite vectors of `P`
intertwines the Lie algebra actions, then the list of `t + l/2` (for `b = false`) or of
`t - l/2` (for `b = true`) of the characters of `ds` is a rearrangement of `wt b + ρ`. -/
theorem perm_blockExponent (P : ComplexGroupRepresentation n) (wt : Bool → Fin n → ℤ)
    (hP : HasInfinitesimalCharacterOfWeight P.lie wt) (ds : List ComplexCharacterData)
    (hlen : ds.length = n)
    (A : kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n) →ₗ[ℂ]
      (complexFinite n P.action).toSubmodule)
    (hA : ∀ Y f, A (complexStandardLie n ds Y f) = gkLie P Y (A f)) (hA0 : A ≠ 0) (b : Bool) :
    (ds.map (if factorIndex b = 0 then ComplexCharacterData.zExponent
      else ComplexCharacterData.zBarExponent)).Perm
      (List.ofFn fun i => (wt b i : ℂ) + Langlands.Automorphic.ComplexPlaceParameter.rho n i) := by
  set g := (if factorIndex b = 0 then ComplexCharacterData.zExponent
    else ComplexCharacterData.zBarExponent) with hg
  let mu : Fin n → ℂ := fun i =>
    g (ds.get (Fin.cast hlen.symm i)) - Langlands.Automorphic.ComplexPlaceParameter.rho n i
  have hlist : ds.map g =
      List.ofFn fun i => mu i + Langlands.Automorphic.ComplexPlaceParameter.rho n i := by
    apply List.ext_getElem (by simp [hlen])
    intro m h1 h2
    simp only [List.getElem_map, List.getElem_ofFn, mu, sub_add_cancel]
    rfl
  obtain ⟨f, hf⟩ : ∃ f, A f ≠ 0 := by
    by_contra h
    push Not at h
    exact hA0 (LinearMap.ext h)
  have hchar : VermaShifted.upperCharacter n mu =
      VermaShifted.upperCharacter n (fun p => (wt b p : ℂ)) := by
    refine AlgHom.ext fun z => ?_
    have h1 := ComplexStandardCentralCharacter.envelopingAction_blockEnveloping n ds hlen
      (factorIndex b) mu (List.Perm.of_eq hlist) z
    have h2 := envelopingAction_intertwine (complexStandardLie n ds) (gkLie P) A hA
      (ComplexStandardCentralCharacter.blockEnveloping n (factorIndex b) (z : VermaGL.glU n)) f
    rw [h1, Module.algebraMap_end_apply, map_smul] at h2
    have h3 : envelopingAction (gkLie P)
        (ComplexStandardCentralCharacter.blockEnveloping n (factorIndex b) (z : VermaGL.glU n)) =
        UniversalEnvelopingAlgebra.lift ℂ P.lie (centralElement b z) :=
      lift_comp_lieEquiv P.lie _
    rw [h3, lift_centralElement_of_hasInfinitesimalCharacterOfWeight P.lie wt hP b z,
      LinearMap.smul_apply, Module.End.one_apply] at h2
    exact smul_left_injective ℂ hf h2
  rw [hlist]
  exact (VermaShifted.upperCharacter_eq_iff n mu _).mp hchar

end Langlands.RealReductive.ComplexGroupGK
