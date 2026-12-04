import Langlands.Shimura.PEL.HarrisCoefficientFieldLocalization
import Langlands.Shimura.PEL.HarrisTaylorCMBettiLattice
import Mathlib.RingTheory.Localization.BaseChange

/-! # Scalar extension of the transported Betti lattice -/

noncomputable section

open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.Global AdelicFunctoriality Langlands.Shimura.Coefficients

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n) [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Langlands.Global.FinitePlace ℚ) (U : SmallCMLevel D)

local notation "R" => HarrisCoefficientIntegers K p
local notation "B" => K ⊗[ℚ] FiniteCompletion ℚ p
local notation "V" => B ⊗[K] W
local notation "ℓ" => harrisCoefficientPrime p
local notation "Λ" => harrisLattice ρ p (CompactOpenLevel.inverseOpposite U.obj)
local notation "act" => ρ.harrisAdelic p
local notation "Λ(" g ")" => cmHarrisBettiLattice D ρ p U g

private theorem harrisCoefficient_exists_denominator (b : B) :
    ∃ (j : ℕ) (a : R),
      algebraMap R B ((ℓ : R) ^ j) * b = algebraMap R B a := by
  have : IsLocalization.Away (ℓ : R) (HarrisCoefficientFields K p) :=
    harrisCoefficientFields_isLocalizationAway_prime K p
  let e := harrisCoefficientRingEquiv K p
  obtain ⟨⟨a, ⟨_, ⟨j, rfl⟩⟩⟩, h⟩ :=
    IsLocalization.surj (Submonoid.powers (ℓ : R)) (e b)
  refine ⟨j, a, e.injective ?_⟩
  change e (harrisCoefficientIntegersMap K p ((ℓ : R) ^ j) * b) =
    e (harrisCoefficientIntegersMap K p a)
  rw [map_mul, harrisCoefficientRingEquiv_integers, harrisCoefficientRingEquiv_integers, mul_comm]
  exact h

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
private theorem harrisLattice_exists_prime_pow_smul (v : V) :
    ∃ j : ℕ, (ℓ : R) ^ j • v ∈ Λ := by
  have hv : v ∈ Submodule.span B (Λ : Set V) := by
    rw [Submodule.IsLattice.span_eq_top (A := B) (M := Λ)]
    exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem v hv =>
    refine ⟨0, ?_⟩
    have hv' : v ∈ Λ := hv
    convert hv' using 1
    exact (congrArg (· • v) (pow_zero (ℓ : R))).trans (one_smul (M := R) (α := V) v)
  | zero =>
    refine ⟨0, ?_⟩
    convert (Λ).zero_mem using 1
    exact smul_zero (A := V) ((ℓ : R) ^ 0)
  | add v w _ _ hv hw =>
    obtain ⟨i, hi⟩ := hv
    obtain ⟨j, hj⟩ := hw
    refine ⟨i + j, ?_⟩
    have hi' : (ℓ : R) ^ (i + j) • v ∈ Λ := by
      convert (Λ).smul_mem ((ℓ : R) ^ j) hi using 1
      exact (congrArg (· • v) (by rw [add_comm i j, pow_add] :
        (ℓ : R) ^ (i + j) = (ℓ : R) ^ j * (ℓ : R) ^ i)).trans
        (mul_smul ((ℓ : R) ^ j) ((ℓ : R) ^ i) v)
    have hj' : (ℓ : R) ^ (i + j) • w ∈ Λ := by
      convert (Λ).smul_mem ((ℓ : R) ^ i) hj using 1
      exact (congrArg (· • w) (pow_add (ℓ : R) i j)).trans
        (mul_smul ((ℓ : R) ^ i) ((ℓ : R) ^ j) w)
    convert (Λ).add_mem hi' hj' using 1
    exact smul_add ((ℓ : R) ^ (i + j)) v w
  | smul b v _ hv =>
    obtain ⟨i, hi⟩ := hv
    obtain ⟨j, a, ha⟩ := harrisCoefficient_exists_denominator p b
    refine ⟨j + i, ?_⟩
    have he : (ℓ : R) ^ (j + i) • (b • v) = a • ((ℓ : R) ^ i • v) := by
      calc
        (ℓ : R) ^ (j + i) • (b • v) = (ℓ : R) ^ j • ((ℓ : R) ^ i • (b • v)) :=
          (congrArg (· • (b • v)) (pow_add (ℓ : R) j i)).trans
            (mul_smul ((ℓ : R) ^ j) ((ℓ : R) ^ i) (b • v))
        _ = (ℓ : R) ^ j • (b • ((ℓ : R) ^ i • v)) :=
          congrArg ((ℓ : R) ^ j • ·) (smul_comm ((ℓ : R) ^ i) b v)
        _ = algebraMap R B ((ℓ : R) ^ j) • (b • ((ℓ : R) ^ i • v)) :=
          (IsScalarTower.algebraMap_smul B ((ℓ : R) ^ j) (b • ((ℓ : R) ^ i • v))).symm
        _ = (algebraMap R B ((ℓ : R) ^ j) * b) • ((ℓ : R) ^ i • v) :=
          (mul_smul (algebraMap R B ((ℓ : R) ^ j)) b ((ℓ : R) ^ i • v)).symm
        _ = algebraMap R B a • ((ℓ : R) ^ i • v) := by rw [ha]
        _ = a • ((ℓ : R) ^ i • v) := IsScalarTower.algebraMap_smul B a ((ℓ : R) ^ i • v)
    rw [he]
    exact (Λ).smul_mem _ hi

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- Every Betti-frame vector belongs to the transported lattice after multiplication by a
power of the coefficient prime. -/
theorem cmHarrisBettiLattice_exists_prime_pow_smul
    (g : D.rationalInvolution.FiniteAdelicPoints) (v : V) :
    ∃ j : ℕ, (ℓ : R) ^ j • v ∈ Λ(g) := by
  obtain ⟨j, hj⟩ := harrisLattice_exists_prime_pow_smul D ρ p U ((act g).symm v)
  refine ⟨j, (ℓ : R) ^ j • (act g).symm v, hj, ?_⟩
  change act g ((ℓ : R) ^ j • (act g).symm v) = _
  rw [← IsScalarTower.algebraMap_smul B ((ℓ : R) ^ j), map_smul, LinearEquiv.apply_symm_apply,
    IsScalarTower.algebraMap_smul]

variable (l : FinitePlacesAbove K p)

local notation "S" => FiniteCompletion K (Subtype.val l)
local notation "Vₗ" => S ⊗[K] W
local notation "d" => harrisCoefficientComponentPrime K p l
local instance : Algebra R S := harrisCoefficientComponentAlgebra K p l
local instance : Module R Vₗ := Module.compHom Vₗ (algebraMap R S)
local instance : IsScalarTower R S Vₗ := IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- The canonical component of a transported lattice vector in the rational Betti frame. -/
def cmHarrisBettiLatticeComponent (g : D.rationalInvolution.FiniteAdelicPoints) :
    Λ(g) →ₗ[R] Vₗ where
  toFun x := harrisCoefficientEquiv K p W (x : V) l
  map_add' x y := by simp
  map_smul' r x := by
    change harrisCoefficientEquiv K p W (r • (x : V)) l =
      (algebraMap R S r) • harrisCoefficientEquiv K p W (x : V) l
    rw [harrisCoefficientIntegers_smul, harrisCoefficientEquiv_smul,
      harrisCoefficientRingEquiv_integers]
    rfl

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
@[simp] theorem cmHarrisBettiLatticeComponent_apply
    (g : D.rationalInvolution.FiniteAdelicPoints) (x : Λ(g)) :
    cmHarrisBettiLatticeComponent D ρ p U l g x = harrisCoefficientEquiv K p W (x : V) l := rfl

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- Localization of the transported lattice at the element supported at `l` with value `ℓ`
is the completed Betti coefficient module at `l`. -/
theorem cmHarrisBettiLatticeComponent_isLocalizedModule
    (g : D.rationalInvolution.FiniteAdelicPoints) :
    IsLocalizedModule (Submonoid.powers d) (cmHarrisBettiLatticeComponent D ρ p U l g) := by
  have : IsLocalization.Away d S := harrisCoefficientComponent_isLocalizationAway K p l
  constructor
  · intro s
    rw [← (Algebra.lsmul R (A := S) R Vₗ).commutes]
    exact (IsLocalization.map_units S s).map _
  · intro z
    let v : V := (harrisCoefficientEquiv K p W).symm (Pi.single l z)
    obtain ⟨j, hj⟩ := cmHarrisBettiLattice_exists_prime_pow_smul D ρ p U g v
    refine ⟨⟨⟨(ℓ : R) ^ j • v, hj⟩, ⟨d ^ j, ⟨j, rfl⟩⟩⟩, ?_⟩
    change (algebraMap R S (d ^ j)) • z = harrisCoefficientEquiv K p W ((ℓ : R) ^ j • v) l
    rw [harrisCoefficientIntegers_smul, harrisCoefficientEquiv_smul,
      harrisCoefficientRingEquiv_integers, map_pow, harrisCoefficientComponent_algebraMap_singlePrime]
    change (ℓ : S) ^ j • z =
      algebraMap (CoefficientIntegers l.1) S (((ℓ : R) ^ j) l) • harrisCoefficientEquiv K p W v l
    simp [v, Pi.pow_apply]
  · intro x y h
    simp only [cmHarrisBettiLatticeComponent_apply] at h
    refine ⟨⟨d, ⟨1, pow_one d⟩⟩, Subtype.ext ?_⟩
    change d • (x : V) = d • (y : V)
    apply (harrisCoefficientEquiv K p W).injective
    simp only [harrisCoefficientIntegers_smul, harrisCoefficientEquiv_smul,
      harrisCoefficientRingEquiv_integers]
    funext j
    change algebraMap (CoefficientIntegers j.1) (FiniteCompletion K j.1) (d j) •
        harrisCoefficientEquiv K p W (x : V) j =
      algebraMap (CoefficientIntegers j.1) (FiniteCompletion K j.1) (d j) •
        harrisCoefficientEquiv K p W (y : V) j
    by_cases hj : j = l
    · subst j
      rw [h]
    · simp [harrisCoefficientComponentPrime_apply_ne K p l hj]

/-- Extension of scalars from the transported lattice to the completed Betti coefficient module.
The map on a pure tensor is the `l`-component of the vector multiplied by the field scalar. -/
def cmHarrisBettiLatticeScalarExtension (g : D.rationalInvolution.FiniteAdelicPoints) :
    S ⊗[R] Λ(g) ≃ₗ[S] Vₗ := by
  have : IsLocalization.Away d S := harrisCoefficientComponent_isLocalizationAway K p l
  have := cmHarrisBettiLatticeComponent_isLocalizedModule D ρ p U l g
  exact (IsLocalizedModule.isBaseChange (Submonoid.powers d) S
    (cmHarrisBettiLatticeComponent D ρ p U l g)).equiv

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
@[simp] theorem cmHarrisBettiLatticeScalarExtension_tmul
    (g : D.rationalInvolution.FiniteAdelicPoints) (a : S) (x : Λ(g)) :
    cmHarrisBettiLatticeScalarExtension D ρ p U l g (a ⊗ₜ[R] x) =
      a • harrisCoefficientEquiv K p W (x : V) l := by
  unfold cmHarrisBettiLatticeScalarExtension
  exact IsBaseChange.equiv_tmul _ a x

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
