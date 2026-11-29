import Langlands.Global.AdelicSiegelHalfModulus
import Langlands.Global.AdelicUniformTemperednessTorusFrame
import Langlands.Global.AdelicWeakConstantTermHalfModulusProof
import Langlands.Global.SimpleRootBoxCompact

/-! # Normalized exponents on Siegel cones

On a cone of comparable nonnegative root logarithms, a finite family of nonpositive
root coefficient vectors, each with a negative entry, gives one strictly positive
decay rate. The half modulus converts this rate into a bound on the values of the
unnormalized parameters at the actual split-component shifts. -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints AdelicSiegelFactors PositiveRealTorus

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (j : T₀ ⟶ fam.T)
  (J : StandardIndex F G fam.i fam.ν)

local notation "Torus" => intrinsicSubgroup F T₀
local notation "P" => fam.P J
local notation "aG" => positiveMap F G fam.T fam.i T₀ j
local notation "bG" => map F P G (fam.p J)
local notation "ℓ" => fun (a : Torus) (α : characterLattice fam.T) => logNormHom F T₀ a.val (j ≫ α)

/-- Simple relative roots outside the standard index `J`. -/
abbrev ComplementarySimpleRoot : Type := {α : simpleRelativeRoots fam.i fam.ν // α.val ∉ J.val}

local notation "Δc" => ComplementarySimpleRoot fam J

/-- A positive point of the Siegel torus whose Levi root logarithms vanish is represented
in the actual positive split component. The half modulus there is the Siegel square root. -/
theorem exists_siegelSplitPoint_halfModulus
    (hsetup : IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j)
    (a : Torus) (hJ : ∀ β ∈ J.val, ℓ a β = 0) :
    ∃ b : fam.positiveSplitComponent J, bG b.val = aG a ∧
      ‖fam.halfModulus J b.val‖ = Real.sqrt (siegelModulus F G fam.T fam.i fam.ν T₀ j a) := by
  let t := map F T₀.toGrp fam.T.toGrp (CommGroupScheme.groupHom j) a.val
  have ht : t ∈ intrinsicSubgroup F fam.T :=
    map_intrinsicSubgroup_le F T₀ fam.T j ⟨a.val, a.property, rfl⟩
  have hlog (β : characterLattice fam.T) : characterLog F fam.T.toGrp t β = ℓ a β := by
    dsimp only [t]
    rw [characterLog_map]
    rfl
  obtain ⟨b, hb, hpoint⟩ := positiveTorusSplitComponent F G fam J t ht (fun β hβ =>
    fam.characterValue_eq_one_of_characterLog_eq_zero ht ((hlog β).trans (hJ β hβ)))
  have heq : bG b = aG a := by
    rw [hpoint]
    change map F fam.T.toGrp G fam.i t =
      map F T₀.toGrp G (CommGroupScheme.groupHom j ≫ fam.i) a.val
    rw [map_comp_apply_of_hom]
  refine ⟨⟨b, hb⟩, heq, ?_⟩
  rw [fam.halfModulus_eq_siegelSqrt_of_positiveSplitComponent standardNestedHalfModulusCompatibility
    hsetup J a ⟨b, hb⟩ heq, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

private theorem exists_uniform_negative_root_sum_bound {A : Type u} [Fintype A]
    (S : Finset (A → ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (hneg : ∀ c ∈ S, (∀ α, c α ≤ 0) ∧ ∃ α, c α < 0) :
    ∃ ε > 0, ∀ c ∈ S, ∀ x : A → ℝ, (∀ α, 0 ≤ x α) →
      (∀ α β, δ * x β ≤ x α) → ∀ β, ∑ α, c α * x α ≤ -(ε * x β) := by
  classical
  by_cases hS : S.Nonempty
  · have : Nonempty {c // c ∈ S} := by
      obtain ⟨c, hc⟩ := hS
      exact ⟨⟨c, hc⟩⟩
    let root (c : {c // c ∈ S}) : A := (hneg c.val c.property).2.choose
    let gain (c : {c // c ∈ S}) : ℝ := -c.val (root c)
    have hgain (c : {c // c ∈ S}) : 0 < gain c :=
      neg_pos.mpr (hneg c.val c.property).2.choose_spec
    obtain ⟨c₀, hc₀⟩ := Finite.exists_min gain
    refine ⟨gain c₀ * δ, mul_pos (hgain c₀) hδ, fun c hc x hx hcmp β => ?_⟩
    let α := root ⟨c, hc⟩
    have hκ : gain c₀ ≤ -c α := hc₀ ⟨c, hc⟩
    have hle : c α ≤ -gain c₀ := by linarith
    have hrest : ∑ a ∈ Finset.univ.erase α, c a * x a ≤ 0 :=
      Finset.sum_nonpos fun a _ => mul_nonpos_of_nonpos_of_nonneg ((hneg c hc).1 a) (hx a)
    calc
      ∑ a, c a * x a ≤ c α * x α := by
        rw [← Finset.sum_erase_add Finset.univ (fun a => c a * x a) (Finset.mem_univ α)]
        exact add_le_of_nonpos_left hrest
      _ ≤ (-gain c₀) * x α := mul_le_mul_of_nonneg_right hle (hx α)
      _ ≤ (-gain c₀) * (δ * x β) :=
        mul_le_mul_of_nonpos_left (hcmp α β) (neg_nonpos.mpr (hgain c₀).le)
      _ = -((gain c₀ * δ) * x β) := by ring
  · refine ⟨1, zero_lt_one, fun c hc => ?_⟩
    exact (hS ⟨c, hc⟩).elim

/-- For every coefficient vector in a fixed finite set of nonpositive vectors with a
negative entry, a normalized exponent with that real part has a uniform decay rate.
At the corresponding positive split-component point, its unnormalized character
value is bounded by the Siegel half modulus times the exponential decay factor. -/
def SiegelConeExponentBoundStatement [Fintype Δc] : Prop :=
  IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j →
  ∀ (S : Finset (Δc → ℝ)) (δ : ℝ), 0 < δ →
  (∀ c ∈ S, (∀ α, c α ≤ 0) ∧ ∃ α, c α < 0) →
  ∃ ε > 0, ∀ a : Torus,
    (∀ β ∈ J.val, ℓ a β = 0) →
    (∀ α : Δc, 0 ≤ ℓ a α.val.val) →
    (∀ α β : Δc, δ * ℓ a β.val.val ≤ ℓ a α.val.val) →
    ∃ b : fam.positiveSplitComponent J, bG b.val = aG a ∧
      ∀ (lam : ComplexCharacterParameter F P) (c : Δc → ℝ), c ∈ S →
        realParameterPairing F P (parameterRealPart F P lam) (characterLog F P b.val) =
          (∑ α : Δc, c α * ℓ a α.val.val) →
        ∀ β : Δc, ‖parameterPower F P (lam + halfModulusParameter F P) b.val‖ ≤
          Real.sqrt (siegelModulus F G fam.T fam.i fam.ν T₀ j a) * Real.exp (-(ε * ℓ a β.val.val))

/-- The decay rate is the cone aperture multiplied by the least magnitude of a
chosen negative coefficient in each vector. -/
theorem siegelConeExponentBound [Fintype Δc] : fam.SiegelConeExponentBoundStatement j J := by
  intro hsetup S δ hδ hneg
  obtain ⟨ε, hε, hbound⟩ := exists_uniform_negative_root_sum_bound S δ hδ hneg
  refine ⟨ε, hε, fun a hJ hx hcmp => ?_⟩
  obtain ⟨b, hb, hmod⟩ := fam.exists_siegelSplitPoint_halfModulus j J hsetup a hJ
  refine ⟨b, hb, fun lam c hc hreal β => ?_⟩
  rw [parameterPower_add, norm_mul,
    ← show fam.halfModulus J b.val = parameterPower F P (halfModulusParameter F P) b.val from rfl,
    hmod, mul_comm]
  rw [parameterPower, Complex.norm_exp, complexParameterPairing_re, hreal]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hbound c hc (fun α => ℓ a α.val.val)
    hx hcmp β)) (Real.sqrt_nonneg _)

end Langlands.Global.StandardParabolicFamily
