import Langlands.Covering.KazhdanPatterson.KPRankTwoSphericalEmbedding
import Langlands.Covering.KazhdanPatterson.KPRankTwoPrincipalCentre
import Langlands.Covering.KazhdanPatterson.KPSphericalModelRealization
import Langlands.Representation.Unitary.HermitianDual

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (diagonalUnits)
open GeneralLinear.TorusConjugateIntegral (permutation_mem_integralSubgroup)
open NormalizedTwoCocycle.Extension (projection)
open Multiplicative
open scoped ComplexConjugate
attribute [local instance] trivialCoefficientAction

section Form
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
  (b : InvariantPositiveForm ρ) (x : V)

/-- The diagonal matrix coefficient normalized by the squared length of the vector. -/
def kpUnitaryCoefficient (g : G) : ℂ := b.inner x (ρ g x) / b.inner x x

theorem kpUnitaryCoefficient_norm_le (hx : x ≠ 0) (g : G) : ‖kpUnitaryCoefficient b x g‖ ≤ 1 := by
  have hn : b.inner x x ≠ 0 := fun h => hx (b.definite _ h)
  rw [kpUnitaryCoefficient, norm_div, div_le_one (norm_pos_iff.mpr hn)]
  have he : ‖b.inner x (ρ g x)‖ * ‖b.inner (ρ g x) x‖ ≤
      (b.inner x x).re * (b.inner (ρ g x) (ρ g x)).re :=
    InnerProductSpace.Core.inner_mul_inner_self_le (c := b.toInnerProductCore.toCore) _ _
  rw [← b.conj_inner_symm (ρ g x) x, Complex.norm_conj, b.invariant, ← sq, ← sq] at he
  exact (le_abs_self _).trans ((sq_le_sq.mp he).trans (Complex.abs_re_le_norm _))

theorem kpUnitaryCoefficient_scalar (hx : x ≠ 0) {z : G} {d : ℂ} (hz : ρ z x = d • x) :
    kpUnitaryCoefficient b x z = d ∧ ‖d‖ = 1 := by
  have hn : b.inner x x ≠ 0 := fun h => hx (b.definite _ h)
  constructor
  · rw [kpUnitaryCoefficient, hz, ← b.rightFunctional_apply, map_smul,
      smul_eq_mul, b.rightFunctional_apply, mul_div_cancel_right₀ _ hn]
  · have he := b.invariant z x x
    rw [hz, b.smul_left, ← b.rightFunctional_apply, map_smul, smul_eq_mul,
      b.rightFunctional_apply, ← mul_assoc] at he
    have h1 := congrArg norm (mul_right_cancel₀ hn (he.trans (one_mul _).symm))
    rw [norm_mul, Complex.norm_conj, norm_one] at h1
    nlinarith [norm_nonneg d]

theorem kpUnitaryCoefficient_exchange {z g w : G} {d : ℂ} (hz : ρ z x = d • x)
    (hw : ρ w x = x) (he : w⁻¹ * g * w = g⁻¹ * z) :
    d * conj (kpUnitaryCoefficient b x g) = kpUnitaryCoefficient b x g := by
  have hi : b.inner x (ρ g x) = b.inner x (ρ (w⁻¹ * g * w) x) := by
    rw [mul_assoc, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hw,
      ← b.invariant w x (ρ w⁻¹ (ρ g x)), hw, ← Module.End.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, Module.End.one_apply]
  rw [he, map_mul, Module.End.mul_apply, hz, map_smul, ← b.rightFunctional_apply x (d • _),
    map_smul, smul_eq_mul, b.rightFunctional_apply, ← b.invariant g x (ρ g⁻¹ x),
    ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at hi
  rw [kpUnitaryCoefficient, map_div₀, b.conj_inner_symm, b.conj_inner_symm, ← mul_div_assoc, ← hi]

end Form

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hσ : ∀ t u : Fin 2 → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (P : KPPrincipalSeriesCharacter σ D ε)

local notation "ϖ" => (LocalFieldData.ofInstances F).uniformizerUnit
local notation "t" => kpSphericalTorus H 0 hA hσ ϖ (ofAdd (Pi.single 0 1))
local notation "d" => ((P.rankTwoSphericalPair H hσ hA 0 : ℂ) * P.rankTwoSphericalPair H hσ hA 1)

/-- The parameter product acts on every subrepresentation by the scalar power lift. -/
theorem KPPrincipalSeriesCharacter.rankTwoSphericalPair_scalar
    (L : KPGenuineSmoothRep.{0,0} σ D.topology ε)
    (he : letI := D.topology; SmoothRep.IsSubrepresentation L.obj (P.principalSeries hn).obj) :
    letI := D.topology
    ∀ x : L.obj, L.obj.representation (scalarPowerLift σ n ϖ) x = d • x := by
  let := D.topology
  obtain ⟨f, hf⟩ := he
  intro x
  apply hf
  rw [(SmoothRep.hom f).isIntertwining _ _ _ x, map_smul]
  have h := P.rankTwoAmbientCharacter_action hn
    ⟨scalarPowerLift σ n ϖ, scalarPowerLift_mem_center σ n hA ϖ⟩ (SmoothRep.hom f x)
  rw [P.rankTwoAmbientCharacter_power H hσ hA ϖ] at h
  exact h

/-- The elementary diagonal and its scalar multiple of the inverse are conjugate by
an integral lift. Thus the unitary spherical coefficient satisfies the determinant symmetry. -/
theorem KPPrincipalSeriesCharacter.rankTwoSphericalPair_coefficient
    (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (L : KPGenuineSmoothRep.{0,0} σ D.topology ε)
    (he : letI := D.topology; SmoothRep.IsSubrepresentation L.obj (P.principalSeries hn).obj) :
    letI := D.topology
    ∀ (b : InvariantPositiveForm L.obj.representation) (x : L.obj), x ≠ 0 →
      x ∈ fixedVectors L.obj.representation D.lift.range →
      ‖d‖ = 1 ∧ ‖kpUnitaryCoefficient b x t‖ ≤ 1 ∧
      d * conj (kpUnitaryCoefficient b x t) = kpUnitaryCoefficient b x t := by
  let := D.topology
  intro b x hx hk
  have hz := P.rankTwoSphericalPair_scalar H hσ hA L he x
  refine ⟨(kpUnitaryCoefficient_scalar b x hx hz).2, kpUnitaryCoefficient_norm_le b x hx _, ?_⟩
  let w := Equiv.swap (0 : Fin 2) 1
  let k := kpSphericalIntegralLift hD ⟨_, permutation_mem_integralSubgroup w⟩
  apply kpUnitaryCoefficient_exchange b x hz (hw := hk ⟨k, ?_⟩)
  · rw [← kpSphericalTorus_constant H 0 hA hσ,
      ← map_inv (kpSphericalTorus H 0 hA hσ ϖ), ← map_mul]
    refine (kpSphericalTorus_perm hD H 0 hA hσ ϖ w
      (permutation_mem_integralSubgroup w) _).trans ?_
    apply congrArg (kpSphericalTorus H 0 hA hσ ϖ)
    apply toAdd.injective
    funext i
    fin_cases i <;> simp [w]
  · rw [← range_kpSphericalIntegralLift hD]
    exact ⟨_, rfl⟩

end Langlands.KazhdanPatterson
