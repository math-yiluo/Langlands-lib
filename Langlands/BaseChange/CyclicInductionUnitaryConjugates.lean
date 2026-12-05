import Langlands.BaseChange.TwistedSupercuspidalEllipticNonvanishingReduction
import Langlands.BaseChange.SigmaOrbitConjugates
import Langlands.BaseChange.SplitSupercuspidalSelection
import Langlands.BaseChange.CyclicInductionCentralizer
import Langlands.BaseChange.TwistedLocalDescent.DiscriminantWeight
import Langlands.Representation.Character.CharacterValueTransport
import Langlands.Representation.CuspidalSupport.AssociationReduction
import Langlands.Representation.Category.CentralCharacterRegularity

/-!
# Galois conjugates of a unitary supercuspidal representation

For a cyclic extension `E/F` of degree `d` with generator `σ` and a representation `P` of
`GL_m(E)` isomorphic to none of its conjugates `P ∘ σ^k`, `0 < k < d`, the conjugates
`P ∘ σ^i`, `i < d`, are pairwise inequivalent. Pullbacks along `σ^i` keep invariant positive
forms, and a unitarizable irreducible supercuspidal representation of positive rank over a
local field of characteristic zero is square-integrable modulo the centre. The real power
`|det|_E^t` on `GL_m(E)` is the pullback of `|det|_F^t` along restriction of scalars.
-/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear
open scoped NNReal

universe u v uW

section Conjugates

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] {d m : ℕ}
  {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- Pullback along the identity automorphism is the identity. -/
theorem comp_entrywiseAut_one_eq (P : Representation ℂ (GeneralLinear m E) W) :
    P.comp (entrywiseAut (1 : E ≃ₐ[F] E) m).toMonoidHom = P :=
  MonoidHom.ext fun g => congrArg P (entrywiseAut_one_apply (F := F) g)

/-- If `P` is isomorphic to none of `P ∘ σ^k`, `0 < k < d`, then `P ≅ P ∘ σ^i` exactly when
`d` divides `i`. -/
theorem nonempty_equiv_comp_entrywiseAut_pow_iff {σ : E ≃ₐ[F] E} (hσ : IsCyclicAlgebra σ d)
    (P : Representation ℂ (GeneralLinear m E) W)
    (hP : ∀ k : ℕ, 0 < k → k < d → ¬ IsSigmaStable (σ ^ k) m P) (i : ℕ) :
    Nonempty (P.Equiv (P.comp (entrywiseAut (σ ^ i) m).toMonoidHom)) ↔ d ∣ i := by
  have hd : 0 < d := hσ.pos
  have hpow : σ ^ i = σ ^ (i % d) := by
    conv_lhs => rw [← Nat.mod_add_div i d, pow_add, pow_mul, hσ.pow_eq_one, one_pow, mul_one]
  constructor
  · intro h
    by_contra hdi
    have hmod : 0 < i % d := Nat.pos_of_ne_zero fun h0 => hdi (Nat.dvd_of_mod_eq_zero h0)
    rw [hpow] at h
    exact hP (i % d) hmod (Nat.mod_lt i hd) h
  · rintro ⟨j, rfl⟩
    rw [pow_mul, hσ.pow_eq_one, one_pow, comp_entrywiseAut_one_eq]
    exact ⟨Representation.Equiv.refl P⟩

/-- The conjugates `P ∘ σ^i`, `i < d`, are pairwise inequivalent when `P` is isomorphic to
none of `P ∘ σ^k`, `0 < k < d`. -/
theorem conjugates_pairwise_isEmpty_equiv {σ : E ≃ₐ[F] E} (hσ : IsCyclicAlgebra σ d)
    (P : Representation ℂ (GeneralLinear m E) W)
    (hP : ∀ k : ℕ, 0 < k → k < d → ¬ IsSigmaStable (σ ^ k) m P) :
    Pairwise fun (i j : Fin d) =>
      IsEmpty (Representation.Equiv (P.comp (entrywiseAut (σ ^ (i : ℕ)) m).toMonoidHom)
        (P.comp (entrywiseAut (σ ^ (j : ℕ)) m).toMonoidHom)) :=
  sigmaConjugates_pairwise_inequivalent σ P (nonempty_equiv_comp_entrywiseAut_pow_iff hσ P hP)

/-- The entrywise action of an `F`-automorphism fixes the scalar matrices with entries
in `F`. -/
theorem entrywiseAut_scalar_algebraMap (σ : E ≃ₐ[F] E) (z : Fˣ) :
    entrywiseAut σ m (GeneralLinear.scalar (Units.map (algebraMap F E : F →* E) z)) =
      GeneralLinear.scalar (Units.map (algebraMap F E : F →* E) z) := by
  ext i j
  change σ ((GeneralLinear.scalar (Units.map (algebraMap F E : F →* E) z) :
    GeneralLinear m E) i j) = _
  simp only [GeneralLinear.scalar, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_apply, Units.coe_map, MonoidHom.coe_ofClass]
  split_ifs <;> simp

end Conjugates

section Forms

variable {G : Type*} {H : Type*} [Monoid G] [Monoid H] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- An invariant positive form of `ρ` is invariant for every pullback `ρ ∘ f`. -/
def invariantPositiveFormComp {ρ : Representation ℂ G V} (b : InvariantPositiveForm ρ)
    (f : H →* G) : InvariantPositiveForm (ρ.comp f) :=
  { b.toInnerProductCore with invariant := fun g v w => b.invariant (f g) v w }

@[simp]
theorem invariantPositiveFormComp_inner {ρ : Representation ℂ G V} (b : InvariantPositiveForm ρ)
    (f : H →* G) (v w : V) :
    (invariantPositiveFormComp b f).inner v w = b.inner v w := rfl

/-- The value `b(u, u)` of an invariant positive form is real. -/
theorem InvariantPositiveForm.star_inner_self {ρ : Representation ℂ G V}
    (b : InvariantPositiveForm ρ) (u : V) : star (b.inner u u) = b.inner u u :=
  b.conj_inner_symm u u

/-- The value `b(u, u)` of an invariant positive form is nonzero for `u ≠ 0`. -/
theorem InvariantPositiveForm.inner_self_ne_zero {ρ : Representation ℂ G V}
    (b : InvariantPositiveForm ρ) {u : V} (hu : u ≠ 0) : b.inner u u ≠ 0 :=
  fun h => hu (b.definite u h)

end Forms

section Coefficients

variable {G : Type*} [Group G] [TopologicalSpace G] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- An inverse coefficient `g ↦ α b(x, ρ(g⁻¹) y)` is the conjugate of the coefficient
`g ↦ ᾱ b(y, ρ(g) x)`, by invariance and Hermitian symmetry of `b`. -/
theorem InvariantPositiveForm.toSmoothDual_smul_inv_apply {ρ : Representation ℂ G V}
    (b : InvariantPositiveForm ρ) (hρ : IsSmooth ρ) (α : ℂ) (x y : V) (g : G) :
    (α • b.toSmoothDual hρ x).val (ρ g⁻¹ y) =
      star ((star α • b.toSmoothDual hρ y).val (ρ g x)) := by
  have h1 : (α • b.toSmoothDual hρ x).val (ρ g⁻¹ y) = α * b.inner x (ρ g⁻¹ y) := rfl
  have h2 : (star α • b.toSmoothDual hρ y).val (ρ g x) = star α * b.inner y (ρ g x) := rfl
  have hy : ρ g (ρ g⁻¹ y) = y := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have h3 : b.inner x (ρ g⁻¹ y) = b.inner (ρ g x) y := by
    rw [← b.invariant g x (ρ g⁻¹ y), hy]
  have h4 : star (b.inner y (ρ g x)) = b.inner (ρ g x) y := b.conj_inner_symm (ρ g x) y
  rw [h1, h2, star_mul', star_star, h4, h3]

end Coefficients

section SquareIntegrable

variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- The square-integrability of positive-rank unitarizable supercuspidals, stated for the
canonical topological data of a `p`-adic field, holds for any topological data on it. -/
private theorem unitarizableSupercuspidal_isSquareIntegrable_of_data {p : ℕ}
    [Fact p.Prime] {L : PadicField.{v} p} (S : L.TopologicalData) {n : ℕ} (hn : 0 < n) :
    letI := S.topology
    ∀ A : SupercuspidalRep.{v, uW} (F := L.Carrier) (n := n),
      IsUnitarizable A.obj.representation → S.IsSquareIntegrable A.obj.representation := by
  rw [S.eq_canonicalTopologicalData]
  exact Classification.unitarizableSupercuspidal_isSquareIntegrable L hn

/-- Over a nonarchimedean local field of characteristic zero, an irreducible unitarizable
supercuspidal representation of `GL_n(E)`, `0 < n`, is square-integrable modulo the centre. -/
theorem isSquareIntegrable_of_isUnitarizable_of_isSupercuspidal [CharZero E] {n : ℕ}
    (hn : 0 < n) {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (P : Representation ℂ (GeneralLinear n E) W) (hP : P.IsIrreducible)
    (hsc : IsSupercuspidal P) (hu : IsUnitarizable P) :
    JacquetLanglands.IsSquareIntegrable P := by
  let p := CharZeroLocalField.residueChar E
  let : Fact p.Prime := ⟨CharZeroLocalField.residueChar_prime E⟩
  let L := CharZeroLocalField.padicField E
  let S : L.TopologicalData := CharZeroLocalField.topologicalData E
  let A : SupercuspidalRep.{v, uW} (F := E) (n := n) := ⟨SmoothRep.of P hsc.1.1, hP, hsc⟩
  exact unitarizableSupercuspidal_isSquareIntegrable_of_data S hn A hu

end SquareIntegrable

section RealPower

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [IsModuleTopology F E] [FiniteDimensional F E] {d m : ℕ}

/-- `|det (ι h)|_F^t = |det h|_E^t` for the restriction-of-scalars embedding `ι`: the
normalized absolute value of `E` is that of `F` composed with the norm. -/
theorem realPowerCharacter_determinantNorm_restrictionEmbedding
    (b : Module.Basis (Fin d) F E) (t : ℝ) (h : GeneralLinear m E) :
    realPowerCharacter ((LocalFieldData.ofInstances F).determinantNorm (m * d)) t
        (restrictionEmbedding b m h) =
      realPowerCharacter ((LocalFieldData.ofInstances E).determinantNorm m) t h := by
  have habs : ((LocalFieldData.ofInstances F).determinantNorm (m * d)
      (restrictionEmbedding b m h) : ℝ≥0) =
      ((LocalFieldData.ofInstances E).determinantNorm m h : ℝ≥0) := by
    apply NNReal.eq
    rw [LocalFieldData.determinantNorm_coe, LocalFieldData.determinantNorm_coe,
      determinant_restrictionEmbedding, TwistedLocalDescent.normalizedAbs_ofInstances,
      TwistedLocalDescent.normalizedAbs_ofInstances]
    exact TwistedLocalDescent.residueNormalizedAbsoluteValue_norm _
  apply Units.ext
  rw [coe_realPowerCharacter, coe_realPowerCharacter, habs]

/-- The function `x ↦ |x|^t` on the units of a nonarchimedean local field is locally
constant. -/
theorem isLocallyConstant_realPowerCharacter_normalizedAbsUnits (t : ℝ) :
    IsLocallyConstant fun x : Fˣ =>
      ((realPowerCharacter (LocalFieldData.ofInstances F).normalizedAbsUnits t x : ℂˣ) : ℂ) := by
  have h0 : IsOpen (((LocalFieldData.ofInstances F).normalizedAbsUnits).ker : Set Fˣ) :=
    (LocalFieldData.ofInstances F).isOpen_ker_normalizedAbsUnits
  have h1 : IsOpen ((realPowerCharacter (LocalFieldData.ofInstances F).normalizedAbsUnits t).ker :
      Set Fˣ) :=
    isOpen_ker_realPowerCharacter (G := Fˣ) _ h0 t
  exact (isLocallyConstant_of_isOpen_character_ker (H := Fˣ) _ h1).comp fun z : ℂˣ => (z : ℂ)

end RealPower

end Langlands.BaseChange
