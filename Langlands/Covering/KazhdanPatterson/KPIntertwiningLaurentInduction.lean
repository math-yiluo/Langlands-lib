import Langlands.Covering.KazhdanPatterson.KPSimpleLaurent
import Langlands.Covering.KazhdanPatterson.KPIntertwiningRationalityStatement
import Langlands.Covering.KazhdanPatterson.KPRootPowerWeyl
import Langlands.Group.GL.PermutationInversionComposition

/-! # Laurent dependence of the pole-cleared standard scalar integrals

For a genuine inducing datum `P`, a permutation `w` with a lift `g` and a vector `f`, the standard
scalar integral of the unramified section `S_z f` of the twist `P_z`, multiplied by the product of
the reciprocal Euler factors of the inverted roots, is a finite Laurent polynomial in `z` on the
convergence chamber. The proof is by induction on the length of `w`, splitting off a simple
reflection on the right as in the convergence proof (Kazhdan–Patterson, proof of
Proposition I.2.3, pp. 63–65). The rank-one factor is the module `KPSimpleLaurent`; the
intermediate vector of the Weyl pullback is rewritten, by finite interpolation, as a combination of
finitely many fixed vectors with coefficients that are finite Laurent functions of `z`. -/

noncomputable section

open scoped NNReal ENNReal
open MeasureTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation simpleReflection permutationInversions
  permutationInversionCount)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits)
open GeneralLinear.PositiveSpherical (rootValue lt_of_succ)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

/-! ### Inversions of the identity and of a simple reflection -/

section Inversions

variable {m : ℕ}

theorem permutationInversions_one :
    permutationInversions (m + 1) (1 : Equiv.Perm (Fin (m + 1))) = ∅ := by
  ext ij
  rw [GeneralLinear.mem_permutationInversions_iff]
  simp only [Equiv.Perm.coe_one, id_eq, Finset.notMem_empty, iff_false]
  exact fun h => lt_asymm h.1 h.2

theorem permutationInversions_simpleReflection {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val) :
    permutationInversions (m + 1) (simpleReflection k k') = {(k, k')} := by
  ext ⟨i, j⟩
  rw [GeneralLinear.mem_permutationInversions_iff, Finset.mem_singleton, Prod.mk.injEq,
    ← GeneralLinear.PositiveSpherical.isInversionRoot_simpleReflection_iff hk]
  unfold GeneralLinear.IsInversionRoot
  rw [simpleReflection, Equiv.swap_inv]

end Inversions

/-! ### The coordinate integral -/

section Coordinate

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The standard scalar integral `x ↦ ∫ S(g⁻¹ a x) da` of a function `S` on the cover, for the
coordinate measure on the lifted inversion subgroup. -/
def kpCoordinateIntegral {w : Equiv.Perm (Fin (m + 1))} {g : σ.Extension}
    (hg : projection σ g = permutation (m + 1) F w) (μF : @Measure F (borel F))
    (S : σ.Extension → ℂ) (x : σ.Extension) : ℂ :=
  ∫ a, S (g⁻¹ * a.val * x) ∂(kpInversionMeasure D hn hg μF)

/-- For a lift of the identity the coordinate integral is evaluation at `g⁻¹ x`. -/
theorem kpCoordinateIntegral_one {g : σ.Extension}
    (hg : projection σ g = permutation (m + 1) F 1) (μF : @Measure F (borel F))
    (S : σ.Extension → ℂ) (x : σ.Extension) :
    kpCoordinateIntegral D hn hg μF S x = S (g⁻¹ * x) := by
  let : MeasurableSpace F := borel F
  have hlift : ∀ X, kpInversionLift σ hn (1 : Equiv.Perm (Fin (m + 1))) X = 1 := by
    intro X
    rw [kpInversionLift]
    exact (congrArg (kpUpperUnipotentLift σ hn)
      (Subtype.ext (GeneralLinear.PositiveSpherical.inversionCoordinates_symm_one X) :
        (_ : GeneralLinear.upperUnipotent (m + 1) F) = 1)).trans (map_one _)
  have hfun : (fun X => (fun a : kpIntertwiningSubgroup σ D hn g => S (g⁻¹ * a.val * x))
      ⟨kpInversionLift σ hn (1 : Equiv.Perm (Fin (m + 1))) X, kpInversionLift_mem hg X⟩) =
      fun _ => S (g⁻¹ * x) := by
    funext X
    change S (g⁻¹ * kpInversionLift σ hn 1 X * x) = _
    rw [hlift X, mul_one]
  unfold kpCoordinateIntegral
  rw [integral_kpInversionMeasure hg μF (fun a : kpIntertwiningSubgroup σ D hn g =>
    S (g⁻¹ * a.val * x)), hfun, Measure.pi_of_empty (x := isEmptyElim), integral_const]
  simp

end Coordinate

/-! ### Root characters, factors and chambers under a simple reflection -/

section Chamber

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0) (P : KPPrincipalSeriesCharacter σ D ε)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

/-- The unramified twist `P_z` of a genuine inducing datum `P`. -/
local notation "𝒯" => KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ

/-- The twisted root characters of a Weyl pullback at `z ∘ w⁻¹` are those of the original datum
at `z`, at the roots transported by `w⁻¹`. -/
theorem kpUnramifiedRootCharacters_weylTwist {w : Equiv.Perm (Fin (m + 1))} {g : σ.Extension}
    (hg : projection σ g = permutation (m + 1) F w) (z : Fin (m + 1) → ℂˣ) (i j : Fin (m + 1)) :
    kpUnramifiedRootCharacters hϖ (P.weylTwist hg) H c hA hσ (z ∘ w.symm) i j =
      kpUnramifiedRootCharacters hϖ P H c hA hσ z (w.symm i) (w.symm j) := by
  unfold kpUnramifiedRootCharacters
  rw [kpRootPowerCharacter_unramifiedTwist hϖ σ H c hA hσ,
    kpRootPowerCharacter_unramifiedTwist hϖ σ H c hA hσ, P.centralCharacter_weylTwist hg,
    kpRootPowerCharacter_weylTwist σ H c n hA hσ hg]
  rfl

/-- The regularizing factor of `w₁ s`, for a length-additive product with a simple reflection
`s`, is the rank-one factor at `s` times the regularizing factor of `w₁` for the Weyl pullback at
`z ∘ s⁻¹`. -/
theorem kpIntertwiningRegularizingFactor_mul_simpleReflection {w₁ : Equiv.Perm (Fin (m + 1))}
    {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val) {g₂ : σ.Extension}
    (h₂ : projection σ g₂ = permutation (m + 1) F (simpleReflection k k'))
    (hlen : permutationInversionCount (m + 1) (w₁ * simpleReflection k k') =
      permutationInversionCount (m + 1) w₁ +
        permutationInversionCount (m + 1) (simpleReflection k k'))
    (z : Fin (m + 1) → ℂˣ) :
    kpIntertwiningRegularizingFactor ϖ (w₁ * simpleReflection k k')
        (kpUnramifiedRootCharacters hϖ P H c hA hσ z) =
      kpInverseTateFactor ϖ (kpUnramifiedRootCharacters hϖ P H c hA hσ z k k') *
        kpIntertwiningRegularizingFactor ϖ w₁
          (kpUnramifiedRootCharacters hϖ (P.weylTwist h₂) H c hA hσ
            (z ∘ (simpleReflection k k').symm)) := by
  obtain ⟨hU, hD⟩ :=
    GeneralLinear.permutationInversions_mul_of_length_additive w₁ (simpleReflection k k') hlen
  unfold kpIntertwiningRegularizingFactor
  rw [hU, Finset.prod_union hD, permutationInversions_simpleReflection hk, Finset.prod_singleton,
    Finset.prod_map]
  congr 1
  refine Finset.prod_congr rfl fun ij _ => ?_
  rw [kpUnramifiedRootCharacters_weylTwist hϖ P H c hA hσ h₂]
  rfl

/-- If `s = (k k')` is a descent of `w₁ s`, then `z ∘ s⁻¹` lies in the chamber of the Weyl
pullback for `w₁` whenever `z` lies in the chamber of `P` for `w₁ s`. -/
theorem comp_symm_mem_kpUnramifiedConvergenceChamber {w₁ : Equiv.Perm (Fin (m + 1))}
    {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)
    (hdesc : (w₁ * simpleReflection k k') k' < (w₁ * simpleReflection k k') k) {g₂ : σ.Extension}
    (h₂ : projection σ g₂ = permutation (m + 1) F (simpleReflection k k'))
    {z : Fin (m + 1) → ℂˣ}
    (hz : z ∈ kpUnramifiedConvergenceChamber hϖ P H c hA hσ (w₁ * simpleReflection k k')) :
    z ∘ (simpleReflection k k').symm ∈
      kpUnramifiedConvergenceChamber hϖ (P.weylTwist h₂) H c hA hσ w₁ := by
  intro ij hij
  rw [kpUnramifiedRootCharacters_weylTwist hϖ P H c hA hσ h₂]
  obtain ⟨h1, h2⟩ := (GeneralLinear.mem_permutationInversions_iff _ _ _).mp hij
  have hss : (simpleReflection k k').symm = simpleReflection k k' := Equiv.symm_swap k k'
  have hss' : ∀ a, simpleReflection k k' (simpleReflection k k' a) = a := fun a =>
    Equiv.swap_apply_self k k' a
  have hne : ¬(ij.1 = k ∧ ij.2 = k') := by
    rintro ⟨e1, e2⟩
    rw [e1, e2] at h2
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, simpleReflection, Equiv.swap_apply_right,
      Equiv.swap_apply_left] at hdesc
    exact lt_asymm hdesc h2
  refine hz ((simpleReflection k k').symm ij.1, (simpleReflection k k').symm ij.2) ?_
  rw [GeneralLinear.mem_permutationInversions_iff, hss]
  refine ⟨GeneralLinear.PositiveSpherical.lt_of_simpleReflection_lt hk h1 hne, ?_⟩
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hss', hss']
  exact h2

/-- On the chamber the twisted datum satisfies the power root condition at the uniformizer. -/
theorem powerRootCondition_of_mem_kpUnramifiedConvergenceChamber {w : Equiv.Perm (Fin (m + 1))}
    {z : Fin (m + 1) → ℂˣ} (hz : z ∈ kpUnramifiedConvergenceChamber hϖ P H c hA hσ w) :
    (𝒯 P z).PowerRootCondition hn ϖ w :=
  (𝒯 P z).powerRootCondition_of_norm hn H c hA hσ fun i j hij hwij =>
    hz (i, j) ((GeneralLinear.mem_permutationInversions_iff _ _ _).mpr ⟨hij, hwij⟩)

end Chamber

/-! ### Laurent functions from unramified sections -/

section Sections

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

/-- The unramified twist `P_z` of a genuine inducing datum `P`. -/
local notation "𝒯" => KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The inverse of the unramified multiplier is a Laurent monomial. -/
theorem kpUnramifiedMultiplier_inv_eq (z : Fin (m + 1) → ℂˣ) (y : σ.Extension) :
    ((kpUnramifiedMultiplier hϖ z y : ℂ))⁻¹ =
      ∏ i, ((z i ^ (-GeneralLinear.Iwasawa.exponent hϖ (projection σ y) i) : ℂˣ) : ℂ) := by
  rw [← Units.val_inv_eq_inv_val, kpUnramifiedMultiplier, kpUnramifiedIwasawaMultiplier,
    ← Finset.prod_inv_distrib, Units.coe_prod]
  simp only [zpow_neg]

/-- The scalar value of an unramified section at a fixed point is a Laurent monomial times a
constant. -/
theorem isFiniteLaurentOn_unramifiedScalarValue (P : KPPrincipalSeriesCharacter σ D ε)
    (f : letI := D.topology; (P.principalSeries hn).obj) (y : σ.Extension)
    (S : Set (Fin (m + 1) → ℂˣ)) :
    IsFiniteLaurentOn S
      (fun z => (𝒯 P z).scalarValue hn (P.unramifiedSectionEquiv hϖ hn z f) y) :=
  ((IsFiniteLaurentOn.monomial (GeneralLinear.Iwasawa.exponent hϖ (projection σ y))).mul
    (IsFiniteLaurentOn.const (P.scalarValue hn f y))).congr fun z _ => by
      rw [P.unramifiedSectionEquiv_scalarValue hϖ hn z f y]
      simp only [kpUnramifiedMultiplier, kpUnramifiedIwasawaMultiplier, Units.coe_prod]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The inverse of the unramified multiplier at a permuted parameter is a finite Laurent
function. -/
theorem isFiniteLaurentOn_multiplier_inv_comp (π : Equiv.Perm (Fin (m + 1))) (y : σ.Extension)
    (S : Set (Fin (m + 1) → ℂˣ)) :
    IsFiniteLaurentOn S (fun z => ((kpUnramifiedMultiplier hϖ (z ∘ π) y : ℂ))⁻¹) :=
  (((IsFiniteLaurentOn.monomial (S := Set.univ)
    (fun i => -GeneralLinear.Iwasawa.exponent hϖ (projection σ y) i)).comp_perm π).mono
      fun _ _ => Set.mem_univ _).congr fun z _ =>
    (kpUnramifiedMultiplier_inv_eq hϖ (z ∘ π) y).symm

end Sections

/-! ### The induction on the length -/

section Induction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
  (μF : @Measure F (borel F)) (hF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)

/-- The unramified twist `P_z` of a genuine inducing datum `P`. -/
local notation "𝒯" => KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ

include hF in
/-- Kazhdan–Patterson, proof of Proposition I.2.3(b), pp. 63–65, and p. 66: the standard scalar
integral of the unramified section `S_z f` for the coordinate measure, multiplied by the product
of the reciprocal Euler factors of the roots inverted by `w`, is a finite Laurent function of `z`
on the convergence chamber. -/
theorem isFiniteLaurentOn_regularizedCoordinateIntegral :
    ∀ (N : ℕ) (w : Equiv.Perm (Fin (m + 1))), permutationInversionCount (m + 1) w = N →
      ∀ (P : KPPrincipalSeriesCharacter σ D ε) (g : σ.Extension)
        (hg : projection σ g = permutation (m + 1) F w)
        (f : letI := D.topology; (P.principalSeries hn).obj) (x : σ.Extension),
        IsFiniteLaurentOn (kpUnramifiedConvergenceChamber hϖ P H c hA hσ w)
          (fun z => kpIntertwiningRegularizingFactor ϖ w
              (kpUnramifiedRootCharacters hϖ P H c hA hσ z) *
            kpCoordinateIntegral D hn hg μF
              ((𝒯 P z).scalarValue hn (P.unramifiedSectionEquiv hϖ hn z f)) x) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro w hN P g hg f x
    let : TopologicalSpace σ.Extension := D.topology
    let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    have hπ : FML.ord F (ϖ : F) = 1 := ord_eq_one_of_isUniformizingElement hϖ
    by_cases hw : w = 1
    · subst hw
      refine (isFiniteLaurentOn_unramifiedScalarValue hϖ hn P f (g⁻¹ * x) _).congr fun z _ => ?_
      rw [kpIntertwiningRegularizingFactor, permutationInversions_one, Finset.prod_empty, one_mul,
        kpCoordinateIntegral_one]
    · obtain ⟨k, k', hk, hdesc⟩ := GeneralLinear.PositiveSpherical.exists_descent hw
      obtain ⟨w₁, rfl⟩ : ∃ w₁, w = w₁ * simpleReflection k k' :=
        ⟨w * simpleReflection k k', by
          rw [mul_assoc, GeneralLinear.PositiveSpherical.simpleReflection_mul_self, mul_one]⟩
      have h1 := GeneralLinear.permutationInversionCount_mul_simpleReflection hk hdesc
      rw [mul_assoc, GeneralLinear.PositiveSpherical.simpleReflection_mul_self, mul_one] at h1
      have hlt : permutationInversionCount (m + 1) w₁ < N := by omega
      have hlen : permutationInversionCount (m + 1) (w₁ * simpleReflection k k') =
          permutationInversionCount (m + 1) w₁ +
            permutationInversionCount (m + 1) (simpleReflection k k') := by
        rw [GeneralLinear.permutationInversionCount_simpleReflection hk]
        omega
      obtain ⟨g₂, h₂⟩ := projection_surjective σ (permutation (m + 1) F (simpleReflection k k'))
      obtain ⟨g₁, rfl⟩ : ∃ g₁, g = g₁ * g₂ := ⟨g * g₂⁻¹, by group⟩
      have h₁ : projection σ g₁ = permutation (m + 1) F w₁ := by
        have he : projection σ g₁ = projection σ (g₁ * g₂) * (projection σ g₂)⁻¹ := by
          rw [map_mul, mul_inv_cancel_right]
        rw [he, hg, h₂, map_mul, mul_inv_cancel_right]
      have hkk : (k, k') ∈ permutationInversions (m + 1) (w₁ * simpleReflection k k') :=
        (GeneralLinear.mem_permutationInversions_iff _ _ _).mpr ⟨lt_of_succ hk, hdesc⟩
      -- a common open subgroup fixing the unramified sections of `f`
      obtain ⟨K₁, hK₁⟩ := P.scalarValue_exists_openSubgroup hn f
      let K : OpenSubgroup σ.Extension := K₁ ⊓ kpIntegralOpenSubgroup σ D
      have hSK (z : Fin (m + 1) → ℂˣ) (y : σ.Extension) (k₀ : σ.Extension) (hk₀ : k₀ ∈ K) :
          (𝒯 P z).scalarValue hn (P.unramifiedSectionEquiv hϖ hn z f) (y * k₀) =
            (𝒯 P z).scalarValue hn (P.unramifiedSectionEquiv hϖ hn z f) y := by
        rw [P.unramifiedSectionEquiv_scalarValue hϖ hn z f,
          P.unramifiedSectionEquiv_scalarValue hϖ hn z f,
          kpUnramifiedMultiplier_mul_integral hϖ z y hk₀.2, hK₁ ⟨k₀, hk₀.1⟩ y]
      obtain ⟨X, e, hXe⟩ := (P.weylTwist h₂).exists_scalarValue_interpolation hn K
      -- the three Laurent factors
      have hA' (x' : σ.Extension) := isFiniteLaurentOn_multiplier_inv_comp hϖ
        (simpleReflection k k').symm x'
        (kpUnramifiedConvergenceChamber hϖ P H c hA hσ (w₁ * simpleReflection k k'))
      have hB (x' : σ.Extension) :
          IsFiniteLaurentOn
            (kpUnramifiedConvergenceChamber hϖ P H c hA hσ (w₁ * simpleReflection k k'))
            (fun z => kpInverseTateFactor ϖ (kpUnramifiedRootCharacters hϖ P H c hA hσ z k k') *
              (𝒯 P z).simpleScalar hn hk g₂ μF (P.unramifiedSectionEquiv hϖ hn z f) x') :=
        (KPPrincipalSeriesCharacter.isFiniteLaurentOn_simpleScalar hϖ hn H c hA hσ hk h₂ μF hF
          P f x').mono fun z hz => hz (k, k') hkk
      have hC (x' : σ.Extension) :
          IsFiniteLaurentOn
            (kpUnramifiedConvergenceChamber hϖ P H c hA hσ (w₁ * simpleReflection k k'))
            (fun z => kpIntertwiningRegularizingFactor ϖ w₁
                (kpUnramifiedRootCharacters hϖ (P.weylTwist h₂) H c hA hσ
                  (z ∘ (simpleReflection k k').symm)) *
              kpCoordinateIntegral D hn h₁ μF
                ((𝒯 (P.weylTwist h₂) (z ∘ (simpleReflection k k').symm)).scalarValue hn
                  ((P.weylTwist h₂).unramifiedSectionEquiv hϖ hn
                    (z ∘ (simpleReflection k k').symm) (e x'))) x) :=
        ((ih _ hlt w₁ rfl (P.weylTwist h₂) g₁ h₁ (e x') x).comp_perm
          (simpleReflection k k').symm).mono fun z hz =>
            comp_symm_mem_kpUnramifiedConvergenceChamber hϖ P H c hA hσ hk hdesc h₂ hz
      refine (IsFiniteLaurentOn.sum X fun x' _ => (hA' x').mul ((hB x').mul (hC x'))).congr
        fun z hz => ?_
      -- the identity on the chamber
      have hPz : (𝒯 P z).PowerRootCondition hn ϖ (w₁ * simpleReflection k k') :=
        powerRootCondition_of_mem_kpUnramifiedConvergenceChamber hϖ hn P H c hA hσ hz
      have hroot : rootValue F ((𝒯 P z).exponentCharacter hn ϖ) k k' < 1 := by
        rw [(𝒯 P z).rootValue_exponentCharacter_simple hn hk hπ]
        exact hPz k k' (lt_of_succ hk) hdesc
      obtain ⟨I₂, H₂⟩ := (𝒯 P z).exists_hasKPIntertwiningIntegral_simple hn hk h₂ μF hF hπ hroot
      obtain ⟨I₁, H₁⟩ := exists_hasKPIntertwiningIntegral_coordinate hn μF hF hπ _ w₁ rfl
        ((𝒯 P z).weylTwist h₂) g₁ h₁ ((𝒯 P z).powerRootCondition_weylTwist hn hk hdesc h₂ hPz)
      have HJ := hasKPIntertwiningIntegral_comp_succ hn (𝒯 P z) h₁ h₂ hg hlen μF hF
        (isKPIntertwiningHaarMeasure_kpInversionMeasure hn h₁ μF hF)
        (isKPIntertwiningHaarMeasure_kpInversionMeasure hn h₂ μF hF)
        (isKPIntertwiningHaarMeasure_kpInversionMeasure hn hg μF hF) I₂ I₁ H₂ H₁
      obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : σ.Extension → ℂ, Ψ = ((𝒯 P z).weylTwist h₂).scalarValue hn
          (I₂ (P.unramifiedSectionEquiv hϖ hn z f)) := ⟨_, rfl⟩
      have hCI : kpCoordinateIntegral D hn hg μF
          ((𝒯 P z).scalarValue hn (P.unramifiedSectionEquiv hϖ hn z f)) x =
          kpCoordinateIntegral D hn h₁ μF Ψ x := by
        have e1 := (HJ (P.unramifiedSectionEquiv hϖ hn z f) x).2
        rw [scalarValue_eqRec_comp hn, (H₁ (I₂ (P.unramifiedSectionEquiv hϖ hn z f)) x).2] at e1
        rw [hΨdef]
        exact e1.symm
      have hΨ (y : σ.Extension) :
          Ψ y = (𝒯 P z).simpleScalar hn hk g₂ μF (P.unramifiedSectionEquiv hϖ hn z f) y := by
        rw [hΨdef]
        exact (H₂ (P.unramifiedSectionEquiv hϖ hn z f) y).2.trans
          ((𝒯 P z).integral_kpInversionMeasure_simple hn hk h₂ μF
            (P.unramifiedSectionEquiv hϖ hn z f) y)
      have hΨK (y : σ.Extension) (k₀ : σ.Extension) (hk₀ : k₀ ∈ K) : Ψ (y * k₀) = Ψ y := by
        rw [hΨ, hΨ]
        unfold KPPrincipalSeriesCharacter.simpleScalar
        refine congrArg (fun φ : F → ℂ => ∫ ξ, φ ξ ∂μF) (funext fun ξ => ?_)
        rw [← mul_assoc]
        exact hSK z _ k₀ hk₀
      -- the intermediate vector of the Weyl pullback
      obtain ⟨v, hv⟩ := KPPrincipalSeriesCharacter.exists_scalarValue_eq_multiplier_mul hϖ hn
        (z ∘ (simpleReflection k k').symm) (P.weylTwist h₂) Ψ
        (fun u hu y => by
          rw [hΨdef]
          exact ((𝒯 P z).weylTwist h₂).scalarValue_unipotent_mul hn _ hu y)
        (fun a y => by
          obtain ⟨a, ha⟩ := a
          have hχ : ((((𝒯 P z).weylTwist h₂).character ⟨a, ha⟩ : ℂˣ) : ℂ) =
              ((P.weylTwist h₂).character ⟨a, ha⟩ : ℂ) *
                (kpUnramifiedTorusCharacter hϖ σ (z ∘ (simpleReflection k k').symm) a : ℂ) := by
            rw [← kpUnramifiedTorusCharacter_torusPermutationConj hϖ z h₂ a, ← Units.val_mul]
            rfl
          have h1 := ((𝒯 P z).weylTwist h₂).scalarValue_mul hn
            (I₂ (P.unramifiedSectionEquiv hϖ hn z f)) ⟨a, ha⟩ y
          rw [hχ] at h1
          rw [hΨdef]
          dsimp only at h1 ⊢
          rw [h1]
          ring)
        K (fun k₀ y => hΨK y k₀ k₀.property)
      have hcoef (y : σ.Extension) : (P.weylTwist h₂).scalarValue hn v y =
          ((kpUnramifiedMultiplier hϖ (z ∘ (simpleReflection k k').symm) y : ℂ))⁻¹ * Ψ y := by
        rw [← hv y, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul]
      have hfix : ∀ k₀ : K, ((P.weylTwist h₂).principalSeries hn).obj.representation k₀ v = v := by
        intro k₀
        apply (P.weylTwist h₂).scalarValue_injective hn
        funext y
        change (P.weylTwist h₂).scalarValue hn v (y * (k₀ : σ.Extension)) =
          (P.weylTwist h₂).scalarValue hn v y
        rw [hcoef, hcoef, hΨK y k₀ k₀.property,
          kpUnramifiedMultiplier_mul_integral hϖ _ y k₀.property.2]
      have hvX := hXe v hfix
      -- the intertwiner of the Weyl pullback at the permuted parameter
      have hz' : z ∘ (simpleReflection k k').symm ∈
          kpUnramifiedConvergenceChamber hϖ (P.weylTwist h₂) H c hA hσ w₁ :=
        comp_symm_mem_kpUnramifiedConvergenceChamber hϖ P H c hA hσ hk hdesc h₂ hz
      obtain ⟨I', HI'⟩ := exists_hasKPIntertwiningIntegral_coordinate hn μF hF hπ _ w₁ rfl
        (𝒯 (P.weylTwist h₂) (z ∘ (simpleReflection k k').symm)) g₁ h₁
        (powerRootCondition_of_mem_kpUnramifiedConvergenceChamber hϖ hn (P.weylTwist h₂) H c hA
          hσ hz')
      let L : ((P.weylTwist h₂).principalSeries hn).obj →ₗ[ℂ] ℂ :=
        (((𝒯 (P.weylTwist h₂) (z ∘ (simpleReflection k k').symm)).weylTwist h₁).scalarValueLinear
          hn x).comp (I'.toLinearMap.comp ((P.weylTwist h₂).unramifiedSectionEquiv hϖ hn
            (z ∘ (simpleReflection k k').symm)).toLinearMap)
      have hL (v' : ((P.weylTwist h₂).principalSeries hn).obj) :
          L v' = kpCoordinateIntegral D hn h₁ μF
            ((𝒯 (P.weylTwist h₂) (z ∘ (simpleReflection k k').symm)).scalarValue hn
              ((P.weylTwist h₂).unramifiedSectionEquiv hϖ hn
                (z ∘ (simpleReflection k k').symm) v')) x :=
        (HI' ((P.weylTwist h₂).unramifiedSectionEquiv hϖ hn
          (z ∘ (simpleReflection k k').symm) v') x).2
      have hΨv : Ψ = (𝒯 (P.weylTwist h₂) (z ∘ (simpleReflection k k').symm)).scalarValue hn
          ((P.weylTwist h₂).unramifiedSectionEquiv hϖ hn (z ∘ (simpleReflection k k').symm) v) := by
        funext y
        rw [(P.weylTwist h₂).unramifiedSectionEquiv_scalarValue hϖ hn
          (z ∘ (simpleReflection k k').symm) v y, hv y]
      have hsum : L v = ∑ x' ∈ X, (P.weylTwist h₂).scalarValue hn v x' * L (e x') := by
        conv_lhs => rw [hvX]
        rw [map_sum]
        simp only [map_smul, smul_eq_mul]
      rw [kpIntertwiningRegularizingFactor_mul_simpleReflection hϖ P H c hA hσ hk h₂ hlen z, hCI,
        hΨv, ← hL, hsum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ => ?_
      have e1 := hcoef x'
      rw [hΨ x'] at e1
      simp only [e1, hL (e x')]
      ring

end Induction

end Langlands.KazhdanPatterson
