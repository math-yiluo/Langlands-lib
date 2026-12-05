import Langlands.Covering.KazhdanPatterson.KPLaurentIntertwinerFamilies
import Langlands.Covering.KazhdanPatterson.KPIntertwiningCompositionProof
import Langlands.Covering.KazhdanPatterson.KPNormalizedWeylIntertwiningStatement
import Langlands.Covering.KazhdanPatterson.KPRootPowerWeyl
import Langlands.Group.GL.PermutationInversionComposition

/-! # Length-additive composition of pole-cleared genuine intertwiners -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (permutationInversions permutationInversionCount permutationOnPairs
  permutationInversions_mul_of_length_additive prod_permutationInversions_mul_of_length_additive)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open MeasureTheory

attribute [local instance] trivialCoefficientAction

universe u

/-! ### Transport of intertwiners along equalities of inducing data -/

section Transport

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

/-- Transport of an intertwiner from `A` to its Weyl pullback along an equality `A = A'` of
    inducing data. Kept as a separate definition, like
    `KPPrincipalSeriesIntertwiner.castTarget`. -/
def KPPrincipalSeriesIntertwiner.castWeyl {w : Equiv.Perm (Fin r)} {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation r F w) {A A' : KPPrincipalSeriesCharacter σ D ε}
    (e : A = A') (I : KPPrincipalSeriesIntertwiner hn A (A.weylTwist hg)) :
    KPPrincipalSeriesIntertwiner hn A' (A'.weylTwist hg) :=
  Eq.ndrec (motive := fun B => KPPrincipalSeriesIntertwiner hn B (B.weylTwist hg)) I e

theorem KPPrincipalSeriesIntertwiner.castWeyl_self {w : Equiv.Perm (Fin r)} {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation r F w) {A : KPPrincipalSeriesCharacter σ D ε}
    (e : A = A) (I : KPPrincipalSeriesIntertwiner hn A (A.weylTwist hg)) :
    KPPrincipalSeriesIntertwiner.castWeyl hn hg e I = I :=
  rfl

/-- The standard integral is transported along an equality of inducing data. -/
theorem HasKPIntertwiningIntegral.castWeyl {A A' : KPPrincipalSeriesCharacter σ D ε} (e : A = A')
    {w : Equiv.Perm (Fin r)} {g : σ.Extension}
    {hg : projection σ g = GeneralLinear.permutation r F w}
    {μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)}
    {I : KPPrincipalSeriesIntertwiner hn A (A.weylTwist hg)}
    (hI : HasKPIntertwiningIntegral hn A hg μ I) :
    HasKPIntertwiningIntegral hn A' hg μ (KPPrincipalSeriesIntertwiner.castWeyl hn hg e I) := by
  subst e
  exact hI

variable {w₁ w₂ : Equiv.Perm (Fin r)} {g₁ g₂ : σ.Extension}
  (h₁ : projection σ g₁ = GeneralLinear.permutation r F w₁)
  (h₂ : projection σ g₂ = GeneralLinear.permutation r F w₂)

/-- The composite in Proposition I.2.3(a), written with `Eq.ndrec` and one proof of the product
    relation, is the composite written with `KPPrincipalSeriesIntertwiner.castTarget` and any
    other proof. -/
theorem HasKPIntertwiningIntegral.castTarget_comp_of_eqNdrec (A : KPPrincipalSeriesCharacter σ D ε)
    (hg hg' : projection σ (g₁ * g₂) = GeneralLinear.permutation r F (w₁ * w₂))
    {μ : @Measure (kpIntertwiningSubgroup σ D hn (g₁ * g₂)) (kpIntertwiningBorel σ D hn (g₁ * g₂))}
    {I₂ : KPPrincipalSeriesIntertwiner hn A (A.weylTwist h₂)}
    {I₁ : KPPrincipalSeriesIntertwiner hn (A.weylTwist h₂) ((A.weylTwist h₂).weylTwist h₁)}
    (h : HasKPIntertwiningIntegral hn A hg μ
      ((Eq.ndrec (motive := KPPrincipalSeriesIntertwiner hn (A.weylTwist h₂)) I₁
        (A.weylTwist_mul h₁ h₂ hg)).comp I₂)) :
    HasKPIntertwiningIntegral hn A hg' μ
      ((KPPrincipalSeriesIntertwiner.castTarget hn (A.weylTwist_mul h₁ h₂ hg') I₁).comp I₂) := by
  obtain rfl : hg = hg' := rfl
  exact h

variable (h₁₂ : projection σ (g₁ * g₂) = GeneralLinear.permutation r F (w₁ * w₂))

/-- Kazhdan–Patterson, Proposition I.2.3(a), with the left factor transported by
    `KPPrincipalSeriesIntertwiner.castTarget`. -/
theorem HasKPIntertwiningIntegral.castTarget_comp (A : KPPrincipalSeriesCharacter σ D ε)
    (hlen : permutationInversionCount r (w₁ * w₂) =
      permutationInversionCount r w₁ + permutationInversionCount r w₂)
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    {μ₁ : @Measure (kpIntertwiningSubgroup σ D hn g₁) (kpIntertwiningBorel σ D hn g₁)}
    {μ₂ : @Measure (kpIntertwiningSubgroup σ D hn g₂) (kpIntertwiningBorel σ D hn g₂)}
    {μ₁₂ : @Measure (kpIntertwiningSubgroup σ D hn (g₁ * g₂)) (kpIntertwiningBorel σ D hn (g₁ * g₂))}
    (hμ₁ : IsKPIntertwiningHaarMeasure σ D hn μF w₁ g₁ μ₁)
    (hμ₂ : IsKPIntertwiningHaarMeasure σ D hn μF w₂ g₂ μ₂)
    (hμ₁₂ : IsKPIntertwiningHaarMeasure σ D hn μF (w₁ * w₂) (g₁ * g₂) μ₁₂)
    {I₂ : KPPrincipalSeriesIntertwiner hn A (A.weylTwist h₂)}
    {I₁ : KPPrincipalSeriesIntertwiner hn (A.weylTwist h₂) ((A.weylTwist h₂).weylTwist h₁)}
    (hI₂ : HasKPIntertwiningIntegral hn A h₂ μ₂ I₂)
    (hI₁ : HasKPIntertwiningIntegral hn (A.weylTwist h₂) h₁ μ₁ I₁) :
    HasKPIntertwiningIntegral hn A h₁₂ μ₁₂
      ((KPPrincipalSeriesIntertwiner.castTarget hn (A.weylTwist_mul h₁ h₂ h₁₂) I₁).comp I₂) :=
  HasKPIntertwiningIntegral.castTarget_comp_of_eqNdrec hn h₁ h₂ A _ h₁₂
    (kpIntertwiningComposition F r n σ D hn ε A w₁ w₂ g₁ g₂ h₁ h₂ hlen μF hμF μ₁ μ₂ μ₁₂ hμ₁ hμ₂
      hμ₁₂ I₂ I₁ hI₂ hI₁)

/-- A composite through an intermediate datum equal to the `g₂`-pullback, with scalar factors,
    is the scalar multiple of the composite through the pullback itself. -/
theorem castTarget_smul_comp_castTarget_smul {X Y : KPPrincipalSeriesCharacter σ D ε}
    (eT : X.weylTwist h₂ = Y) (e : Y.weylTwist h₁ = X.weylTwist h₁₂) (a b : ℂ)
    (I₁ : KPPrincipalSeriesIntertwiner hn Y (Y.weylTwist h₁))
    (I₂ : KPPrincipalSeriesIntertwiner hn X (X.weylTwist h₂)) :
    KPPrincipalSeriesIntertwiner.castTarget hn e
        ((a • I₁).comp (KPPrincipalSeriesIntertwiner.castTarget hn eT (b • I₂))) =
      (a * b) • (KPPrincipalSeriesIntertwiner.castTarget hn (X.weylTwist_mul h₁ h₂ h₁₂)
        (KPPrincipalSeriesIntertwiner.castWeyl hn h₁ eT.symm I₁)).comp I₂ := by
  subst eT
  obtain rfl : e = X.weylTwist_mul h₁ h₂ h₁₂ := rfl
  rw [KPPrincipalSeriesIntertwiner.castWeyl_self, KPPrincipalSeriesIntertwiner.castTarget_self,
    KPPrincipalSeriesIntertwiner.castTarget_comp, KPPrincipalSeriesIntertwiner.castTarget_smul]
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  simp only [Representation.IntertwiningMap.coe_toLinearMap, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.smul_apply, map_smul, smul_smul, mul_comm b a]

/-- Specialization of a composite of families at a point where the source data become the
    original data. -/
theorem eqNdrec_castTarget_comp_castTarget {P X Y : KPPrincipalSeriesCharacter σ D ε}
    (eX : X = P) (eY : Y = P.weylTwist h₂) (eT : X.weylTwist h₂ = Y)
    (e : Y.weylTwist h₁ = X.weylTwist h₁₂)
    (r₁ : KPPrincipalSeriesIntertwiner hn Y (Y.weylTwist h₁))
    (r₂ : KPPrincipalSeriesIntertwiner hn X (X.weylTwist h₂))
    (m : KPPrincipalSeriesIntertwiner hn X (X.weylTwist h₁₂))
    (hm : m = KPPrincipalSeriesIntertwiner.castTarget hn e
      (r₁.comp (KPPrincipalSeriesIntertwiner.castTarget hn eT r₂))) :
    Eq.ndrec (motive := fun B => KPPrincipalSeriesIntertwiner hn B (B.weylTwist h₁₂)) m eX =
      (Eq.ndrec (motive := KPPrincipalSeriesIntertwiner hn (P.weylTwist h₂))
          (Eq.ndrec (motive := fun B => KPPrincipalSeriesIntertwiner hn B (B.weylTwist h₁)) r₁ eY)
          (P.weylTwist_mul h₁ h₂ h₁₂)).comp
        (Eq.ndrec (motive := fun B => KPPrincipalSeriesIntertwiner hn B (B.weylTwist h₂)) r₂ eX) := by
  subst m
  subst X
  subst Y
  obtain rfl : e = P.weylTwist_mul h₁ h₂ h₁₂ := rfl
  simp only
  rw [KPPrincipalSeriesIntertwiner.castTarget_comp, KPPrincipalSeriesIntertwiner.castTarget_self,
    KPPrincipalSeriesIntertwiner.castTarget_eq_eqNdrec]

end Transport

/-! ### Root characters, chambers and regularizing factors of a length-additive product -/

section Chambers

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  (hn : (n : F) ≠ 0) (P : KPPrincipalSeriesCharacter σ D ε)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

/-- The twisted root characters of the Weyl pullback at the permuted parameters are those of the
    original datum at the permuted roots. -/
theorem kpUnramifiedRootCharacters_weylTwist_apply {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation (s + 1) F w) (z : Fin (s + 1) → ℂˣ)
    (i j : Fin (s + 1)) :
    kpUnramifiedRootCharacters hϖ (P.weylTwist hg) H c hA hσ (fun k => z (w.symm k)) i j =
      kpUnramifiedRootCharacters hϖ P H c hA hσ z (w.symm i) (w.symm j) := by
  unfold kpUnramifiedRootCharacters
  beta_reduce
  rw [← P.unramifiedTwist_weylTwist hϖ z hg, KPPrincipalSeriesCharacter.centralCharacter_weylTwist,
    kpRootPowerCharacter_weylTwist]

variable {w₁ w₂ : Equiv.Perm (Fin (s + 1))}
  (hlen : permutationInversionCount (s + 1) (w₁ * w₂) =
    permutationInversionCount (s + 1) w₁ + permutationInversionCount (s + 1) w₂)

include hlen in
/-- The convergence chamber of a length-additive product lies in that of its right factor. -/
theorem mem_kpUnramifiedConvergenceChamber_right {z : Fin (s + 1) → ℂˣ}
    (hz : z ∈ kpUnramifiedConvergenceChamber hϖ P H c hA hσ (w₁ * w₂)) :
    z ∈ kpUnramifiedConvergenceChamber hϖ P H c hA hσ w₂ := by
  simp only [kpUnramifiedConvergenceChamber, Set.mem_ofPred_eq] at hz ⊢
  intro ij hij
  apply hz
  rw [(permutationInversions_mul_of_length_additive w₁ w₂ hlen).1]
  exact Finset.mem_union_left _ hij

include hlen in
/-- The convergence chamber of a length-additive product, transported by the right factor, lies
    in the chamber of the left factor for the Weyl pullback. -/
theorem mem_kpUnramifiedConvergenceChamber_left {g₂ : σ.Extension}
    (h₂ : projection σ g₂ = GeneralLinear.permutation (s + 1) F w₂) {z : Fin (s + 1) → ℂˣ}
    (hz : z ∈ kpUnramifiedConvergenceChamber hϖ P H c hA hσ (w₁ * w₂)) :
    (fun i => z (w₂.symm i)) ∈ kpUnramifiedConvergenceChamber hϖ (P.weylTwist h₂) H c hA hσ w₁ := by
  simp only [kpUnramifiedConvergenceChamber, Set.mem_ofPred_eq] at hz ⊢
  intro ij hij
  rw [kpUnramifiedRootCharacters_weylTwist_apply hϖ P H c hA hσ h₂]
  exact hz (permutationOnPairs w₂.symm ij) (by
    rw [(permutationInversions_mul_of_length_additive w₁ w₂ hlen).1]
    exact Finset.mem_union_right _ (Finset.mem_map_of_mem _ hij))

include hlen in
/-- The regularizing factor of a length-additive product is the product of those of its
    factors, the left one for the Weyl pullback at the transported parameters. -/
theorem kpIntertwiningRegularizingFactor_mul {g₂ : σ.Extension}
    (h₂ : projection σ g₂ = GeneralLinear.permutation (s + 1) F w₂) (z : Fin (s + 1) → ℂˣ) :
    kpIntertwiningRegularizingFactor ϖ (w₁ * w₂) (kpUnramifiedRootCharacters hϖ P H c hA hσ z) =
      kpIntertwiningRegularizingFactor ϖ w₂ (kpUnramifiedRootCharacters hϖ P H c hA hσ z) *
        kpIntertwiningRegularizingFactor ϖ w₁
          (kpUnramifiedRootCharacters hϖ (P.weylTwist h₂) H c hA hσ (fun i => z (w₂.symm i))) := by
  unfold kpIntertwiningRegularizingFactor
  rw [prod_permutationInversions_mul_of_length_additive w₁ w₂ hlen]
  congr 1
  refine Finset.prod_congr rfl fun ij _ => ?_
  rw [kpUnramifiedRootCharacters_weylTwist_apply hϖ P H c hA hσ h₂]
  rfl

end Chambers

/-! ### Composition of regularized families -/

section Families

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  (hn : (n : F) ≠ 0) (P : KPPrincipalSeriesCharacter σ D ε)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

/-- A regularized family is a Laurent family. -/
theorem IsKPRegularizedIntegralFamily.isKPLaurentIntertwinerFamily
    {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    {hg : projection σ g = GeneralLinear.permutation (s + 1) F w}
    {μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)}
    {R : KPUnramifiedIntertwinerFamily hϖ hn P hg}
    (hR : IsKPRegularizedIntegralFamily hϖ hn P hg H c hA hσ μ R) :
    IsKPLaurentIntertwinerFamily hϖ hn P
      (fun z => (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).weylTwist hg) R :=
  hR.1

variable {w₁ w₂ : Equiv.Perm (Fin (s + 1))} {g₁ g₂ : σ.Extension}
  (h₁ : projection σ g₁ = GeneralLinear.permutation (s + 1) F w₁)
  (h₂ : projection σ g₂ = GeneralLinear.permutation (s + 1) F w₂)
  (h₁₂ : projection σ (g₁ * g₂) = GeneralLinear.permutation (s + 1) F (w₁ * w₂))

/-- The target of the left family at the transported parameters is the target of the
    product family. -/
theorem KPPrincipalSeriesCharacter.unramifiedTwist_weylTwist_weylTwist (z : Fin (s + 1) → ℂˣ) :
    (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ (P.weylTwist h₂)
        (fun i => z (w₂.symm i))).weylTwist h₁ =
      (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).weylTwist h₁₂ := by
  rw [← P.unramifiedTwist_weylTwist hϖ z h₂, KPPrincipalSeriesCharacter.weylTwist_mul]

/-- The composite of two families along the Weyl pullback `P ↦ P^{g₂}`: at parameters `z` it
    is the left family at `i ↦ z (w₂⁻¹ i)` after the right family at `z`. -/
def kpUnramifiedIntertwinerFamilyComp (R₁ : KPUnramifiedIntertwinerFamily hϖ hn (P.weylTwist h₂) h₁)
    (R₂ : KPUnramifiedIntertwinerFamily hϖ hn P h₂) : KPUnramifiedIntertwinerFamily hϖ hn P h₁₂ :=
  fun z => KPPrincipalSeriesIntertwiner.castTarget hn
    (P.unramifiedTwist_weylTwist_weylTwist hϖ h₁ h₂ h₁₂ z)
    ((R₁ (fun i => z (w₂.symm i))).comp
      (KPPrincipalSeriesIntertwiner.castTarget hn (P.unramifiedTwist_weylTwist hϖ z h₂) (R₂ z)))

/-- The composite of two Laurent families is a Laurent family. -/
theorem isKPLaurentIntertwinerFamily_kpUnramifiedIntertwinerFamilyComp
    {R₁ : KPUnramifiedIntertwinerFamily hϖ hn (P.weylTwist h₂) h₁}
    {R₂ : KPUnramifiedIntertwinerFamily hϖ hn P h₂}
    (hR₁ : IsKPLaurentIntertwinerFamily hϖ hn (P.weylTwist h₂)
      (fun z => (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ (P.weylTwist h₂)
        z).weylTwist h₁) R₁)
    (hR₂ : IsKPLaurentIntertwinerFamily hϖ hn P
      (fun z => (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).weylTwist h₂) R₂) :
    IsKPLaurentIntertwinerFamily hϖ hn P
      (fun z => (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).weylTwist h₁₂)
      (kpUnramifiedIntertwinerFamilyComp hϖ hn P h₁ h₂ h₁₂ R₁ R₂) :=
  (hR₁.comp hϖ hn w₂.symm (fun z => P.unramifiedTwist_weylTwist hϖ z h₂) hR₂).castTarget hϖ hn
    (fun z => P.unramifiedTwist_weylTwist_weylTwist hϖ h₁ h₂ h₁₂ z)

/-- The value of a family at parameters equal to `1`, transported back to the original data, is
    its value at the original data. -/
theorem eqRec_apply_eq_kpUnramifiedIntertwinerAtOne {Q : KPPrincipalSeriesCharacter σ D ε}
    {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    {hg : projection σ g = GeneralLinear.permutation (s + 1) F w}
    (R : KPUnramifiedIntertwinerFamily hϖ hn Q hg) {y : Fin (s + 1) → ℂˣ} (hy : y = 1)
    (e : KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ Q y = Q) :
    Eq.ndrec (motive := fun B => KPPrincipalSeriesIntertwiner hn B (B.weylTwist hg)) (R y) e =
      kpUnramifiedIntertwinerAtOne hϖ hn Q hg R := by
  subst hy
  rfl

/-- At the original data, the composite family is the composite of the two families at their
    original data. -/
theorem kpUnramifiedIntertwinerAtOne_kpUnramifiedIntertwinerFamilyComp
    (R₁ : KPUnramifiedIntertwinerFamily hϖ hn (P.weylTwist h₂) h₁)
    (R₂ : KPUnramifiedIntertwinerFamily hϖ hn P h₂) :
    kpUnramifiedIntertwinerAtOne hϖ hn P h₁₂
        (kpUnramifiedIntertwinerFamilyComp hϖ hn P h₁ h₂ h₁₂ R₁ R₂) =
      (Eq.ndrec (motive := KPPrincipalSeriesIntertwiner hn (P.weylTwist h₂))
        (kpUnramifiedIntertwinerAtOne hϖ hn (P.weylTwist h₂) h₁ R₁)
        (P.weylTwist_mul h₁ h₂ h₁₂)).comp (kpUnramifiedIntertwinerAtOne hϖ hn P h₂ R₂) := by
  have hy : (fun i => (1 : Fin (s + 1) → ℂˣ) (w₂.symm i)) = 1 := funext fun _ => rfl
  have eY : KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ (P.weylTwist h₂)
      (fun i => (1 : Fin (s + 1) → ℂˣ) (w₂.symm i)) = P.weylTwist h₂ := by
    rw [hy]
    exact (P.weylTwist h₂).unramifiedTwist_one hϖ
  rw [← eqRec_apply_eq_kpUnramifiedIntertwinerAtOne hϖ hn R₁ hy eY]
  unfold kpUnramifiedIntertwinerAtOne
  apply eqNdrec_castTarget_comp_castTarget hn h₁ h₂ h₁₂
  case hm => exact rfl

/-- Kazhdan–Patterson, Proposition I.2.3(a) for the pole-cleared families: when the lengths add,
    the regularized family of the product is the composite of the regularized families of the
    factors, at every unramified parameter. -/
theorem IsKPRegularizedIntegralFamily.comp_of_length_add
    (hlen : permutationInversionCount (s + 1) (w₁ * w₂) =
      permutationInversionCount (s + 1) w₁ + permutationInversionCount (s + 1) w₂)
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    {μ₁ : @Measure (kpIntertwiningSubgroup σ D hn g₁) (kpIntertwiningBorel σ D hn g₁)}
    {μ₂ : @Measure (kpIntertwiningSubgroup σ D hn g₂) (kpIntertwiningBorel σ D hn g₂)}
    {μ₁₂ : @Measure (kpIntertwiningSubgroup σ D hn (g₁ * g₂)) (kpIntertwiningBorel σ D hn (g₁ * g₂))}
    (hμ₁ : IsKPIntertwiningHaarMeasure σ D hn μF w₁ g₁ μ₁)
    (hμ₂ : IsKPIntertwiningHaarMeasure σ D hn μF w₂ g₂ μ₂)
    (hμ₁₂ : IsKPIntertwiningHaarMeasure σ D hn μF (w₁ * w₂) (g₁ * g₂) μ₁₂)
    {R₁ : KPUnramifiedIntertwinerFamily hϖ hn (P.weylTwist h₂) h₁}
    {R₂ : KPUnramifiedIntertwinerFamily hϖ hn P h₂}
    {R₁₂ : KPUnramifiedIntertwinerFamily hϖ hn P h₁₂}
    (hR₁ : IsKPRegularizedIntegralFamily hϖ hn (P.weylTwist h₂) h₁ H c hA hσ μ₁ R₁)
    (hR₂ : IsKPRegularizedIntegralFamily hϖ hn P h₂ H c hA hσ μ₂ R₂)
    (hR₁₂ : IsKPRegularizedIntegralFamily hϖ hn P h₁₂ H c hA hσ μ₁₂ R₁₂) :
    R₁₂ = kpUnramifiedIntertwinerFamilyComp hϖ hn P h₁ h₂ h₁₂ R₁ R₂ := by
  let : TopologicalSpace σ.Extension := D.topology
  have hn₀ : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  refine (hR₁₂.isKPLaurentIntertwinerFamily hϖ hn P H c hA hσ).eq_of_eqOn hϖ hn
    (isKPLaurentIntertwinerFamily_kpUnramifiedIntertwinerFamilyComp hϖ hn P h₁ h₂ h₁₂
      (hR₁.isKPLaurentIntertwinerFamily hϖ hn _ H c hA hσ)
      (hR₂.isKPLaurentIntertwinerFamily hϖ hn P H c hA hσ))
    (isOpen_kpUnramifiedConvergenceChamber hϖ P H c hA hσ (w₁ * w₂))
    (kpUnramifiedConvergenceChamber_nonempty hϖ P H c hA hσ (w₁ * w₂) hn₀) ?_
  intro z hz
  obtain ⟨I₂, hI₂, hR₂z⟩ := hR₂.2 z (mem_kpUnramifiedConvergenceChamber_right hϖ P H c hA hσ hlen hz)
  obtain ⟨I₁, hI₁, hR₁z⟩ :=
    hR₁.2 _ (mem_kpUnramifiedConvergenceChamber_left hϖ P H c hA hσ hlen h₂ hz)
  obtain ⟨I₁₂, hI₁₂, hR₁₂z⟩ := hR₁₂.2 z hz
  have hI₁' := hI₁.castWeyl hn (P.unramifiedTwist_weylTwist hϖ z h₂).symm
  have hcomp := HasKPIntertwiningIntegral.castTarget_comp hn h₁ h₂ h₁₂
    (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z) hlen
    μF hμF hμ₁ hμ₂ hμ₁₂ hI₂ hI₁'
  rw [hR₁₂z, HasKPIntertwiningIntegral.unique hn hI₁₂ hcomp,
    kpIntertwiningRegularizingFactor_mul hϖ P H c hA hσ hlen h₂ z]
  unfold kpUnramifiedIntertwinerFamilyComp
  rw [hR₁z, hR₂z, castTarget_smul_comp_castTarget_smul hn h₁ h₂ h₁₂, mul_comm]

/-- Kazhdan–Patterson, Proposition I.2.3(a) for the pole-cleared operators at the original data:
    when the lengths add, the pole-cleared operator of the product is the composite of the
    pole-cleared operators of the factors. No normalizing denominators are needed. -/
theorem IsKPRegularizedIntertwinerAt.comp_of_length_add
    (hlen : permutationInversionCount (s + 1) (w₁ * w₂) =
      permutationInversionCount (s + 1) w₁ + permutationInversionCount (s + 1) w₂)
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    {μ₁ : @Measure (kpIntertwiningSubgroup σ D hn g₁) (kpIntertwiningBorel σ D hn g₁)}
    {μ₂ : @Measure (kpIntertwiningSubgroup σ D hn g₂) (kpIntertwiningBorel σ D hn g₂)}
    {μ₁₂ : @Measure (kpIntertwiningSubgroup σ D hn (g₁ * g₂)) (kpIntertwiningBorel σ D hn (g₁ * g₂))}
    (hμ₁ : IsKPIntertwiningHaarMeasure σ D hn μF w₁ g₁ μ₁)
    (hμ₂ : IsKPIntertwiningHaarMeasure σ D hn μF w₂ g₂ μ₂)
    (hμ₁₂ : IsKPIntertwiningHaarMeasure σ D hn μF (w₁ * w₂) (g₁ * g₂) μ₁₂)
    {J₂ : KPPrincipalSeriesIntertwiner hn P (P.weylTwist h₂)}
    {J₁ : KPPrincipalSeriesIntertwiner hn (P.weylTwist h₂) ((P.weylTwist h₂).weylTwist h₁)}
    {J₁₂ : KPPrincipalSeriesIntertwiner hn P (P.weylTwist h₁₂)}
    (hJ₂ : IsKPRegularizedIntertwinerAt hϖ hn P H c hA hσ h₂ μ₂ J₂)
    (hJ₁ : IsKPRegularizedIntertwinerAt hϖ hn (P.weylTwist h₂) H c hA hσ h₁ μ₁ J₁)
    (hJ₁₂ : IsKPRegularizedIntertwinerAt hϖ hn P H c hA hσ h₁₂ μ₁₂ J₁₂) :
    J₁₂ = (Eq.ndrec (motive := KPPrincipalSeriesIntertwiner hn (P.weylTwist h₂)) J₁
      (P.weylTwist_mul h₁ h₂ h₁₂)).comp J₂ := by
  obtain ⟨R₂, hR₂, rfl⟩ := hJ₂
  obtain ⟨R₁, hR₁, rfl⟩ := hJ₁
  obtain ⟨R₁₂, hR₁₂, rfl⟩ := hJ₁₂
  rw [IsKPRegularizedIntegralFamily.comp_of_length_add hϖ hn P H c hA hσ h₁ h₂ h₁₂ hlen μF hμF
    hμ₁ hμ₂ hμ₁₂ hR₁ hR₂ hR₁₂]
  exact kpUnramifiedIntertwinerAtOne_kpUnramifiedIntertwinerFamilyComp hϖ hn P h₁ h₂ h₁₂ R₁ R₂

end Families

end Langlands.KazhdanPatterson
