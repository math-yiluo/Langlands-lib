import Langlands.Global.AdelicIwasawaLeviWeightIntegral
import Langlands.Global.AdelicRelativeTruncationGammaTermUnfolding
import Langlands.Global.AdelicParabolicQuotientSiegelBound
import Langlands.Global.AdelicIntertwiningStabilizer

/-! # Integrals over `R(F) \ G(𝔸)` in the Iwasawa coordinates of a larger parabolic subgroup

Let `R ⊆ Q` be standard parabolic subgroups of a standard parabolic family, `Q = M_Q U_Q`. The
module specializes the integration formula of
`Langlands.Global.AdelicIwasawaLeviWeightIntegral` to the discrete subgroup `Γ = R(F)` of `G(𝔸)`,
with Levi part `Γ_M = M_Q(F) ∩ R(F)` and unipotent part `U_Q(F)`
(`StandardParabolicFamily.integrable_and_integral_quotient_of_levi_weight`): the group-theoretic
hypotheses of that formula follow from the rational Levi decomposition `Q(F) = U_Q(F) M_Q(F)`
and from `U_Q(F) ⊆ R(F) ⊆ Q(F)`.

The factorization of `I_Q` through the Levi integral (Lapid 2011, §7, p.324) uses this form to
integrate the `R`-term of `I_Q` over `R(F) \ G(𝔸)` in the Iwasawa coordinates of `Q`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints AdelicGroupPoints.ParabolicIwasawaMeasure
  PositiveRealTorus EisensteinConstantTerm

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) {Q R : StandardIndex F G fam.i fam.ν}

local notation "Pts" => AdelicGroupPoints F G
local notation "rad" => SubgroupFunctor.range (fam.iU Q ≫ fam.p Q)
local notation "N" => AdelicSubgroupPoints.adelicPoints F G rad

local instance : IsClosedImmersion (fam.p Q).hom.hom.left := fam.isClosedImmersion_p Q
local instance : IsIso (subgroupMultiplication (fam.l Q) (fam.iU Q)) :=
  Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication
    (⟨⟨fam.T, fam.i, fam.ν, Q.val, fam.f Q⟩, fam.isCompatible Q⟩ :
      ParabolicRootPresentation (fam.p Q) (fam.l Q) (fam.a Q)) fam.connectedReductive
    (fam.isUnipotentRadical Q)
local instance leviWeightRadicalClosed : IsClosed (N : Set Pts) :=
  AdelicSubgroupPoints.isClosed_adelicPoints_range F G (fam.iU Q ≫ fam.p Q)

/-- **Integration over `R(F) \ G(𝔸)` of a function that splits in the Iwasawa coordinates of
`Q ⊇ R`.** Let `R ⊆ Q` be standard parabolic subgroups, `μ_M` a Haar measure on `M_Q(𝔸)`
compatible with the Haar measure of `G(𝔸)` for the Iwasawa decomposition of `Q`, `Γ = R(F)` and
`Γ_M` the subgroup of the points of `M_Q(F)` whose image in `G(𝔸)` lies in `R(F)`. Let
`a : A → M_Q` be a central split torus of `M_Q` with `M_Q(𝔸) = A(𝔸)^+ × M_Q(𝔸)¹`, `f` an additive
homeomorphism of `A(𝔸)^+` onto `ℝ^n`, and `Y : M_Q(𝔸) → ℝ^n` a measurable function, left
invariant under `Γ_M`, with `Y(n b) = f(b)` for `n ∈ M_Q(𝔸)¹`. Let `Φ` be a measurable function
on `G(𝔸)`, left invariant under `R(F)` and under `U_Q(𝔸)`, such that
`δ_Q(m)⁻¹ Φ(m k) = Θ(Y(m)) G₀(k, m)` for `m ∈ M_Q(𝔸)`, `k ∈ K`, where `Θ` is measurable and
integrable on `ℝ^n` and `G₀` is jointly measurable, left invariant under `Γ_M` in `m`, with
`G₀(k, n b) = G₀(k, n)`. If `β(Y(m)) G₀(k, m)` is integrable on `K × Γ_M \ M_Q(𝔸)` for a
measurable weight `β` with `∫ β = 1`, then `Φ` is integrable on `R(F) \ G(𝔸)` for the quotient of
the Haar measure, and
`∫_{R(F) \ G(𝔸)} Φ = (∫ Θ) · ∫_{K × Γ_M \ M_Q(𝔸)} β(Y(m)) G₀(k, m)`. -/
theorem integrable_and_integral_quotient_of_levi_weight (hRQ : R ≤ Q)
    {K : Subgroup Pts} (hKc : IsCompact (K : Set Pts))
    (μM : Measure (AdelicGroupPoints F (fam.M Q))) [μM.IsHaarMeasure]
    (hμM : IsIwasawaCompatibleMeasure K hKc (fam.p Q) (fam.iU Q) (fam.l Q) μM)
    (Γ : Subgroup Pts) (hΓd : IsDiscrete (Γ : Set Pts))
    (hΓ : ∀ g, g ∈ Γ ↔ g ∈ rationalImage F (fam.p R))
    (ΓM : Subgroup (AdelicGroupPoints F (fam.M Q)))
    (hΓM : IsDiscrete (ΓM : Set (AdelicGroupPoints F (fam.M Q))))
    (hΓMr : ΓM ≤ rationalSubgroup F (fam.M Q))
    (hΓM₁ : ∀ m ∈ ΓM, map F (fam.M Q) G (fam.l Q ≫ fam.p Q) m ∈ rationalImage F (fam.p R))
    (hΓM₂ : ∀ m ∈ rationalSubgroup F (fam.M Q),
      map F (fam.M Q) G (fam.l Q ≫ fam.p Q) m ∈ rationalImage F (fam.p R) → m ∈ ΓM)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} (a : A.toGrp ⟶ fam.M Q)
    (hi : Function.Injective (characterRestrict a)) [(characterRestrict a).range.FiniteIndex]
    (I : Type) [Fintype I] (eA : A.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
    (hc : IsCentral a) {n : ℕ}
    (f : intrinsicSubgroup F A ≃ₜ (Fin n → ℝ)) (hf : ∀ b b', f (b * b') = f b + f b')
    {Y : AdelicGroupPoints F (fam.M Q) → Fin n → ℝ} (hYm : Measurable Y)
    (hYΓ : ∀ g₀ ∈ ΓM, ∀ m, Y (g₀ * m) = Y m)
    (hY : ∀ (n₁ : normOneSubgroup F (fam.M Q)) (b : intrinsicSubgroup F A),
      Y ((n₁ : AdelicGroupPoints F (fam.M Q)) * positivePointMap F (fam.M Q) A a b) = f b)
    {G₀ : K → AdelicGroupPoints F (fam.M Q) → ℂ}
    (hGm : Measurable fun z : K × AdelicGroupPoints F (fam.M Q) => G₀ z.1 z.2)
    (hGΓ : ∀ k, ∀ g₀ ∈ ΓM, ∀ m, G₀ k (g₀ * m) = G₀ k m)
    (hGA : ∀ k (n₁ : normOneSubgroup F (fam.M Q)) (b : intrinsicSubgroup F A),
      G₀ k ((n₁ : AdelicGroupPoints F (fam.M Q)) * positivePointMap F (fam.M Q) A a b) =
        G₀ k (n₁ : AdelicGroupPoints F (fam.M Q)))
    {β Θ : (Fin n → ℝ) → ℂ} (hβm : Measurable β) (hβ1 : ∫ y, β y = 1)
    (hβ : Integrable (fun z : K × LeftCosetSpace ΓM => β (Y z.2.out) * G₀ z.1 z.2.out)
      (Measure.prod (compactHaarProbability F G K hKc)
        (LeftCosetSpace.discreteQuotientMeasure ΓM hΓM μM)))
    (hΘm : Measurable Θ) (hΘ : Integrable Θ)
    {Φ : Pts → ℂ} (hΦm : Measurable Φ) (hΦΓ : ∀ d ∈ Γ, ∀ g, Φ (d * g) = Φ g)
    (hΦN : ∀ (u : N) (g : Pts), Φ (u.val * g) = Φ g)
    (hsplit : ∀ (k : K) (m : AdelicGroupPoints F (fam.M Q)),
      (inverseModulus (fam.l Q) m : ℂ) *
        Φ (map F (fam.M Q) G (fam.l Q ≫ fam.p Q) m * k.val) = Θ (Y m) * G₀ k m) :
    Integrable (fun q : LeftCosetSpace Γ => Φ q.out)
        (LeftCosetSpace.discreteQuotientMeasure Γ hΓd (Measure.haar : Measure Pts)) ∧
      ∫ q : LeftCosetSpace Γ, Φ q.out
          ∂(LeftCosetSpace.discreteQuotientMeasure Γ hΓd (Measure.haar : Measure Pts)) =
        (∫ y, Θ y) * ∫ z : K × LeftCosetSpace ΓM, β (Y z.2.out) * G₀ z.1 z.2.out
          ∂(Measure.prod (compactHaarProbability F G K hKc)
            (LeftCosetSpace.discreteQuotientMeasure ΓM hΓM μM)) := by
  have hU := fam.isUnipotentRadical Q
  have hΓr : Γ ≤ rationalSubgroup F G := fun g hg =>
    rationalImage_le_rationalSubgroup _ ((hΓ g).mp hg)
  have hRQ' : rationalImage F (fam.p R) ≤ rationalImage F (fam.p Q) :=
    rationalImage_le_of_range_le _ _ ((fam.le_iff_range_le R Q).mp hRQ)
  have hΓp : Γ ≤ MonoidHom.range
      (ContinuousMonoidHom.toMonoidHom (map F (fam.P Q) G (fam.p Q))) := by
    intro g hg
    obtain ⟨y, hy⟩ := hRQ' ((hΓ g).mp hg)
    exact ⟨rational F (fam.P Q) y, hy⟩
  have hcomp : ∀ m : AdelicGroupPoints F (fam.M Q),
      map F (fam.P Q) G (fam.p Q) (map F (fam.M Q) (fam.P Q) (fam.l Q) m) =
        map F (fam.M Q) G (fam.l Q ≫ fam.p Q) m := fun m =>
    (InducedInnerProductIntegrable.map_comp_apply (fam.l Q) (fam.p Q) m).symm
  have hLevi : ∀ m ∈ ΓM, (ContinuousMonoidHom.toMonoidHom (map F (fam.P Q) G (fam.p Q)))
      ((ContinuousMonoidHom.toMonoidHom (map F (fam.M Q) (fam.P Q) (fam.l Q))) m) ∈ Γ := by
    intro m hm
    change map F (fam.P Q) G (fam.p Q) (map F (fam.M Q) (fam.P Q) (fam.l Q) m) ∈ Γ
    rw [hcomp]
    exact (hΓ _).mpr (hΓM₁ m hm)
  have hinj : Function.Injective (map F (fam.P Q) G (fam.p Q)) :=
    (isClosedEmbedding_map F (fam.P Q) G (fam.p Q)).injective
  have hproj : ∀ x : AdelicGroupPoints F (fam.P Q),
      (ContinuousMonoidHom.toMonoidHom (map F (fam.P Q) G (fam.p Q))) x ∈ Γ →
      (ContinuousMonoidHom.toMonoidHom (map F (fam.P Q) (fam.M Q)
        (leviRetraction (fam.l Q) (fam.iU Q) hU.1.isNormal))) x ∈ ΓM := by
    intro x hx
    have hxR : map F (fam.P Q) G (fam.p Q) x ∈ rationalImage F (fam.p R) := (hΓ _).mp hx
    obtain ⟨m, n, hn, hδ⟩ := fam.exists_rationalRadical_mul_levi Q (hRQ' hxR)
    obtain ⟨u, rfl⟩ := hn
    have hδ : map F (fam.P Q) G (fam.p Q) x =
        map F (fam.U Q) G (fam.iU Q ≫ fam.p Q) (rational F (fam.U Q) u) *
          map F (fam.M Q) G (fam.l Q ≫ fam.p Q) (rational F (fam.M Q) m) := hδ
    have hn' : map F (fam.U Q) G (fam.iU Q ≫ fam.p Q) (rational F (fam.U Q) u) ∈
        rationalImage F (fam.p R) := fam.rationalImage_radical_le_of_le hRQ ⟨u, rfl⟩
    have hx' : x = map F (fam.U Q) (fam.P Q) (fam.iU Q) (rational F (fam.U Q) u) *
        map F (fam.M Q) (fam.P Q) (fam.l Q) (rational F (fam.M Q) m) := by
      apply hinj
      rw [hδ, map_mul, hcomp]
      congr 1
    have h1 : map F (fam.P Q) (fam.M Q) (leviRetraction (fam.l Q) (fam.iU Q) hU.1.isNormal)
        (map F (fam.U Q) (fam.P Q) (fam.iU Q) (rational F (fam.U Q) u)) = 1 :=
      (comp_leviRetraction_eq_one_iff (fam.l Q) (fam.iU Q) hU.1.isNormal _).mpr ⟨_, rfl⟩
    have h2 : map F (fam.P Q) (fam.M Q) (leviRetraction (fam.l Q) (fam.iU Q) hU.1.isNormal)
        (map F (fam.M Q) (fam.P Q) (fam.l Q) (rational F (fam.M Q) m)) =
        rational F (fam.M Q) m := by
      rw [← map_comp_apply_of_hom (fam.l Q), levi_comp_leviRetraction]
      rfl
    change map F (fam.P Q) (fam.M Q) (leviRetraction (fam.l Q) (fam.iU Q) hU.1.isNormal) x ∈ ΓM
    rw [hx', map_mul, h1, h2, one_mul]
    refine hΓM₂ _ ⟨m, rfl⟩ ?_
    have h3 : map F (fam.M Q) G (fam.l Q ≫ fam.p Q) (rational F (fam.M Q) m) =
        (map F (fam.U Q) G (fam.iU Q ≫ fam.p Q) (rational F (fam.U Q) u))⁻¹ *
          map F (fam.P Q) G (fam.p Q) x := by
      rw [hδ, inv_mul_cancel_left]
    rw [h3]
    exact mul_mem (inv_mem hn') hxR
  have hΔ : ∀ u : N, u ∈ AdelicSubgroupPoints.rationalSubgroup F G rad ↔ u.val ∈ Γ := by
    intro u
    constructor
    · intro hu
      exact (hΓ _).mpr (fam.rationalImage_radical_le_of_le hRQ
        ((mem_rationalSubgroup_range_iff (fam.iU Q ≫ fam.p Q) u).mp hu))
    · intro hu
      obtain ⟨x, hx⟩ := hΓr hu
      have hx' : rational F G x = u.val := hx
      have hmem : x ∈ AdelicSubgroupPoints.rationalPoints F G rad := by
        refine (rational_mem_adelicPoints_range_iff (fam.closedU Q) x).mp ?_
        rw [hx']
        exact u.2
      exact ⟨⟨x, hmem⟩, Subtype.ext hx'⟩
  have hsplit' : ∀ (k : K) (m : AdelicGroupPoints F (fam.M Q)),
      (inverseModulus (fam.l Q) m : ℂ) *
        Φ ((ContinuousMonoidHom.toMonoidHom (map F (fam.P Q) G (fam.p Q)))
          ((ContinuousMonoidHom.toMonoidHom (map F (fam.M Q) (fam.P Q) (fam.l Q))) m) * k.val) =
        Θ (Y m) * G₀ k m := by
    intro k m
    change (inverseModulus (fam.l Q) m : ℂ) *
      Φ (map F (fam.P Q) G (fam.p Q) (map F (fam.M Q) (fam.P Q) (fam.l Q) m) * k.val) = _
    rw [hcomp]
    exact hsplit k m
  exact ParabolicIwasawaMeasure.integrable_and_integral_quotient_of_levi_weight (fam.p Q)
    (fam.iU Q) (fam.l Q) hU μM hKc hμM Γ hΓr hΓp ΓM hΓM hΓMr hLevi hproj
    (AdelicSubgroupPoints.rationalSubgroup F G rad)
    (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G rad) hΔ
    (fam.isProbabilityMeasure_restrict_fundamentalDomain Q) a hi I eA hc f hf hYm hYΓ hY hGm hGΓ
    hGA hβm hβ1 hβ hΘm hΘ hΦm hΦΓ hΦN hsplit'

end Langlands.Global.StandardParabolicFamily
