import Langlands.Representation.Archimedean.CoverJacquetFrobenius
import Langlands.Representation.RealReductive.MinimalIwasawaCurve

/-! # Equivariance of the covered Frobenius section -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Function Langlands.Archimedean Langlands.LinearLieGroup Langlands.Representation MeasureTheory
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* G} {hp : IsFiniteCentralCover p}
  {π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p)}
  {P : ParabolicPair R} (d : CoverJacquetEigenquotient R p hp π P)
  [MeasurableSpace E] [BorelSpace E]
  (ν : Measure (R.coverMaximalCompact p)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure E) [μ.IsHaarMeasure]

local notation "K" => R.coverMaximalCompact p
local notation "V" => (R.coverCompactFinitePart p hp π : Type _)
local notation "s" => R.coverCompactFiniteKAction p hp π
local notation "j" => R.coverCompactFiniteInclusion p hp π
local notation "D" => R.coverCompactFiniteLieAction p hp π
local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "J" => 𝓘(ℝ, d.inducing.Space)

include ν μ in
private theorem hasDerivAt_projection_compactOneParameter (X : R.realKAlgebra) (v : V) :
    HasDerivAt (fun t : ℝ => d.projection (s (R.compactOneParameter p X (Multiplicative.ofAdd t)) v))
      (d.projection (D (1 ⊗ₜ[ℝ] (X : R.lieAlgebra)) v)) 0 := by
  let := R.coverChartedSpace p hp
  let L := FiniteVectors.orbitSpan s v
  let : FiniteDimensional ℂ L := by
    let := R.lieGroup_cover p hp ∞
    let : T2Space G := R.t2Space
    let : LocallyCompactSpace G := R.locallyCompactSpace
    let : SecondCountableTopology G := R.secondCountableTopology
    let : T2Space E := hp.t2Space
    let : SecondCountableTopology E := hp.secondCountableTopology
    let : CompactSpace K := isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
    exact (π.hasContinuousFiniteOrbits_compactFiniteSmoothAction I ν μ).1 v
  let U := L.map j
  let : FiniteDimensional ℂ U := Module.Finite.map L j
  let : CompleteSpace U := FiniteDimensional.complete ℂ U
  let Q := U.starProjection.restrictScalars ℝ
  let k (t : ℝ) := R.compactOneParameter p X (Multiplicative.ofAdd t)
  let f (t : ℝ) := π.action (R.coverExp p (t • (X : R.lieAlgebra))) (j v)
  let w := D (1 ⊗ₜ[ℝ] (X : R.lieAlgebra)) v
  have hfk (t : ℝ) : j (s (k t) v) = f t := by
    change π.action (R.compactOneParameter p X (Multiplicative.ofAdd t) : E) (j v) = f t
    rw [R.coe_compactOneParameter p hp, R.coverOneParameter_apply p hp]
  have hf (t : ℝ) : f t ∈ U :=
    Submodule.mem_map.mpr ⟨s (k t) v, FiniteVectors.action_mem_orbitSpan s (k t) v, hfk t⟩
  have hQ : Q ∘ f = f := funext fun t => U.starProjection_mem_subspace_eq_self ⟨f t, hf t⟩
  have hd : HasDerivAt f (j w) 0 := by
    change HasDerivAt f (j (D (1 ⊗ₜ[ℝ] (X : R.lieAlgebra)) v)) 0
    rw [R.coverCompactFiniteLieAction_real p hp π]
    simpa only [zero_smul, R.coverExp_zero p hp, map_one, one_apply_eq_self] using
      R.hasDerivAt_coverExp_orbit p hp π.action (j v) (X : R.lieAlgebra) 0 v.val.property
  have hdQ := Q.hasFDerivAt.comp_hasDerivAt 0 hd
  rw [hQ] at hdQ
  have hw : w ∈ L := by
    have hmem : j w ∈ U := (hdQ.unique hd) ▸ U.starProjection_apply_mem _
    obtain ⟨w', hw', he⟩ := Submodule.mem_map.mp hmem
    have hj : Injective j := Subtype.val_injective.comp Subtype.val_injective
    exact (hj he) ▸ hw'
  obtain ⟨B, hB⟩ := d.exists_projection_extension_on_compactOrbit ν μ v
  have heq : L ≤ (B.toLinearMap.comp j).eqLocus d.projection := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact hB a
  have hderiv := (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  refine (hderiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (heq hw)
  change d.projection (s (k t) v) = B (f t)
  exact (hB (k t)).symm.trans (congrArg B (hfk t))

variable (hP : IsMinimalParabolicPair P)

/-- In the lifted Iwasawa coordinates the Frobenius section is the compact
Frobenius function times the normalized split character. -/
theorem frobeniusSectionAt_coverKAN (ξ : P.ComplexDual) (v : V)
    (k : K) (H : P.splitPart) (n : P.coverN p) :
    (d.frobeniusSectionAt ν μ hP ξ v).val ((k : E) * P.coverA p H * n) =
      Complex.exp (-(ξ H + (P.rho H : ℂ))) • d.compactFrobenius v k := by
  rw [d.frobeniusSectionAt_apply, P.coverCompactCoordinate_coverKAN p hp hP,
    P.coverSplitCoordinate_coverKAN p hp hP]

/-- The Frobenius section intertwines the action of the lifted maximal compact. -/
theorem frobeniusSectionAt_translate (ξ : P.ComplexDual) (v : V) (a : K) (g : E) :
    (d.frobeniusSectionAt ν μ hP ξ v).val ((a : E)⁻¹ * g) =
      (d.frobeniusSectionAt ν μ hP ξ (s a v)).val g := by
  obtain ⟨k, H, n, rfl⟩ := P.exists_coverKAN p hp hP g
  rw [show (a : E)⁻¹ * ((k : E) * P.coverA p H * n) =
      ((a⁻¹ * k : K) : E) * P.coverA p H * n by simp only [Subgroup.coe_mul,
        Subgroup.coe_inv, mul_assoc],
    d.frobeniusSectionAt_coverKAN, d.frobeniusSectionAt_coverKAN, d.compactFrobenius_translate]

/-- The Frobenius section is smooth for the lifted manifold structure. -/
theorem contMDiff_frobeniusSectionAt (ξ : P.ComplexDual) (v : V) :
    letI := R.coverChartedSpace p hp
    ContMDiff I J ∞ (d.frobeniusSectionAt ν μ hP ξ v).val := by
  let := R.expChartedSpace
  let := R.coverChartedSpace p hp
  let := R.lieGroup_cover p hp ∞
  obtain ⟨B, hB⟩ := d.exists_projection_extension_on_compactOrbit ν μ v
  obtain ⟨b, H, hb, hH, hbproj, hHeq⟩ := P.exists_coverKANCoordinates_base p hp hP
  let κ (g : E) : E := P.coverCompactCoordinate p hp hP g
  have hκ : ContMDiff I I ∞ κ := by
    intro g
    apply (hp.isLocalHomeomorph.contMDiffAt_liftedChartedSpace_iff I I
      (continuous_subtype_val.comp (P.continuous_coverCompactCoordinate p hp hP)).continuousAt).mpr
    change ContMDiffAt I I ∞ (fun x : E => p (κ x)) g
    simp only [κ, hbproj]
    exact (hb.comp (R.contMDiff_coverProjection p hp)).contMDiffAt
  let l : P.splitPart →ₗ[ℝ] ℂ :=
    -(ξ + ParabolicPair.ComplexDual.ofReal (P := P) P.rho)
  let ℓ : P.splitPart →L[ℝ] ℂ := l.toContinuousLinearMap
  have ha : ContMDiff I 𝓘(ℝ, ℂ) ∞
      (fun g : E => Complex.exp (ℓ (H (p g)))) :=
    Complex.contDiff_exp.contMDiff.comp
      (ℓ.contDiff.contMDiff.comp (hH.comp (R.contMDiff_coverProjection p hp)))
  have hc : ContMDiff I J ∞ (fun g : E => B (π.action (κ g)⁻¹ (j v))) :=
    (B.restrictScalars ℝ).contDiff.contMDiff.comp (v.val.property.comp hκ.inv)
  have hs : ContMDiff (𝓘(ℝ, ℂ).prod J) J ∞
      (fun z : ℂ × d.inducing.Space => z.1 • z.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contDiff_smul.contMDiff
  refine (hs.comp (ha.prodMk hc)).congr fun g => ?_
  rw [d.frobeniusSectionAt_apply, hHeq]
  change Complex.exp (ℓ (H (p g))) • d.compactFrobenius v (P.coverCompactCoordinate p hp hP g) =
    Complex.exp (ℓ (H (p g))) • B (π.action (κ g)⁻¹ (j v))
  rw [d.compactFrobenius_apply]
  exact congrArg (fun z => Complex.exp (ℓ (H (p g))) • z)
    (hB (P.coverCompactCoordinate p hp hP g)⁻¹).symm

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- The derivative of the Frobenius section at the identity, in an inverse
exponential direction, is evaluation of the derived action in the Jacquet quotient. -/
theorem hasDerivAt_frobeniusSection_one (v : V) (X : R.lieAlgebra) :
    HasDerivAt
      (fun t : ℝ => (d.frobeniusSectionAt ν μ hP d.normalizedExponent v).val
        (R.coverExp p (t • X))⁻¹)
      (d.projection (D (1 ⊗ₜ[ℝ] X) v)) 0 := by
  let := R.coverChartedSpace p hp
  let := R.lieGroup_cover p hp ∞
  let F (g : E) := (d.frobeniusSectionAt ν μ hP d.normalizedExponent v).val g⁻¹
  have hF : ContMDiff I J ∞ F :=
    (d.contMDiff_frobeniusSectionAt ν μ hP d.normalizedExponent v).comp (contMDiff_inv I ∞)
  let L : R.lieAlgebra →L[ℝ] d.inducing.Space := mfderiv I J F (1 : E)
  have hL (Y : R.lieAlgebra) : HasDerivAt (fun t : ℝ => F (R.coverExp p (t • Y))) (L Y) 0 := by
    have hd : HasMFDerivAt I J F (R.coverExp p ((0 : ℝ) • Y)) L := by
      rw [zero_smul, R.coverExp_zero p hp]
      exact (hF.mdifferentiableAt (by simp)).hasMFDerivAt
    have h := hd.comp 0 (R.hasMFDerivAt_coverExp_smul p hp Y)
    rw [hasMFDerivAt_iff_hasFDerivAt] at h
    have h' : HasDerivAt (fun t : ℝ => F (R.coverExp p (t • Y))) (L ((1 : ℝ) • Y)) 0 :=
      (hasFDerivAt_iff_hasDerivAt (𝕜 := ℝ) (F := d.inducing.Space)).mp h
    rwa [one_smul] at h'
  let L' : R.lieAlgebra →ₗ[ℝ] d.inducing.Space :=
    ((d.projection.comp (LinearMap.applyₗ (R := ℂ) v)).comp (D).toLinearMap).restrictScalars ℝ
      |>.comp (TensorProduct.mk ℝ ℂ R.lieAlgebra 1)
  have hK (Y : R.realKAlgebra) :
      L (Y : R.lieAlgebra) = L' (Y : R.lieAlgebra) := by
    apply (hL (Y : R.lieAlgebra)).unique
    refine (d.hasDerivAt_projection_compactOneParameter ν μ Y v).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    let k := R.compactOneParameter p Y (Multiplicative.ofAdd t)
    have hk : (k : E) = R.coverExp p (t • (Y : R.lieAlgebra)) := by
      change (R.compactOneParameter p Y (Multiplicative.ofAdd t) : E) = _
      rw [R.coe_compactOneParameter p hp, R.coverOneParameter_apply p hp]
    change (d.frobeniusSectionAt ν μ hP d.normalizedExponent v).val
      (R.coverExp p (t • (Y : R.lieAlgebra)))⁻¹ = d.projection (s k v)
    rw [← hk, ← Subgroup.coe_inv, d.frobeniusSectionAt_compact, d.compactFrobenius_apply, inv_inv]
  have hA (H : P.splitPart) : L (P.splitLieMap H) = L' (P.splitLieMap H) := by
    let ℓ : P.splitPart →L[ℝ] ℂ := d.splitCharacter.toContinuousLinearMap
    have hlin : HasDerivAt (fun t : ℝ => ℓ (t • H)) (ℓ H) 0 :=
      ℓ.hasFDerivAt.comp_hasDerivAt 0
        (by simpa only [one_smul, id_eq] using (hasDerivAt_id (0 : ℝ)).smul_const H)
    have hc : HasDerivAt (fun t : ℝ => Complex.exp (ℓ (t • H)) • d.projection v)
        (L' (P.splitLieMap H)) 0 := by
      change HasDerivAt (fun t : ℝ => Complex.exp (ℓ (t • H)) • d.projection v)
        (d.projection (D (1 ⊗ₜ[ℝ] P.splitLieMap H) v)) 0
      rw [d.projection_split]
      simpa only [zero_smul, map_zero, Complex.exp_zero, one_mul, ℓ,
        LinearMap.coe_toContinuousLinearMap'] using
        hlin.cexp.smul_const (d.projection v)
    apply (hL (P.splitLieMap H)).unique
    refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    have hA : P.coverA p (-(t • H)) = (R.coverExp p (t • P.splitLieMap H))⁻¹ := by
      change R.coverOneParameter p (P.splitLieMap (-(t • H))) (Multiplicative.ofAdd 1) = _
      rw [R.coverOneParameter_apply p hp, one_smul, map_neg, map_smul, R.coverExp_neg p hp]
    change (d.frobeniusSectionAt ν μ hP d.normalizedExponent v).val
      (R.coverExp p (t • P.splitLieMap H))⁻¹ = _
    rw [← hA, ← one_mul (P.coverA p _), ← mul_one (1 * P.coverA p _)]
    change (d.frobeniusSectionAt ν μ hP d.normalizedExponent v).val
      (((1 : K) : E) * P.coverA p (-(t • H)) * ((1 : P.coverN p) : E)) = _
    rw [d.frobeniusSectionAt_coverKAN, d.normalizedExponent_add_rho,
      map_neg, neg_neg, d.compactFrobenius_one]
    rfl
  have hN (Y : R.lieAlgebra) (hY : (Y : 𝔸) ∈ P.nilradical) : L Y = L' Y := by
    have he : L' Y = 0 := d.projection_nilradical _ (P.one_tmul_mem_complexNilradical hY) v
    rw [he]
    apply (hL Y).unique
    refine (hasDerivAt_const (0 : ℝ) (d.projection v)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    let n : P.coverN p := ⟨(R.coverExp p (t • Y))⁻¹, by
      rw [← R.coverExp_neg p hp, P.mem_coverN_iff_exists_coverExp_of_minimal p hp hP]
      exact ⟨⟨-(t • Y), P.nilradical.neg_mem (P.nilradical.smul_mem t hY)⟩, rfl⟩⟩
    calc
      F (R.coverExp p (t • Y)) =
          (d.frobeniusSectionAt ν μ hP d.normalizedExponent v).val
            (((1 : K) : E) * P.coverA p 0 * n) := by
          simp only [Subgroup.coe_one, P.coverA_zero p hp, one_mul, F, n]
      _ = d.projection v := by
        rw [d.frobeniusSectionAt_coverKAN, d.compactFrobenius_one]
        simp
  obtain ⟨a, b, c, e, hk, ha, hn⟩ := P.exists_basis_compact_split_nilradical
    (P.isMinimal_iff_isMinimalParabolicPair.mpr hP)
  have hEq : L.toLinearMap = L' := by
    apply e.ext
    intro i
    refine Fin.addCases (fun k => ?_) (fun i => ?_) i
    · have h := hk k
      rw [R.compactLieAlgebra_eq_map_realKAlgebra] at h
      obtain ⟨Y, hY, he⟩ := Submodule.mem_map.mp h
      have hYeq : Y = e (Fin.castAdd (b + c) k) := Subtype.ext he
      exact hYeq ▸ hK ⟨Y, hY⟩
    · refine Fin.addCases (fun m => ?_) (fun l => ?_) i
      · exact hA ⟨_, ha m⟩
      · exact hN _ (hn l)
  exact (hL X).congr_deriv (LinearMap.congr_fun hEq X)

/-- The derivative of left translation along a lifted exponential intertwines
the derived action on compact-finite vectors. -/
theorem hasDerivAt_frobeniusSection (v : V) (X : R.lieAlgebra) (g : E) :
    HasDerivAt
      (fun t : ℝ => (d.frobeniusSectionAt ν μ hP d.normalizedExponent v).val
        ((R.coverExp p (t • X))⁻¹ * g))
      ((d.frobeniusSectionAt ν μ hP d.normalizedExponent (D (1 ⊗ₜ[ℝ] X) v)).val g) 0 := by
  obtain ⟨k, H, n, rfl⟩ := P.exists_coverKAN p hp hP g
  let F := d.frobeniusSectionAt ν μ hP d.normalizedExponent
  let Y := R.adjoint (p (k⁻¹ : K)) X
  let w := s k⁻¹ v
  let z := Complex.exp (-d.splitCharacter H)
  have hcov (u : V) (x : E) : (F u).val (x * P.coverA p H * n) = z • (F u).val x := by
    simpa only [Subgroup.coe_one, mul_one, inv_one, map_one, one_apply_eq_self,
      d.normalizedExponent_add_rho] using (F u).property.2 x 1 H n
  have hconj (t : ℝ) :
      (R.coverExp p (t • X))⁻¹ * (k : E) = (k : E) * (R.coverExp p (t • Y))⁻¹ := by
    have h := R.coverExp_adjoint p hp ((k⁻¹ : K) : E) (t • X)
    rw [map_smul] at h
    change R.coverExp p (t • Y) = (k : E)⁻¹ * R.coverExp p (t • X) * (k : E)⁻¹⁻¹ at h
    rw [h]
    group
  have hcurve (t : ℝ) :
      (F v).val ((R.coverExp p (t • X))⁻¹ * ((k : E) * P.coverA p H * n)) =
        z • (F w).val (R.coverExp p (t • Y))⁻¹ := by
    have he := d.frobeniusSectionAt_translate ν μ hP d.normalizedExponent v k⁻¹
      (R.coverExp p (t • Y))⁻¹
    simp only [Subgroup.coe_inv, inv_inv] at he
    rw [← mul_assoc, ← mul_assoc, hconj, hcov]
    exact congrArg (fun u => z • u) he
  have hvalue :
      (F (D (1 ⊗ₜ[ℝ] X) v)).val ((k : E) * P.coverA p H * n) =
        z • d.projection (D (1 ⊗ₜ[ℝ] Y) w) := by
    change (d.frobeniusSectionAt ν μ hP d.normalizedExponent (D (1 ⊗ₜ[ℝ] X) v)).val
      ((k : E) * P.coverA p H * n) = _
    rw [d.frobeniusSectionAt_coverKAN, d.normalizedExponent_add_rho, d.compactFrobenius_apply]
    exact congrArg (fun u => z • d.projection u)
      ((R.coverCompactFiniteKAction_lie p hp π k⁻¹ (1 ⊗ₜ[ℝ] X) v).trans
        (by rw [R.complexAdjoint_tmul]))
  change HasDerivAt (fun t : ℝ => (F v).val
      ((R.coverExp p (t • X))⁻¹ * ((k : E) * P.coverA p H * n))) _ 0
  rw [hvalue]
  exact ((d.hasDerivAt_frobeniusSection_one ν μ hP w Y).const_smul z).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hcurve)

/-- The Frobenius map into the compact-finite part of the common compact picture. -/
def frobeniusCompactFinite : V →ₗ[ℂ] inducedFamilyKFinite p P d.inducing.action :=
  let T : V →ₗ[ℂ] InducedFamilyCompactPicture p P d.inducing.action :=
    (inducedCompactRestriction p P d.inducing.action 0).rangeRestrict.comp
      (d.frobeniusSectionAt ν μ hP 0)
  T.codRestrict _ fun v => by
    apply mem_inducedFamilyKFinite_of_finiteOrbit
    have he : (T v).toFun p P d.inducing.action = d.compactFrobenius v :=
      funext (d.frobeniusSectionAt_compact ν μ hP 0 v)
    change FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun a : K => fun k => (T v).toFun p P d.inducing.action (a⁻¹ * k)))
    rw [he]
    exact d.finiteDimensional_compactFrobenius_orbitSpan ν μ v

theorem frobeniusCompactFinite_apply (v : V) (k : K) :
    (d.frobeniusCompactFinite ν μ hP v).val k = d.compactFrobenius v k :=
  d.frobeniusSectionAt_compact ν μ hP 0 v k

theorem frobeniusCompactFinite_compact (v : V) (k : K) :
    d.frobeniusCompactFinite ν μ hP (s k v) =
      inducedFamilyKFiniteAction p P d.inducing.action k (d.frobeniusCompactFinite ν μ hP v) := by
  apply Subtype.ext
  apply Subtype.ext
  funext a
  change (d.frobeniusCompactFinite ν μ hP (s k v)).val a =
    (d.frobeniusCompactFinite ν μ hP v).val (k⁻¹ * a)
  rw [d.frobeniusCompactFinite_apply, d.frobeniusCompactFinite_apply, d.compactFrobenius_translate]

end Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient
