import Langlands.Global.AdelicRelativeGammaShellProfile
import Langlands.Global.AdelicLeviTwistedPairingConvergence
import Langlands.Global.AdelicRelativeTruncationProjectionPairingProof
import Langlands.Global.AdelicNestedCorootIwasawaMeasure
import Langlands.Global.AdelicLeadingCuspidalPairing
import Langlands.Global.EisensteinConstantTerm.UnfoldingAdelic

/-! # The twisted Levi quotient integral in the relative split shell -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Finset
open scoped CategoryTheory.MonObj Classical NNReal ENNReal

set_option autoImplicit false
set_option maxRecDepth 4000

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints InfiniteAdelicGroupPoints
  ArthurParabolicSpaces ArthurRelative

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "H₀" => height hi hK hρ
local notation "pr[" R "]" => levelProjection hG hi ν D (R : Set Roots)

set_option quotPrecheck false

local notation "Q[" R "]" => (Fam).finsetIndex R
local notation "M[" R "]" => (Fam).M Q[R]
local notation "low[" P "]" => (Fam).intrinsicStandardFamily Q[P]
local notation "L[" P "," R "," h "]" => (Fam).intrinsicStandardIndex Q[P] Q[R] h
local notation "FM[" P "," R "," h "]" => (low[P]).M L[P,R,h]
local notation "pM[" P "," R "," h "]" => (low[P]).p L[P,R,h]
local notation "lM[" P "," R "," h "]" => (low[P]).l L[P,R,h]
local notation "uM[" P "," R "," h "]" => (low[P]).iU L[P,R,h]
local notation "incl[" R "]" => map F (M[R]) G ((Fam).l Q[R] ≫ (Fam).p Q[R])
local notation "MK[" P "]" => (Fam).projectedLeviCompact Q[P] K
local notation "X[" P "," R "]" => (P \ R : Finset Roots) → ℝ
local notation "Y[" P "," R "," h "]" => normOneSubgroup F FM[P,R,h] × MK[P]
local notation "Inv[" P "," f "]" => IsLeftInvariantUnder F G
  (parabolicQuotientSubgroup F ((Fam).p Q[P]) ((Fam).iU Q[P]) ((Fam).l Q[P])) f
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "Γ[" P "," R "," h "]" => parabolicRationalNormOneSubgroup pM[P,R,h]
local notation "μR[" P "," R "," h "]" =>
  LeftCosetSpace.haarQuotientMeasure Γ[P,R,h] (isDiscrete_parabolicRationalNormOneSubgroup pM[P,R,h])

/-- The exponential twist and the all-root cutoff in the common split chart. -/
def relativeGammaShellTwist {R P : Finset Roots} (hPs : (P : Set Roots) ⊆ Δ)
    (Tp : V T) (ω : V T →ₗ[ℝ] ℂ) (x : X[P,R]) : ℂ :=
  let H := splitCoordinateVector hG hi ν D R P hPs x
  Complex.exp (ω (pr[R] H - pr[P] H)) * (tau hG hi ν D (R : Set Roots) (P : Set Roots) (H - Tp) : ℂ)

set_option maxHeartbeats 3600000 in
/-- On the shell the twisted kernel is constant in the radical coordinate. Its
profile uses the same split density as the fixed-displacement kernel. -/
theorem relativeGammaShellKernelProfile_twist {R P : Finset Roots}
    (hle : Q[R] ≤ Q[P]) (hP : P ⊆ simpleFinset ν hG hi) (hRP : R ⊆ P) (Tp : V T)
    (ω : V T →ₗ[ℝ] ℂ) {φ ψ : Points → ℂ}
    (hφc : Continuous φ) (hφ : Inv[P,φ]) (hψc : Continuous ψ) (hψ : Inv[P,ψ])
    (g : K) (z : Y[P,R,hle] × X[P,R]) :
    let hPs : (P : Set Roots) ⊆ Δ := fun _ h => (mem_simpleFinset hG hi).mp (hP h)
    let w := relativeGammaShellSplitPoint hG hi hν hP hle z.2 *
      relativeGammaShellBasePoint hG hi hν hle g z.1
    let d := relativeGammaShellSplitDensity hG hi hν hP hle z.2
    relativeGammaShellKernelProfile hG hi hν hK hP hle
      (fun m => leviPairingKernel hG hi D hK hρ R P Tp ω φ ψ (incl[P] m.val) g.val) z =
      d * (relativeTruncation hG hi D hK hρ R Tp φ w *
        (starRingEnd ℂ) (relativeTruncation hG hi D hK hρ R Tp ψ w)) *
      relativeGammaShellTwist hG hi D hPs Tp ω z.2 := by
  intro hPs w d
  let hKI := (Fam).projectedLevi_isIwasawaCompact Q[P] hK
  let b := relativeGammaShellSplitChart hG hi hν hP hle z.2
  let B := relativeGammaShellSplitPoint hG hi hν hP hle z.2
  let y := relativeGammaShellBasePoint hG hi hν hle g z.1
  let y₀ := relativeGammaShellBasePoint hG hi hν hle (1 : K) z.1
  have hy : y = y₀ * g.val := by simp [y, y₀, relativeGammaShellBasePoint, mul_assoc]
  have hy₀ : H₀ y₀ ∈ corootSubspace D (R : Set Roots) :=
    relativeCutoffLowerLeviHeight hG hi hν D hK hρ R P (hRP.trans hP) hle z.1.1 z.1.2 1
  obtain ⟨a, _, hp, _, hHa, _⟩ := relativeSplitPoint_spec hG hi hν D hK hρ hP hRP hle hPs z.2
  let H := splitCoordinateVector hG hi ν D R P hPs z.2
  have hh : H₀ (B * y₀) = H + H₀ y₀ := by
    change H₀ (incl[P] ((low[P]).relativeSplitAdelicPoint L[P,R,hle] _) * y₀) = _
    rw [hp, hHa]
  have hτ : tau hG hi ν D (R : Set Roots) (P : Set Roots) (H₀ (B * y₀) - Tp) =
      tau hG hi ν D (R : Set Roots) (P : Set Roots) (H - Tp) := by
    rw [hh, show H + H₀ y₀ - Tp = (H - Tp) + H₀ y₀ by abel]
    exact (relativeCutoffs_add_lowerCorootSubspace hG hi hν D hRP hPs hy₀ (H - Tp) 0).1
  have hω : pr[R] (H₀ (B * y₀)) - pr[P] (H₀ (B * y₀)) = pr[R] H - pr[P] H := by
    rw [hh]
    exact (relativeCutoffs_add_lowerCorootSubspace hG hi hν D hRP hPs hy₀ H 0).2.2
  let N := AdelicSubgroupPoints.adelicPoints F (M[P]) (SubgroupFunctor.range (uM[P,R,hle] ≫ pM[P,R,hle]))
  let dn := relativeGammaShellRadicalMeasure hG hi hν hle
  let c := relativeTruncation hG hi D hK hρ R Tp φ w *
        (starRingEnd ℂ) (relativeTruncation hG hi D hK hρ R Tp ψ w)
  let twist := relativeGammaShellTwist hG hi D hPs Tp ω z.2
  have havg (n : N) : leviPairingKernel hG hi D hK hρ R P Tp ω φ ψ
      (incl[P] ((low[P]).shellGroupCoordinates L[P,R,hle] hKI ((n, (b, z.1.1)), z.1.2)).val) g.val =
      c * twist := by
    let u : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range ((Fam).iU Q[R] ≫ (Fam).p Q[R])) :=
      ⟨incl[P] n.val, (Fam).map_intrinsicRadical_mem hle n⟩
    have hpnt : incl[P] ((low[P]).shellGroupCoordinates L[P,R,hle] hKI
        ((n, (b, z.1.1)), z.1.2)).val = u.val * (B * y₀) := by
      unfold StandardParabolicFamily.shellGroupCoordinates
      rw [ParabolicIwasawaMeasure.normOneRelativeParabolicGroupCoordinates_val]
      simp only [map_mul, mul_assoc, u, B, y₀, b, relativeGammaShellBasePoint, Subgroup.coe_one, mul_one]
      rfl
    rw [hpnt]
    unfold leviPairingKernel
    rw [height_familyRadical_mul hG hi hν hK hρ u,
      mul_assoc u.val, mul_assoc B, ← hy,
      relativeTruncation_familyRadical_mul hG hi hν D hK hρ hRP hP Tp hφc hφ u (B * y),
      relativeTruncation_familyRadical_mul hG hi hν D hK hρ hRP hP Tp hψc hψ u (B * y), hω, hτ]
    change c * Complex.exp (ω (pr[R] H - pr[P] H)) * _ = _
    simp only [twist, relativeGammaShellTwist, H, mul_assoc]
  have hClosed : IsClosed (N : Set (AdelicGroupPoints F (M[P]))) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F (M[P]) (uM[P,R,hle] ≫ pM[P,R,hle])
  have : CompactSpace (AdelicSubgroupPoints.RationalQuotient F (M[P])
      (SubgroupFunctor.range (uM[P,R,hle] ≫ pM[P,R,hle]))) :=
    (low[P]).compactSpace_radicalRationalQuotient L[P,R,hle]
  have hdn : dn Set.univ = 1 := by
    unfold dn relativeGammaShellRadicalMeasure
    rw [Measure.restrict_apply_univ]
    exact AdelicSubgroupPoints.normalizedHaarMeasure_fundamentalDomain _
  change d * (∫ n, leviPairingKernel hG hi D hK hρ R P Tp ω φ ψ
      (incl[P] ((low[P]).shellGroupCoordinates L[P,R,hle] hKI ((n, (b, z.1.1)), z.1.2)).val) g.val ∂dn) =
    d * c * twist
  rw [integral_congr_ae (ae_of_all _ havg), integral_const, measureReal_def, hdn, ENNReal.toReal_one, one_smul]
  exact (mul_assoc d c twist).symm

set_option maxHeartbeats 4000000 in
/-- The projection pairing on the lower Levi identifies the two shell
profiles after integrating the lower norm-one coordinate. -/
theorem exists_relativeGammaShellTwistFibre_eq {R P : Finset Roots}
    (hKmax : IsMaximalCompactSubgroup F G K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hrho : IsClosedSubgroup rho) (hle : Q[R] ≤ Q[P]) (hP : P ⊆ simpleFinset ν hG hi) (hRP : R ⊆ P) :
    ∃ c₀ : ℝ, ∀ {φ ψ : Points → ℂ},
      (Fam).IsAutomorphicOn hsmooth Kinf rho Q[P] φ → (Fam).IsAutomorphicOn hsmooth Kinf rho Q[P] ψ →
      ∀ (Tp : V T), (∀ α ∈ Δ, c₀ < eval T α Tp) →
      ∀ (ω : V T →ₗ[ℝ] ℂ) (g : K) (k : MK[P]) (x : X[P,R]),
        let hPs : (P : Set Roots) ⊆ Δ := fun _ h => (mem_simpleFinset hG hi).mp (hP h)
        let dm := relativeGammaShellLeviMeasure hG hi hν hle
        (∫ m, relativeGammaShellKernelProfile hG hi hν hK hP hle
          (fun m => leviPairingKernel hG hi D hK hρ R P Tp ω φ ψ (incl[P] m.val) g.val) ((m,k),x) ∂dm) =
        ∫ m, relativeGammaSplitProfile hG hi hν D hK hρ hP hle Tp φ ψ
          (relativeGammaShellBasePoint hG hi hν hle g (m, k)) x *
            relativeGammaShellTwist hG hi D hPs Tp ω x ∂dm := by
  let hR := hRP.trans hP
  let hRs : (R : Set Roots) ⊆ Δ := fun _ h => (mem_simpleFinset hG hi).mp (hR h)
  have hRe : (R : Set Roots) = Q[R].val := (Set.inter_eq_left.mpr hRs).symm
  obtain ⟨c₀, hproj⟩ := (Fam).exists_relativeTruncation_projectionPairing Q[R] D hKmax hK hρ hRe
    rho hsmooth hrho
  refine ⟨c₀, fun {φ ψ} hφ hψ Tp hTp ω g k x => ?_⟩
  intro hPs dm
  let e := (Fam).intrinsicNestedLeviIso Q[P] Q[R] hle
  let u := normOnePointsIso (F := F) e
  let eq := normOneQuotientIso (F := F) e
  let μᵢ := normOneRationalQuotientHaarMeasure F FM[P,R,hle]
  let μₒ := normOneRationalQuotientHaarMeasure F (M[R])
  obtain ⟨s, _, hμ⟩ := normOneQuotientIsoHaar (F := F) e
  have hmp : MeasurePreserving eq μᵢ (s • μₒ) := ⟨eq.measurable, hμ⟩
  let B := relativeGammaShellSplitPoint hG hi hν hP hle x
  let Dens := relativeGammaShellSplitDensity hG hi hν hP hle x
  let Tw := relativeGammaShellTwist hG hi D hPs Tp ω x
  let base := B * (incl[P] k.val * g.val)
  let q (m : normOneSubgroup F (M[R])) := incl[R] m.val * base
  obtain ⟨a, ha, hp, _, _, _⟩ := relativeSplitPoint_spec hG hi hν D hK hρ hP hRP hle hPs x
  have hbase (m : normOneSubgroup F FM[P,R,hle]) :
      B * relativeGammaShellBasePoint hG hi hν hle g (m,k) = q (u m) := by
    have hcomp : incl[R] (u m).val = incl[P] (map F _ _ (lM[P,R,hle] ≫ pM[P,R,hle]) m.val) := by
      change incl[R] (map F _ _ e.hom m.val) = _
      rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom,
        (Fam).intrinsicNestedLeviIso_hom_comp Q[P] Q[R] hle]
    have hB : B = map F _ G ((Fam).p Q[R]) a := hp
    have hcomm : Commute B (incl[R] (u m).val) := hB ▸
      (Fam).commute_positiveSplitComponent_levi Q[R] ⟨a, ha⟩ (u m).val
    unfold relativeGammaShellBasePoint q base
    rw [← hcomp, ← mul_assoc, hcomm.eq, mul_assoc]
  let CT (f : Points → ℂ) := (Fam).constantTerm Q[R] f
  let trunc (f : Points → ℂ) := relativeTruncation hG hi D hK hρ R Tp f
  let A (w : normOneSubgroup F (M[R])) := Dens * (trunc φ (q w) * (starRingEnd ℂ) (trunc ψ (q w))) * Tw
  let C (w : normOneSubgroup F (M[R])) := Dens * (trunc φ (q w) * (starRingEnd ℂ) (CT ψ (q w))) * Tw
  have hCTφ := constantTermAutomorphy F G (Fam) Kinf rho hsmooth hrho _ _ hle φ hφ
  have hCTψ := constantTermAutomorphy F G (Fam) Kinf rho hsmooth hrho _ _ hle ψ hψ
  have htrφ := relativeTruncation_familyConstantTerm hG hi hν D hK hρ hRP hP Tp hφ.2.1.1 hφ.1
  have htrψ := relativeTruncation_familyConstantTerm hG hi hν D hK hρ hRP hP Tp hψ.2.1.1 hψ.1
  have hqpair : (∫ z, A z.out ∂μₒ) = ∫ z, C z.out ∂μₒ := by
    obtain ⟨_, _, he⟩ := hproj Tp hTp (CT φ) (CT ψ) hCTφ hCTψ base
    change (∫ z, trunc (CT φ) (q z.out) * (starRingEnd ℂ) (trunc (CT ψ) (q z.out)) ∂μₒ) =
      ∫ z, trunc (CT φ) (q z.out) * (starRingEnd ℂ) (CT ψ (q z.out)) ∂μₒ at he
    have hφ' : trunc (CT φ) = trunc φ := htrφ
    have hψ' : trunc (CT ψ) = trunc ψ := htrψ
    rw [hφ', hψ'] at he
    simp only [A, C, integral_mul_const, integral_const_mul]
    exact congrArg (fun z : ℂ => Dens * z * Tw) he
  have hqm : Continuous q := ((incl[R]).continuous.comp continuous_subtype_val).mul continuous_const
  have hφU := fun S (hSR : S ⊆ R) =>
    (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hP (hSR.trans hRP) hφ.1).2
  have hψU := fun S (hSR : S ⊆ R) =>
    (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hP (hSR.trans hRP) hψ.1).2
  have hmφ : Measurable (trunc φ ∘ q) :=
    (measurable_relativeTruncation hG hi hν D hK hρ hR Tp hφ.2.1.1.measurable hφU).comp hqm.measurable
  have hmψ : Measurable (trunc ψ ∘ q) :=
    (measurable_relativeTruncation hG hi hν D hK hρ hR Tp hψ.2.1.1.measurable hψU).comp hqm.measurable
  have hmCT : Measurable (CT ψ ∘ q) := hCTψ.2.1.1.measurable.comp hqm.measurable
  have hAm : Measurable A := (measurable_const.mul (hmφ.mul
    (Complex.continuous_conj.measurable.comp hmψ))).mul measurable_const
  have hCm : Measurable C := (measurable_const.mul (hmφ.mul
    (Complex.continuous_conj.measurable.comp hmCT))).mul measurable_const
  have htrinv {f : Points → ℂ} (hf : Inv[P,f]) (r : normOneSubgroup F (M[R]))
      (hr : r ∈ rationalNormOneSubgroup F (M[R])) (z : Points) :
      trunc f (incl[R] r.val * z) = trunc f z := by
    obtain ⟨r₀, rfl⟩ := hr
    have hm := (Fam).map_levi_mem_rationalImage Q[R] r₀
    have hm' : incl[R] (rationalNormOne F (M[R]) r₀).val ∈
        rationalImage F (Standard.parabolicHom i ν (R : Set Roots)) :=
      (rationalImage_familyParabolic hG hi hν hR) ▸ hm
    let a : rationalSubgroup F G := ⟨_, rationalImage_le_rationalSubgroup _ hm'⟩
    let ha : a ∈ parabolicRationalSubgroup F (Standard.parabolicHom i ν (R : Set Roots)) :=
      (mem_parabolicRationalSubgroup_iff a).mpr hm'
    exact relativeTruncation_rationalParabolic_mul hG hi hν D hK hρ Tp hRs
      (fun r hr z => (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hP hRP hf).1 _
        ((mem_parabolicRationalSubgroup_iff r).mp hr) z) ⟨a, ha⟩ z
  have hCTinv (r : normOneSubgroup F (M[R])) (hr : r ∈ rationalNormOneSubgroup F (M[R])) (z : Points) :
      CT ψ (incl[R] r.val * z) = CT ψ z := by
    obtain ⟨r₀, rfl⟩ := hr
    exact hCTψ.1 _ ((Fam).rationalImage_le_parabolicQuotientSubgroup_of_le (le_refl Q[R])
      ((Fam).map_levi_mem_rationalImage Q[R] r₀)) z
  have hAinv : ∀ r ∈ rationalNormOneSubgroup F (M[R]), ∀ w, A (r * w) = A w := by
    intro r hr w
    simp only [A, q, Subgroup.coe_mul, map_mul, mul_assoc, htrinv hφ.1 r hr, htrinv hψ.1 r hr]
  have hCinv : ∀ r ∈ rationalNormOneSubgroup F (M[R]), ∀ w, C (r * w) = C w := by
    intro r hr w
    simp only [C, q, Subgroup.coe_mul, map_mul, mul_assoc, htrinv hφ.1 r hr, hCTinv r hr]
  have htransport (f : normOneSubgroup F (M[R]) → ℂ) (hf : Measurable f)
      (hinv : ∀ r ∈ rationalNormOneSubgroup F (M[R]), ∀ w, f (r * w) = f w) :
      (∫ m, f (u m) ∂dm) = (s : ℝ) • ∫ z, f z.out ∂μₒ := by
    have hfi : ∀ r ∈ rationalNormOneSubgroup F FM[P,R,hle], ∀ w, f (u (r * w)) = f (u w) :=
      fun r hr w => by rw [map_mul, hinv _ ((normOnePointsIso_rational e r).mpr hr)]
    have heq : (fun z : NormOneRationalQuotient F FM[P,R,hle] => f (u z.out)) =
        (fun z : NormOneRationalQuotient F (M[R]) => f z.out) ∘ eq := by
      funext z
      have hz := LeftCosetSpace.mk_out (rationalNormOneSubgroup F FM[P,R,hle]) z
      change f (u z.out) = f (eq z).out
      conv_rhs => rw [← hz]
      rw [normOneQuotientIso_mk, LeftCosetSpace.out_mk_of_invariant _ f hinv]
    calc
      _ = ∫ z, (f ∘ u) z.out ∂μᵢ :=
        (integral_discreteQuotientMeasure_out (rationalNormOneSubgroup F FM[P,R,hle])
          (isDiscrete_rationalNormOneSubgroup F FM[P,R,hle]) Measure.haar (f ∘ u)
          (hf.comp u.continuous.measurable) hfi).symm
      _ = _ := by
        change (∫ z, (fun v => f (u v.out)) z ∂μᵢ) = _
        rw [heq]
        calc
          _ = ∫ z, f z.out ∂(s • μₒ) := hmp.integral_comp' (fun z => f z.out)
          _ = _ := integral_smul_nnreal_measure _ _
  have hleft (m : normOneSubgroup F FM[P,R,hle]) :
      relativeGammaShellKernelProfile hG hi hν hK hP hle
        (fun m => leviPairingKernel hG hi D hK hρ R P Tp ω φ ψ (incl[P] m.val) g.val) ((m,k),x) =
        A (u m) := by
    rw [relativeGammaShellKernelProfile_twist hG hi hν D hK hρ hle hP hRP Tp ω
      hφ.2.1.1 hφ.1 hψ.2.1.1 hψ.1, hbase]
  have hright (m : normOneSubgroup F FM[P,R,hle]) :
      relativeGammaSplitProfile hG hi hν D hK hρ hP hle Tp φ ψ
        (relativeGammaShellBasePoint hG hi hν hle g (m, k)) x * Tw = C (u m) := by
    change Dens * (trunc φ (B * _) * (starRingEnd ℂ) (CT ψ (B * _))) * Tw = _
    rw [hbase]
  calc
    _ = ∫ m, A (u m) ∂dm := integral_congr_ae (ae_of_all _ hleft)
    _ = ∫ m, C (u m) ∂dm := by
      rw [htransport A hAm hAinv, htransport C hCm hCinv, hqpair]
    _ = _ := integral_congr_ae (ae_of_all _ fun m => (hright m).symm)

end Langlands.Global.ArthurTruncation
