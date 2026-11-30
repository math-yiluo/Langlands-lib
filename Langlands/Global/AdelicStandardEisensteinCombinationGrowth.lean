import Langlands.Global.EisensteinHolomorphicCombinationGrowth
import Langlands.Global.AdelicEisensteinUnitaryGrowthReduction
import Langlands.Global.AdelicStandardEisensteinContinuationInvariance
import Langlands.Global.AdelicStandardParabolicFamilyConstruction
import Langlands.Global.LocalWavePacketStandardRegularity
import Langlands.Analysis.Meromorphic.LocalScalarMeromorphy

/-! # Fixed-level growth of standard holomorphic Eisenstein families -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Analysis.Meromorphic ArthurTruncation ArthurParabolicSpaces EisensteinJet

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) {J : Set (characterLattice T)} (hJ : J ⊆ simpleRelativeRoots i ν)

local notation "Pstd" => Standard.parabolicScheme i ν J
local notation "pstd" => Standard.parabolicHom i ν J
local notation "l" => Standard.leviToParabolic i ν J
local notation "Uₚ" => Standard.unipotentToParabolic i ν J
local notation "Λ" => ComplexCharacterParameter F Pstd
local notation "Y" => AdelicGroupPoints F G → ℂ

variable {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν J) K) {N d : ℕ}
  (ρ : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth) (hN : 0 < N) (hrho : IsClosedSubgroup ρ)

local notation "Growth[" R "," L "]" =>
  UniformGrowthFrechetSpace F G ρ hsmooth hcalc hN hrho R L

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
include hG hi hν hJ in
/-- Fréchet-valued meromorphic continuation gives a continuous fixed-level lift on each compact
imaginary parameter set in the holomorphy domain of a finite standard Eisenstein family. -/
theorem exists_compactGrowthLift_standardEisensteinFamily
    (hCont : EisensteinMeromorphicContinuationStatement.{0}) (hKmax : IsMaximalCompactSubgroup F G K)
    {k : ℕ} (v : Fin k → Y) (b : Fin k → Λ → ℂ) (E : Λ → Y) (DE : Set Λ)
    (hv : ∀ j, IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F pstd Uₚ l)
      (K.comap (ofInfinite F G).toMonoidHom) ρ (v j))
    (hb : ∀ j, IsMeromorphicInCoordinatesOn (b j) univ)
    (hE : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE)
    (hagree : ∃ R : ℝ, ∀ (lam : Λ), IsStandardRegularParameter D J R lam → ∀ g,
      E lam g = ∑ j, b j lam * hK.eisensteinSeries (v j) lam g)
    {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F Pstd) {C : Set (Fin n → ℝ)}
    (hC : IsCompact C) (hCE : ∀ x ∈ C, imaginaryParameter F Pstd (e x) ∈ DE) :
    ∃ (R : ℝ) (L : Subgroup (FiniteAdelicGroupPoints F G)),
      IsOpen (L : Set (FiniteAdelicGroupPoints F G)) ∧
      ∃ w : C → Growth[R, L], Continuous w ∧ ∀ x : C,
        UniformGrowthFrechetSpace.toFun F G ρ hsmooth hcalc hN hrho R L (w x) =
          E (imaginaryParameter F Pstd (e x)) := by
  classical
  let fam : StandardParabolicFamily F G := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  let I : Langlands.Global.StandardIndex F G fam.i fam.ν := ⟨J, hJ⟩
  let : IsAffine (fam.P I).X.left := fam.affineP I
  have : IsClosedImmersion (fam.p I).hom.hom.left := (fam.isCompatible I).parabolic.isClosedSubgroup
  let : Mono fam.i.hom.hom.left := ‹Mono i.hom.hom.left›
  let : Fintype (relativeWeylGroup fam.i) := @Fintype.ofFinite _ (hG.finite_relativeWeylGroup i hi)
  let : ∀ J', Mono (CommGroupScheme.groupHom (fam.f J')).hom.hom.left := fun J' => by
    let := (fam.isCompatible J').splitComponent.1.isSplitSubtorus.mono
    let := (fam.isCompatible J').levi.isClosedSubgroup.mono
    let := (fam.isCompatible J').parabolic.isClosedSubgroup.mono
    have : Mono (fam.a J' ≫ fam.l J' ≫ fam.p J').hom.hom.left := by
      change Mono ((fam.a J').hom.hom.left ≫ (fam.l J').hom.hom.left ≫ (fam.p J').hom.hom.left)
      infer_instance
    exact mono_of_mono_fac (congrArg (fun z => z.hom.hom.left) (fam.isCompatible J').factor_comp)
  have htorus : restrictToTorus F i ν J = fam.torusRestrictReal I := by
    have h : torusToParabolic F i ν J = fam.torus I ≫ fam.l I := by
      let : Mono (fam.p I).hom.hom.left := (fam.isCompatible I).parabolic.isClosedSubgroup.mono
      have hpOver : Mono (fam.p I).hom.hom := Over.mono_of_mono_left _
      let : Mono (fam.p I) := (Grp.forget _).mono_of_mono_map (f := fam.p I) hpOver
      apply (cancel_mono (fam.p I)).mp
      exact (torusToParabolic_comp F i ν J).trans (by
        rw [Category.assoc]
        exact (fam.torus_comp I).symm)
    unfold restrictToTorus StandardParabolicFamily.torusRestrictReal
    rw [h]
  let r := fam.rootPresentation I
  let hA := (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
  let hT := hi.isSplitSubtorus.1
  let : FiniteDimensional ℂ Λ := (hE 1).1
  obtain ⟨m, e₀, a, ha, hae⟩ := exists_imaginary_coordinates (F := F) (P := Pstd) e
  let : NormedSpace ℂ (Fin m → ℂ) := Pi.normedSpace
  have hc := fun j : Fin k => hCont F G (fam.P I) (fam.M I) (fam.U I) (fam.A I) (fam.p I)
    (fam.iU I) (fam.l I) (fam.a I) r hA hT hG (fam.isUnipotentRadical I)
    K hK ρ hN hrho hsmooth hcalc (v j) hKmax (hv j)
  choose Ev hEvreg hEvloc using hc
  let f (j : Fin k) (t : Fin m → ℂ) : Y := Ev j (e₀ t)
  have hmer (j : Fin k) : ∃ U : Set (Fin m → ℂ), ∀ g : AdelicGroupPoints F G,
      IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ) (fun t => f j t g) U := by
    apply exists_isMeromorphicOn_of_local
    intro t
    obtain ⟨W, htW, R, L, _, w, Dw, hw, hew⟩ := hEvloc j m e₀ t
    exact hasLocalMeromorphicData_of_isMeromorphicOn hw
      (UniformGrowthFrechetSpace.evaluation F G ρ hsmooth hcalc hN hrho R L)
      (φ := fun g s => f j s g) (fun s hs g => congrFun (hew s hs).1 g) htW
  choose U hU using hmer
  let U₀ := ⋂ j, U j
  have hUo : IsOpen U₀ := isOpen_iInter_of_finite fun j => (hU j 1).1
  have hUd : Dense U₀ := dense_iInter_of_isOpen (fun j => (hU j 1).1) (fun j => (hU j 1).2.1)
  let b₀ (j : Fin k) (t : Fin m → ℂ) := b j (e₀ t)
  have hb₀ (j : Fin k) : IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ) (b₀ j) univ := by
    simpa only [preimage_univ, Function.comp_def, b₀] using (hb j).2 m e₀
  let Φ (t : Fin m → ℂ) := E (e₀ t)
  let O := e₀ ⁻¹' DE
  have hO : IsOpen O := ((hE 1).2 m e₀).1
  have hΦ (g : AdelicGroupPoints F G) : DifferentiableOn ℂ (fun t => Φ t g) O :=
    differentiableOn_of_isHolomorphicOn ((hE g).2 m e₀).2.2.1
  have hcomb (g : AdelicGroupPoints F G) : IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ)
      (fun t => continuedLinearCombination f t (fun j => b₀ j t) g) U₀ := by
    have h := IsMeromorphicOn.sum Finset.univ (a := fun j t => b₀ j t * f j t g) hUo hUd
      fun j _ => by
        have hj := (hb₀ j).mul (hU j g)
        rw [univ_inter] at hj
        exact hj.restrict_domain hUo hUd (iInter_subset U j)
    refine h.congr_domain fun t _ => ?_
    simp only [Finset.sum_apply, continuedLinearCombination_apply, Pi.smul_apply, smul_eq_mul]
  choose Rj hRj using hEvreg
  obtain ⟨R₀, hR₀⟩ := (finite_range Rj).bddAbove
  obtain ⟨R₁, hR₁⟩ := fam.exists_isRegularParameter_of_coroot_lt D I hA hT R₀
  obtain ⟨R₂, hR₂⟩ := hagree
  let R := max R₁ R₂
  let V := {t | IsStandardRegularParameter D J R (e₀ t)}
  have hVo : IsOpen V := isOpen_setOf_isStandardRegularParameter hi D R e₀
  obtain ⟨lam, hla⟩ := exists_isStandardRegularParameter hG hi hν D hJ R
  have hVne : V.Nonempty := ⟨e₀.symm lam, by
    simpa only [V, mem_ofPred_eq, LinearEquiv.apply_symm_apply] using hla⟩
  have heq (t : Fin m → ℂ) (ht : t ∈ O ∩ U₀) :
      Φ t = continuedLinearCombination f t (fun j => b₀ j t) := by
    funext g
    refine ((hE g).2 m e₀).eqOn_of_eqOn_open (hcomb g) hVo hVne (fun s hs => ?_) ht
    have hs₁ : r.IsRegularParameter hA hT R₀ (e₀ s) := hR₁ (e₀ s) fun α hα hnJ => by
      rw [← htorus]
      exact (le_max_left R₁ R₂).trans_lt (hs.1 α hα hnJ)
    change Φ s g = continuedLinearCombination f s (fun j => b₀ j s) g
    rw [show Φ s g = _ from hR₂ (e₀ s)
      (fun α hα hnJ => (le_max_right R₁ R₂).trans_lt (hs.1 α hα hnJ)) g]
    simp only [continuedLinearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f, b₀]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hRj j (e₀ s) (fun α hα => (hR₀ (mem_range_self j)).trans_lt (hs₁ α hα))]
  obtain ⟨S, M, hMo, w, hwc, hwv⟩ := compactHolomorphicCombinationGrowth F G ρ hsmooth hcalc hN hrho
    f b₀ Φ O U₀ (a '' C) hO hUd (hC.image ha) (by
      rintro _ ⟨x, hx, rfl⟩
      change e₀ (a x) ∈ DE
      rw [hae x]
      exact hCE x hx) (fun j =>
        (differentiableOn_of_isHolomorphicOn (hb₀ j).2.2.1).mono (subset_univ O))
    hΦ heq (fun t _ j => by
      obtain ⟨W, htW, R, L, hLo, v, Dv, hv, hvE⟩ := hEvloc j m e₀ t
      exact ⟨W, htW, R, L, hLo, v, Dv, hv, fun s hs => (hvE s hs).1⟩)
  let aC (x : C) : a '' C := ⟨a x, mem_image_of_mem a x.property⟩
  have haC : Continuous aC := (ha.comp continuous_subtype_val).subtype_mk _
  exact ⟨S, M, hMo, w ∘ aC, hwc.comp haC, fun x => (hwv (aC x)).trans (congrArg E (hae x))⟩

end Langlands.Global
