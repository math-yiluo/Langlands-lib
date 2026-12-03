import Langlands.Shimura.PEL.HarrisTaylorCMGoodReductionModels
import Langlands.Shimura.PEL.HarrisTaylorCMModelKernelMonodromy
import Langlands.Shimura.PEL.HarrisTaylorCMCoefficientSystem
import Langlands.Shimura.Coefficients.EtaleAssociatedExtension
import Langlands.AbelianScheme.NumberFieldAbelianModelProof
import Langlands.AbelianScheme.NumberFieldTraitModel
import Langlands.AlgebraicGeometry.FiniteEtale.TraitModelTorsor
import Langlands.AlgebraicGeometry.FiniteEtale.TorsorCoproduct
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricFiberFiniteProof
import Langlands.AlgebraicGeometry.LocallyNoetherianComponentCoproduct
import Langlands.AlgebraicGeometry.Morphisms.FiniteCoproduct

/-! # Smooth proper models of a Harris CM level with extended torsion coefficients

This module proves `CMHarrisGoodReductionModelsStatement`. The number-field spreading
theorem `numberFieldAbelianModel` gives smooth proper models of the connected components of
`S_U` carrying their representative abelian schemes. Localizing gives models over `O_(v)`
outside a finite set of places. Monodromy in the kernel of the map to the fundamental group
of each model fixes the Harris coefficient cover, so the coefficient torsor extends.
The finite coproduct of the component models carries the sheaf associated to the glued torsor.
See `HarrisTaylorCMGoodReductionModelsModel.md`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct NumberField

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Global

open IsDedekindDomain

/-- A natural number lies in a finite place of `ℚ` exactly when the prime of the place divides
it. -/
theorem natCast_mem_asIdeal_iff_natGenerator_dvd (w : FinitePlace ℚ) (n : ℕ) :
    (n : 𝓞 ℚ) ∈ w.asIdeal ↔ Rat.HeightOneSpectrum.natGenerator w ∣ n := by
  rw [Rat.HeightOneSpectrum.natGenerator_dvd_iff]
  exact (show Rat.IsIntegralClosure.intEquiv (𝓞 ℚ) (n : 𝓞 ℚ) ∈
    w.asIdeal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) ↔ (n : 𝓞 ℚ) ∈ w.asIdeal from
      Ideal.apply_mem_of_equiv_iff).symm.trans (by simp)

/-- Two finite places of `ℚ` containing the same prime number coincide. -/
theorem eq_of_prime_natCast_mem {q : ℕ} (hq : q.Prime) {w w' : FinitePlace ℚ}
    (h : (q : 𝓞 ℚ) ∈ w.asIdeal) (h' : (q : 𝓞 ℚ) ∈ w'.asIdeal) : w = w' :=
  (existsUnique_finitePlace_natCast_mem q hq).unique h h'

variable {K : Type*} [Field K] [NumberField K]

/-- A power of a prime number lying in a finite place `ℓ` of `ℚ` lies in no finite place of `K`
above a finite place `p ≠ ℓ` of `ℚ`. -/
theorem natCast_pow_not_mem_of_liesOver {p ℓ : FinitePlace ℚ} (hℓp : ℓ ≠ p) {q : ℕ}
    (hq : q.Prime) (hqℓ : (q : 𝓞 ℚ) ∈ ℓ.asIdeal) (v : FinitePlace K)
    (hv : v.asIdeal.LiesOver p.asIdeal) (k : ℕ) : ((q ^ k : ℕ) : 𝓞 K) ∉ v.asIdeal := by
  intro hk
  rw [Nat.cast_pow] at hk
  have hqv : ((q : ℕ) : 𝓞 K) ∈ v.asIdeal := v.isPrime.mem_of_pow_mem k hk
  have hqp : (q : 𝓞 ℚ) ∈ p.asIdeal := by
    rw [Ideal.mem_of_liesOver v.asIdeal p.asIdeal, map_natCast]
    exact hqv
  exact hℓp (eq_of_prime_natCast_mem hq hqℓ hqp)

/-- A finite place of `K` lies over at most one finite place of `ℚ`. -/
theorem eq_of_liesOver (w : FinitePlace K) {p p' : FinitePlace ℚ}
    (h : w.asIdeal.LiesOver p.asIdeal) (h' : w.asIdeal.LiesOver p'.asIdeal) : p = p' :=
  HeightOneSpectrum.ext (h.over.trans h'.over.symm)

/-- For finitely many finite sets of finite places of `K`, there is a finite set `S₀` of finite
places of `ℚ` such that no place of `K` above a place outside `S₀` belongs to any of them. -/
theorem exists_finset_not_liesOver {κ : Type*} [Finite κ] (S : κ → Finset (FinitePlace K)) :
    ∃ S₀ : Finset (FinitePlace ℚ), ∀ p : FinitePlace ℚ, p ∉ S₀ →
      ∀ (v : AdelicFunctoriality.FinitePlacesAbove K p) (c : κ), v.1 ∉ S c := by
  have hfin : (⋃ c, ⋃ w ∈ (S c : Set (FinitePlace K)),
      {p : FinitePlace ℚ | w.asIdeal.LiesOver p.asIdeal}).Finite :=
    Set.finite_iUnion fun c => (S c).finite_toSet.biUnion fun w _ =>
      Set.Subsingleton.finite fun _ hp _ hp' => eq_of_liesOver w hp hp'
  refine ⟨hfin.toFinset, fun p hp v c hv => hp ?_⟩
  rw [Set.Finite.mem_toFinset]
  exact Set.mem_iUnion.2 ⟨c, Set.mem_iUnion₂.2 ⟨v.1, hv, v.2⟩⟩

/-- An integer outside a finite place `v` of `K` is a unit on every scheme over the localization
`O_(v)`. -/
theorem isUnit_natCast_of_valuationSubringAtPrime {K : Type} [Field K] [NumberField K]
    (v : FinitePlace K) {Y : Scheme.{0}}
    (f : Y ⟶ Spec (CommRingCat.of (v.valuationSubringAtPrime K))) {n : ℕ}
    (hn : (n : 𝓞 K) ∉ v.asIdeal) : IsUnit (n : Γ(Y, ⊤)) := by
  have h₁ : IsUnit (n : v.valuationSubringAtPrime K) := by
    simpa only [map_natCast] using
      Langlands.AlgebraicGeometry.isUnit_algebraMap_valuationSubringAtPrime K v hn
  have h₂ := (h₁.map (Scheme.ΓSpecIso
    (CommRingCat.of (v.valuationSubringAtPrime K))).inv.hom).map f.appTop.hom
  simpa only [map_natCast] using h₂

end Langlands.Global

namespace Langlands.Coefficients.AdicSystem

/-- An element `m` of `I` gives `m ^ n` killing the reduction of a module modulo `I ^ n`. -/
theorem powerReduction_nsmul_id_eq_zero {R : Type} [CommRing R] (I : Ideal R) (m : ℕ)
    (hm : (m : R) ∈ I) (n : ℕ) (M : ModuleCat.{0} R) :
    (m ^ n) • 𝟙 ((powerReduction I n).obj M) = 0 := by
  ext x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (I ^ n • ⊤ : Submodule R M) x
  change (m ^ n) • (Submodule.Quotient.mk y : M ⧸ (I ^ n • ⊤ : Submodule R M)) = 0
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ← Nat.cast_smul_eq_nsmul R,
    Nat.cast_pow]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hm n) Submodule.mem_top

end Langlands.Coefficients.AdicSystem

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open Langlands.Cohomology EtaleInverseImage
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.FiniteEtale

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

set_option hygiene false in
local notation "component" => componentCMBase D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
set_option hygiene false in
local notation "pointAt" => cmUniversalComponentPoint D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
set_option hygiene false in
local notation "representativeAt" => cmUniversalRepresentative D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor

section Components

variable {U : SmallCMLevel D}
  (rep : CMLevelRepresentation D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor U)

/-- A represented CM level has finitely many connected components. -/
theorem cmLevelRepresentation_finite_connectedComponents :
    Finite (_root_.ConnectedComponents rep.base.obj.left) := by
  have : IsProper rep.base.obj.hom := IsHProjective.isProper rep.projective
  have : CompactSpace rep.base.obj.left :=
    QuasiCompact.compactSpace_of_compactSpace rep.base.obj.hom
  have : DiscreteTopology (_root_.ConnectedComponents rep.base.obj.left) := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro c
    obtain ⟨p, rfl⟩ := _root_.ConnectedComponents.surjective_coe c
    rw [← _root_.ConnectedComponents.isQuotientMap_coe.isOpen_preimage,
      connectedComponents_preimage_singleton]
    exact Langlands.AlgebraicGeometry.locallyNoetherianConnectedComponentOpen_proof _ p
  exact finite_of_compact_of_discrete

/-- Every connected component of a represented CM level is smooth and proper over `F`. -/
theorem cmLevelRepresentation_component_smooth_proper
    (c : _root_.ConnectedComponents rep.base.obj.left) :
    Smooth (component rep.base c).obj.hom ∧ IsProper (component rep.base c).obj.hom := by
  have : IsOpenImmersion (componentι rep.base.obj.left c) := componentιOpenImmersion _ _
  have : IsClosedImmersion (componentι rep.base.obj.left c) :=
    componentι_isClosedImmersion _ c
  have hs : Smooth (componentι rep.base.obj.left c ≫ rep.base.obj.hom) :=
    MorphismProperty.comp_mem @Smooth _ _ inferInstance rep.smooth
  have hp : IsProper (componentι rep.base.obj.left c ≫ rep.base.obj.hom) :=
    MorphismProperty.comp_mem @IsProper _ _ inferInstance
      (IsHProjective.isProper rep.projective)
  exact ⟨hs, hp⟩

end Components

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

set_option hygiene false in
local notation "chosen" => chosenCMLevelRepresentation D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})

section Extension

variable (U : SmallCMLevel D)
  (hRigid : CMGeometricCoarseRigidity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility h htor U.obj)
  (ℓ : Global.FinitePlace ℚ) (m : ℕ) (hm : m ≠ 0) (k : ℕ)

set_option hygiene false in
local notation "torsor" => cmHarrisCoefficientTorsor D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U existence geometry hRigid
  ρ ℓ m hm k

/-- **Extension of the coefficient torsor to a model of a component.** Let `c` be a connected
component of the level `U` and `j` exhibit it as the generic fibre of a smooth scheme `𝒳` over
the localization `O_(v)` of `F` at a finite place `v` not containing the prime of `ℓ`, and
suppose the chosen representative abelian scheme on `c` is the base change along `j` of an
abelian scheme over `𝒳`. Then the restriction to `c` of Harris's coefficient torsor at `ℓ` is the
pullback along `j` of a finite geometric torsor on `𝒳`. -/
theorem exists_cmHarrisCoefficientTorsor_component_extension
    (c : _root_.ConnectedComponents ((chosen) U).base.obj.left) {v : Global.FinitePlace F}
    (hv : ∀ n : ℕ,
      (((Rat.HeightOneSpectrum.primesEquiv ℓ).val ^ n : ℕ) : 𝓞 F) ∉ v.asIdeal)
    {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (CommRingCat.of (v.valuationSubringAtPrime F))) [Smooth f]
    (j : (component ((chosen) U).base c).obj.left ⟶ 𝒳)
    (hj : IsPullback j (component ((chosen) U).base c).obj.hom f
      (Spec.map (CommRingCat.ofHom (algebraMap (v.valuationSubringAtPrime F) F))))
    (B : AbelianScheme 𝒳) :
    letI := auxiliaryStarRing D C
    ∀ _e : (baseChange j).obj B ≅ (representativeAt ((chosen) U) c).1.actionObj.abelianScheme,
    ∃ T : Action 𝒳.Etale (SmallCMResidualGroup D U (cmHarrisCoefficientLevel D ρ ℓ U m hm k)),
      IsFiniteGeometricTorsor 𝒳 T ∧
      Nonempty ((etaleTorsorPullbackFunctor j _).obj T ≅
        (etaleTorsorPullbackFunctor (componentι ((chosen) U).base.obj.left c) _).obj
          (torsor).val) := by
  let := auxiliaryStarRing D C
  intro e
  have : ConnectedSpace (component ((chosen) U).base c).obj.left :=
    inferInstanceAs (ConnectedSpace (componentScheme ((chosen) U).base.obj.left c))
  refine exists_torsor_extension_of_smooth_trait f hj (pointAt ((chosen) U) c).hom
    (pointAt ((chosen) U) c).finiteFibers (geometricFiberFinite _) _
    (IsFiniteGeometricTorsor.pullback (componentι ((chosen) U).base.obj.left c) (torsor).val
      (torsor).property) ?_
  intro τ hτ y
  have hfin : IsFinite (torsor).val.V.hom := (torsor).property.2.1
  have het : Etale (torsor).val.V.hom := (torsor).val.V.prop
  rw [cmHarrisCoefficientTorsor_hom] at hfin het
  have : IsFinite ((representedCMBaseTower D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor (chosen)).map
        (smallCMInclusion D (cmHarrisCoefficientLevel_le D ρ ℓ U m hm k))).hom.left := hfin
  have : Etale ((representedCMBaseTower D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor (chosen)).map
        (smallCMInclusion D (cmHarrisCoefficientLevel_le D ρ ℓ U m hm k))).hom.left := het
  obtain ⟨y₁, hy₁⟩ := exists_fiber_fixed_of_model_kernel D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor (chosen) U c ρ ℓ m hm k
    (geometricFiberFinite _) j B
    (fun n => Global.isUnit_natCast_of_valuationSubringAtPrime v f (hv n))
    (geometricFiberFinite _) τ hτ e.symm
  exact torsorCover_pullback_smul_eq_of_smul_eq (torsor).val (torsor).property _ _ _ _ τ y₁ hy₁ y

end Extension

/-- **Smooth proper models with extended torsion coefficients, from number-field models.**
If smooth proper schemes over number fields carrying an abelian scheme have smooth proper models
over rings of `S`-integers carrying an abelian scheme, then `CMHarrisGoodReductionModelsStatement`
holds. -/
theorem cmHarrisGoodReductionModels_of_numberFieldAbelianModel
    (U : SmallCMLevel D)
    (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      compatibility h htor U.obj)
    (hmodel : NumberFieldAbelianModelStatement.{0}) :
    CMHarrisGoodReductionModelsStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ existence geometry hRigid U := by
  intro _ _
  let := auxiliaryStarRing D C
  have := cmLevelRepresentation_finite_connectedComponents D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor ((chosen) U)
  have hmod : ∀ c : _root_.ConnectedComponents ((chosen) U).base.obj.left,
      ∃ S : Finset (Global.FinitePlace F), ∀ v : Global.FinitePlace F, v ∉ S →
        ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (CommRingCat.of (v.valuationSubringAtPrime F)))
          (j : (component ((chosen) U).base c).obj.left ⟶ 𝒳) (B : AbelianScheme 𝒳),
          Smooth f ∧ IsProper f ∧
          IsPullback j (component ((chosen) U).base c).obj.hom f
            (Spec.map (CommRingCat.ofHom (algebraMap (v.valuationSubringAtPrime F) F))) ∧
          Nonempty ((baseChange j).obj B ≅
            (representativeAt ((chosen) U) c).1.actionObj.abelianScheme) := by
    intro c
    have hsp := cmLevelRepresentation_component_smooth_proper D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor ((chosen) U) c
    have := hsp.1
    have := hsp.2
    exact exists_valuationSubringAtPrime_models hmodel (component ((chosen) U).base c).obj
      (representativeAt ((chosen) U) c).1.actionObj.abelianScheme
  choose S hS using hmod
  obtain ⟨S₀, hS₀⟩ := Global.exists_finset_not_liesOver S
  refine ⟨S₀, fun p hp v ℓ hℓ r => ?_⟩
  choose 𝒳 f j B hsm hpr hpb hB using fun c => hS c v.1 (hS₀ p hp v c)
  have hv : ∀ n : ℕ,
      (((Rat.HeightOneSpectrum.primesEquiv ℓ).val ^ n : ℕ) : 𝓞 F) ∉ v.1.asIdeal :=
    Global.natCast_pow_not_mem_of_liesOver hℓ (Rat.HeightOneSpectrum.prime_natGenerator ℓ)
      ((Global.natCast_mem_asIdeal_iff_natGenerator_dvd ℓ _).2 dvd_rfl) v.1 v.2
  have hext (c : _root_.ConnectedComponents ((chosen) U).base.obj.left) :=
    haveI := hsm c
    exists_cmHarrisCoefficientTorsor_component_extension D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry U
      (hRigid U) ℓ (harrisCoefficientPrime ℓ) (harrisCoefficientPrime_ne_zero ℓ) r.unop c hv
      (f c) (j c) (hpb c) (B c) (hB c).some
  choose T hT he using hext
  let P := cmHarrisCoefficientTorsor D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q U existence geometry (hRigid U) ρ ℓ (harrisCoefficientPrime ℓ)
    (harrisCoefficientPrime_ne_zero ℓ) r.unop
  have : Finite (SmallCMResidualGroup D U (cmHarrisCoefficientLevel D ρ ℓ U
      (harrisCoefficientPrime ℓ) (harrisCoefficientPrime_ne_zero ℓ) r.unop)) := P.property.1
  let hX := componentCoproductIsColimit ((chosen) U).base.obj.left
  let jtot := coproductModelMap hX j
  have hTtot := sigmaTorsor_isFiniteGeometricTorsor T hT
  let a := sigmaComparison hX T j jtot (ι_coproductModelMap hX j) P.val (fun c => (he c).some)
  let M := (cmHarrisCoefficientDiagram D ρ ℓ U (harrisCoefficientPrime ℓ)
    (harrisCoefficientPrime_ne_zero ℓ)).action r
  have : Finite M.V := cmHarrisCoefficientDiagram_finite D ρ ℓ U (harrisCoefficientPrime ℓ)
    (harrisCoefficientPrime_ne_zero ℓ) r
  refine ⟨∐ 𝒳, Sigma.desc f, jtot, (etaleAssociatedFunctor (∐ 𝒳) (sigmaTorsor T)).obj M,
    harrisCoefficientPrime ℓ ^ r.unop, FiniteCoproduct.smooth_sigmaDesc 𝒳 f hsm,
    FiniteCoproduct.isProper_sigmaDesc 𝒳 f hpr,
    isPullback_coproductModelMap hX j ((chosen) U).base.obj.hom _ f hpb,
    etaleAssociated_isFiniteLocallyConstant (sigmaTorsor T) hTtot M,
    etaleAssociated_nsmul_id_eq_zero (sigmaTorsor T) M _ ?_,
    Global.natCast_pow_not_mem_of_liesOver hℓ (harrisCoefficientPrime_prime ℓ)
      (harrisCoefficientPrime_mem ℓ) v.1 v.2 r.unop,
    ⟨etaleAssociatedInverseImageIso _ jtot (sigmaTorsor T) hTtot P.val P.property a M⟩⟩
  exact Langlands.Coefficients.AdicSystem.powerReduction_nsmul_id_eq_zero
    (harrisCoefficientScalarIdeal K ℓ (harrisCoefficientPrime ℓ)) (harrisCoefficientPrime ℓ)
    (Ideal.mem_span_singleton_self _) r.unop _

/-- Smooth proper models of the represented Harris CM level with extended torsion coefficients. -/
theorem cmHarrisGoodReductionModels
    (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      compatibility h htor U.obj)
    (U : SmallCMLevel D) :
    CMHarrisGoodReductionModelsStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ existence geometry hRigid U :=
  cmHarrisGoodReductionModels_of_numberFieldAbelianModel D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q ρ existence geometry U hRigid
    numberFieldAbelianModel.{0}

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
