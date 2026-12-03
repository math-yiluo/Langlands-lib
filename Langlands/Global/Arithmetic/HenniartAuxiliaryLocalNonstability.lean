import Langlands.Global.Arithmetic.CyclicFiniteLocalNormKernel
import Langlands.ClassFieldTheory.Local.FiniteArtinTransport
import Langlands.Global.Arithmetic.AuxiliaryWeilTwistObstruction
import Langlands.Global.Arithmetic.AuxiliaryCompletionWeil
import Langlands.Global.Arithmetic.AuxiliaryInductionTransport
import Langlands.Global.Arithmetic.AuxiliaryWitnessedInduction
import Langlands.Global.Arithmetic.HenniartCompletionConjugation
import Langlands.Global.Arithmetic.HenniartHarrisDatumStatement
import Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement
import Langlands.Global.Arithmetic.HarrisUniquePlace
import Langlands.Automorphic.AssociatedCentralCharacterProof
import Langlands.Global.Factors.CompletionReciprocityTransport
import Langlands.Global.Factors.RelativeWeilLocalHecke
import Langlands.Global.Factors.WeakInductionPairLogLimitProof
import Langlands.ClassFieldTheory.Local.CommonClosureGeometricProof
import Langlands.VirtualRepresentation.Global.RelativeWeilLocalRestrictionProof

/-! # Local non-stability at the auxiliary place -/

noncomputable section

set_option autoImplicit false

universe uK uW uP

namespace Langlands.Global

open NumberField CompletionPadic AdelicFunctoriality Weil.Local LocalClassField
open LocalFactor.CommonClosure VirtualRepresentation
open scoped AdelicFunctoriality.FiniteExtension

section NormKernel

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (v : FinitePlace F)

/-- Read a finite component on the identified p-adic field. -/
private def characterOnField (ι : FiniteCompletion F v ≃+* K.Carrier)
    (hι : letI := K.canonicalTopologicalData.topology; Continuous ι.symm)
    (η : HeckeCharacter F) : Correspondence.QuasiCharacter K :=
  letI := K.canonicalTopologicalData.topology
  (η.finiteComponent v).comp ⟨Units.map ι.symm.toRingHom.toMonoidHom, hι.units_map⟩

/-- A compatible completion square transports the actual local norm kernel. -/
private theorem characterOnField_ker_eq_normSubgroup
    [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)]
    (w : FinitePlace E) [w.asIdeal.LiesOver v.asIdeal]
    (T : Extension K) (ι : FiniteCompletion F v ≃+* K.Carrier)
    (hι : letI := K.canonicalTopologicalData.topology; Continuous ι.symm)
    (κ : FiniteCompletion E w ≃+* T.field)
    (hsq : ∀ x : FiniteCompletion F v,
      κ (FiniteExtension.completionMap v w x) = algebraMap K.Carrier T.field (ι x))
    (η : HeckeCharacter F) (hη : η.HasNormKernel E) :
    letI := K.canonicalTopologicalData.topology
    (characterOnField K v ι hι η).toMonoidHom.ker = normSubgroup K.Carrier T.field := by
  let := K.canonicalTopologicalData.topology
  have hcomp : (algebraMap K.Carrier T.field).comp ι.toRingHom =
      κ.toRingHom.comp (algebraMap (FiniteCompletion F v) (FiniteCompletion E w)) :=
    RingHom.ext fun x => (hsq x).symm
  ext a
  let b := (Units.mapEquiv ι.toMulEquiv).symm a
  have hmem : b ∈ normSubgroup (FiniteCompletion F v) (FiniteCompletion E w) ↔
      a ∈ normSubgroup K.Carrier T.field := by
    rw [← FiniteArtinTransport.mem_normSubgroup_map_iff ι κ hcomp,
      MulEquiv.apply_symm_apply]
  change b ∈ (η.finiteComponent v).toMonoidHom.ker ↔ _
  rw [HeckeCharacter.finiteComponent_ker_eq_localNorm v w hη]
  exact hmem

end NormKernel

section WeilObstruction

open GeneralPosition ExactGrothendieckGroup ClassFieldTheory.Global.RelativeWeilGroup
open LocalFactor.RankOne

set_option maxHeartbeats 1000000 in
/-- The auxiliary induction in the actual completion tower changes under the
finite component of the cyclic norm-kernel character. -/
private theorem auxiliaryCompletionTwist_ne
    {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p) (B : Extension K)
    (T : LocalFiniteAbelianExtension K)
    {F D E : Type} [Field F] [NumberField F] [Field D] [NumberField D]
    [Field E] [NumberField E] [Algebra F D] [Algebra F E]
    [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)]
    (v : FinitePlace F) (u : FinitePlace D) [u.asIdeal.LiesOver v.asIdeal]
    (w : FinitePlace E) [w.asIdeal.LiesOver v.asIdeal] (hv : residuePrime v = p)
    (ι : FiniteCompletion F v ≃+* K.Carrier)
    (hιs : letI := K.canonicalTopologicalData.topology; Continuous ι.symm)
    (b : FiniteCompletion D u ≃+* B.field)
    (hb : ∀ a : FiniteCompletion F v, b (FiniteExtension.completionMap v u a) =
      algebraMap K.Carrier B.field (ι a))
    (κ : FiniteCompletion E w ≃+* T.field)
    (hκ : ∀ a : FiniteCompletion F v, κ (FiniteExtension.completionMap v w a) =
      algebraMap K.Carrier T.field (ι a))
    (e : ReciprocityFamily K) (he : NormalizedReciprocity K e) (χs : FieldCharacter K B)
    (hstab : HasExactWeilStabilizerOver K B (abelianIntermediateExtension K T)
      (weilCharacter K e B χs))
    (hnot : ¬ (abelianIntermediateExtension K T).field ≤ B.field)
    (ξ : HeckeCharacter D)
    (hξ : ∀ a : (FiniteCompletion D u)ˣ,
      ξ.finiteComponent u a = χs (Units.map b.toRingHom.toMonoidHom a))
    (η : HeckeCharacter F) (hη : η.HasNormKernel E) :
    ∃ (eu : ReciprocityCandidate (towerPadicField v u))
      (ev : ReciprocityCandidate (padicField v)),
      GeometricWeilReciprocityRelation (towerPadicField v u)
        (towerPadicField v u).canonicalTopologicalData eu ∧
      GeometricWeilReciprocityRelation (padicField v) (padicField v).canonicalTopologicalData ev ∧
      let x := continuousInduceAlong (completionWeilMap v u)
        (extensionWeilMap_isOpenEmbedding _ _ _)
        (characterClass.{0, uW} (LocalFactor.RankOne.weilCharacter (towerPadicField v u) eu
          (quasicharacterAt u (residuePrime_eq v u) (ξ.finiteComponent u))))
      continuousTwist (LocalFactor.RankOne.weilCharacter (padicField v) ev
        (quasicharacterBase v (η.finiteComponent v))) x ≠ x := by
  subst p
  let C := padicField v
  let Dv := towerPadicField v u
  let := C.algebra
  let := Dv.algebra
  have hιs' : letI := K.canonicalTopology; Continuous ι.symm := by
    rw [← K.canonicalTopologicalData_topology]
    exact hιs
  let f := completionAlgEquivOfContinuous v K rfl ι hιs'
  let j := completionPadicAlgHom v u
  let g := j.comp f.toAlgHom
  let := extensionWeilMap_range_finiteIndex K Dv g
  let μu := quasicharacterAt u (residuePrime_eq v u) (ξ.finiteComponent u)
  let μv := quasicharacterBase v (η.finiteComponent v)
  let ν := characterOnField K v ι hιs η
  let eu := extensionReciprocityCandidate K Dv g e
  let eK := Correspondence.baseReciprocityCandidate K e
  have hg (a : K.Carrier) : b (g a) = algebraMap K.Carrier B.field a := by
    change b (FiniteExtension.completionMap v u (ι.symm a)) = _
    rw [hb, ι.apply_symm_apply]
  obtain ⟨ev, hev, -⟩ := geometricWeilReciprocityExistenceUniqueness _ C C.canonicalTopologicalData
  have heu : GeometricWeilReciprocityRelation Dv Dv.canonicalTopologicalData eu :=
    (commonClosureGeometricProof.{uK, 0} _ K e he).2 Dv g
  have heK : GeometricWeilReciprocityRelation K K.canonicalTopologicalData eK :=
    (commonClosureGeometricProof.{uK, 0} _ K e he).1 eK
      (Correspondence.baseReciprocityCandidate_spec K e)
  refine ⟨eu, ev, heu, hev, ?_⟩
  obtain ⟨eK', heK', hrec⟩ := exists_geometric_extensionWeilEquiv K C f ev hev
  obtain ⟨ec, -, huniq⟩ :=
    geometricWeilReciprocityExistenceUniqueness _ K K.canonicalTopologicalData
  have heq : eK' = eK := (huniq eK' heK').trans (huniq eK heK).symm
  rw [heq] at hrec
  let ηK := LocalFactor.RankOne.weilCharacter K eK ν
  let ηv := LocalFactor.RankOne.weilCharacter C ev μv
  let α₀ := extensionWeilEquiv K C f
  have hηv (y : localWeilGroup C) : ηv y = ηK (α₀ y) := by
    change η.finiteComponent v (LocalFactor.RankOne.reciprocityUnits C ev y) =
      η.finiteComponent v (Units.map ι.symm.toRingHom.toMonoidHom
        (LocalFactor.RankOne.reciprocityUnits K eK (α₀ y)))
    congr 1
    apply Units.ext
    change (LocalFactor.RankOne.reciprocityUnits C ev y : C.Carrier) =
      ι.symm (LocalFactor.RankOne.reciprocityUnits K eK (α₀ y) : K.Carrier)
    rw [hrec y]
    exact (ι.symm_apply_apply _).symm
  obtain ⟨σ, hσ⟩ := exists_extensionWeilEquiv_comp_eq_conjugation K C Dv f j
  let α := (galoisConjugationWeil K σ).trans α₀.symm
  have hα (y : localWeilGroup Dv) :
      α (extensionWeilMap K Dv g y) = completionWeilMap v u y := by
    apply α₀.injective
    change α₀ (α₀.symm (galoisConjugationWeil K σ (extensionWeilMap K Dv g y))) =
      α₀ (extensionWeilMap C Dv j y)
    rw [α₀.apply_symm_apply, hσ]
    rfl
  have htw : ηv.comp (α : localWeilGroup K →ₜ* localWeilGroup C) = ηK := by
    apply DFunLike.ext
    intro y
    change ηv (α₀.symm (galoisConjugationWeil K σ y)) = ηK y
    rw [hηv, α₀.apply_symm_apply]
    exact character_galoisConjugationWeil K ηK σ y
  have hInd := continuousInduce_characterClass_eq_extensionWeilMap.{uK, 0, uW}
    K Dv g B b hg e he χs μu hξ
  have hker := characterOnField_ker_eq_normSubgroup K v w
    (abelianIntermediateExtension K T) ι hιs κ hκ η hη
  let χu := LocalFactor.RankOne.weilCharacter Dv eu μu
  let x := continuousInduceAlong (completionWeilMap v u)
    (extensionWeilMap_isOpenEmbedding _ _ _) (characterClass.{0, uW} χu)
  change continuousTwist ηv x ≠ x
  intro hx
  have htransport := continuousTransport_continuousRestrict_induceAlong
    α (completionWeilMap v u) (extensionWeilMap K Dv g)
    (extensionWeilMap_isOpenEmbedding _ _ _) (extensionWeilMap_isOpenEmbedding _ _ _)
    hα (characterClass.{0, uW} χu)
  change continuousTransport (continuousRestrict (α : localWeilGroup K →ₜ* localWeilGroup C) x) =
    continuousInduceAlong (extensionWeilMap K Dv g)
      (extensionWeilMap_isOpenEmbedding _ _ _) (characterClass.{0, uW} χu) at htransport
  have hy := congrArg (fun z => continuousTransport.{uK, uW, max uK uW}
    (continuousRestrict (α : localWeilGroup K →ₜ* localWeilGroup C) z)) hx
  change continuousTransport
      (continuousRestrict (α : localWeilGroup K →ₜ* localWeilGroup C) (continuousTwist ηv x)) =
    continuousTransport (continuousRestrict (α : localWeilGroup K →ₜ* localWeilGroup C) x) at hy
  rw [continuousRestrict_continuousTwist, continuousTransport_continuousTwist,
    htw, htransport, ← hInd] at hy
  exact auxiliaryWeilTwistObstruction.{uK, uW} K B T e he χs ν hker hnot hstab hy

end WeilObstruction

open Automorphic ClassFieldTheory.Global ClassFieldTheory.Global.RelativeWeilGroup GeneralPosition

/-- In the auxiliary-place configuration with joint-closure exact stabilizer,
noncontainment of the cyclic completion in the inducing field precludes a
supercuspidal component stable under the local norm-kernel twist. -/
def HenniartAuxiliaryLocalNonstabilityStatement : Prop :=
  AssociatedSupercuspidalInductionTCStatement.{0, uW, uP, uP} →
  ∀ {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p) (B T : Extension K)
    [IsGalois K.Carrier T.field] [IsCyclic (T.field ≃ₐ[K.Carrier] T.field)]
    {F D E Lg L : Type} [Field F] [NumberField F] [Field D] [NumberField D]
    [Field E] [NumberField E] [Field Lg] [NumberField Lg] [Field L] [NumberField L]
    [IsCMField F] [IsCMField D] [IsCMField Lg] [CompactSpace (AdeleQuotient F)]
    [Algebra F D] [Algebra F E] [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)]
    [Algebra F Lg] [Algebra D Lg]
    [Algebra F L] [Algebra D L] [IsScalarTower F D L] [IsGalois F L]
    (c : FundamentalClass.ClassFamily.{0}), IsArithmeticClassFamily c →
    ∀ (K₀ : IntermediateField ℚ F) (P Ps : Harris.PlaceDatum K B F D Lg)
      (φ : FiniteCompletion D P.v' ≃+* B.field)
      (φs : FiniteCompletion D Ps.v' ≃+* B.field)
      (θ : (Lg ≃ₐ[F] Lg) ≃*
        ((galoisClosure K B).field ≃ₐ[K.Carrier] (galoisClosure K B).field)),
      Harris.IsPairedPlaceConfiguration K₀ P Ps φ φs θ →
      ∀ (w : FinitePlacesAbove E Ps.v) (κ : FiniteCompletion E w.1 ≃+* T.field),
        (∀ a : FiniteCompletion F Ps.v,
          κ (FiniteExtension.completionMap Ps.v w.1 a) =
            algebraMap K.Carrier T.field (Ps.iso a)) →
        ¬ T.field ≤ B.field →
        ∀ (e : ReciprocityFamily K) (χ χs : FieldCharacter K B),
          NormalizedReciprocity K e →
          HasExactWeilStabilizerOver K B T (weilCharacter K e B χs) →
          ∀ (ξ : HeckeCharacter D), Harris.IsProposition48ExactStabilizerSpacedDatum e χ χs K₀ P Ps ξ →
            ∀ {r : ℕ} (π : CuspidalOperatorRealization.IsoClass F r),
              π.IsWeakAutomorphicInductionOf.{0, 0, uP} ξ →
              ∀ (η : HeckeCharacter F), η.HasNormKernel E →
                ∀ S : CuspidalOperatorRealization F r, S.isoClass = π →
                  ¬ S.HasTwistStableSupercuspidalComponent.{0, uP} η Ps.v

set_option maxHeartbeats 1000000 in
/-- Compare the original and determinant-twisted witnessed inductions at the
auxiliary place and apply the Weil twist obstruction there. -/
theorem henniartAuxiliaryLocalNonstability :
    HenniartAuxiliaryLocalNonstabilityStatement.{uK, uW, uP} := by
  intro hasi p _ K B T _ _ F D E Lg L _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ c hc K₀ P Ps φ φs θ hconf w κ hκ hnot e χ χs he hstab ξ hdatum
    r π hπ η hη
  let Tab : LocalFiniteAbelianExtension K :=
    ⟨{ toIntermediateField := T.field }, IsCyclic.isMulCommutative⟩
  let : w.1.asIdeal.LiesOver Ps.v.asIdeal := w.2
  obtain ⟨hST, -, -, -, -, -, -, -, -, hplaces, hlocal, -, -, -, -, -, -, hφs, hφsT⟩ := hconf
  let : IsScalarTower F D Lg := hST
  have hPs : Ps ∈ [P, Ps] := by simp
  have hPsv : Ps.v ∈ [P.v, Harris.conjPlace F P.v, Ps.v, Harris.conjPlace F Ps.v] := by simp
  have hp := residuePrime_eq_of_natCast_mem Ps.v (hplaces Ps.v hPsv).1
  let : Subsingleton (FinitePlacesAbove D Ps.v) :=
    Harris.finitePlacesAbove_subsingleton (L := Lg) Ps.v (hplaces Ps.v hPsv).2
  have hιs : letI := K.canonicalTopologicalData.topology; Continuous Ps.iso.symm := by
    rw [K.canonicalTopologicalData_topology]
    exact (hlocal Ps hPs).2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, hconj, -, hcomp⟩ := hdatum.1
  have hξ (a : (FiniteCompletion D Ps.v')ˣ) :
      ξ.finiteComponent Ps.v' a = χs (Units.map φs.toRingHom.toMonoidHom a) :=
    hcomp a _ (hφsT a)
  obtain ⟨eu, ev, heu, hev, hne⟩ := auxiliaryCompletionTwist_ne.{uK, uW}
    K B Tab Ps.v Ps.v' w.1 hp Ps.iso hιs φs hφs κ hκ e he χs hstab hnot ξ hξ η hη
  exact RelativeGlobal.no_stableSupercuspidalComponent_of_inducedWeil (L := L)
    localRelativeWeilMapExistence localInducedRestriction
    associatedCentralCharacter hasi hc
    ξ hreg hconj π hπ Ps.v Ps.v' eu heu ev hev η
    (WeakInductionPairLog.isUnitary_of_hasFiniteOrder hη.hasFiniteOrder) hne

end Langlands.Global
