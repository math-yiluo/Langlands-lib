import Langlands.Global.AdelicEisensteinWeakTermInducingSum
import Langlands.Global.AdelicNestedLeviFibreOrthogonality
import Langlands.Global.AdelicOnAxisEqualLeviInducingPart

/-! # Orthogonality of the sliced remainder of a weak Eisenstein term -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints AdelicSiegelFactors Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (fam.p fam.bot) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

attribute [local instance] isClosedImmersion_p

local notation "A" => AdelicGroupPoints F G
local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "low[" J "]" => fam.intrinsicStandardFamily J
local notation "KM[" J "]" => K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "rhoM[" J "]" => rho.restrict (fam.l J ≫ fam.p J)
local notation "hsM[" J "]" => fam.leviSmooth J
local notation "hcM[" J "]" => adelicDifferentialCommutator_of_smooth F (fam.M J) (fam.leviSmooth J)
local notation "Param[" P "]" => ComplexCharacterParameter F (fam.P P)

private local instance slicedRemainderAffineHom (J : Idx) : IsAffineHom (fam.M J).X.hom :=
  (fam.isCompatible J).levi.isConnectedReductive.isAffineHom
private local instance slicedRemainderAffine (J : Idx) : IsAffine (fam.M J).X.left := fam.affineM J
private local instance slicedRemainderFinite (J : Idx) : LocallyOfFiniteType (fam.M J).X.hom :=
  fam.finiteTypeM J

/-- The remainder in any square-integrable twist decomposition of a continued
weak Eisenstein term is orthogonal after every normalized outer Levi restriction.
The assertion is pointwise in the split and compact variables of the outer slice. -/
def EisensteinSlicedWeakRemainderOrthogonalityStatement : Prop :=
  EisensteinWeakBruhatConstantTermStatement → EisensteinImaginaryContinuationStatement →
  ProperEisensteinNormOneOrthogonalityStatement →
  0 < N → IsClosedSubgroup rho → IsMaximalCompactSubgroup F G K →
  (∀ J : Idx, IsMaximalCompactSubgroup F (fam.M J) (KM[J])) →
  IsPositiveTorusCompatible F G fam.T fam.i fam.ν fam.T (𝟙 fam.T) K →
  ∀ (P : Idx) (φ : A → ℂ),
    IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc (fam.p P) (fam.iU P) (fam.l P) φ →
  ∀ (hKP : IsIwasawaCompact (fam.p P) K)
    (r : ParabolicRootPresentation (fam.p P) (fam.l P) (fam.a P))
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus (fam.A P).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (E : Param[P] → A → ℂ) (DE : Set Param[P]),
    range (imaginaryParameter F (fam.P P)) ⊆ DE →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE) →
    (∃ R, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hKP.eisensteinSeries φ lam) →
  ∀ (hKM : ∀ J : Idx, IsIwasawaCompact ((low[J]).p (low[J]).bot) (KM[J]))
    (J : Idx) (x : RealCharacterParameter F (fam.P P)) (I : Idx) (hI : I ≤ J)
    (χ : A → ℂ) (s : Finset Param[I]) (v : Param[I] → A → ℂ),
    fam.IsWeakConstantTerm hsmooth Kinf rho I (E (imaginaryParameter F (fam.P P) x)) χ →
    fam.IsSquareIntegrableTwistDecomposition rho hsmooth hcalc (fam.isIwasawaCompact_index hK I) χ s v →
    ∀ (y : fam.relativeSimpleRoots J → ℝ) (k : K),
      (low[J]).IsSquareIntegrableOrthogonal (KM[J]) (hKM J).isCompact (rhoM[J]) (hsM[J]) (hcM[J])
        (fam.intrinsicStandardIndex J I hI) (fam.normalizedRelativeLeviSlice y k
          (χ - ∑ lam ∈ s, (fam.isIwasawaCompact_index hK I).parameterTwist (v lam) lam))

set_option maxHeartbeats 5500000 in
set_option synthInstance.maxHeartbeats 650000 in
theorem eisensteinSlicedWeakRemainderOrthogonality :
    fam.EisensteinSlicedWeakRemainderOrthogonalityStatement hK rho hsmooth hcalc := by
  classical
  intro hWB hCont hOrth hN hrho hMax hMaxM hPos P φ hφ hKP r hi hW hF hA hT E DE hDE hE hReg
    hKM J x I hI χ s v hχ hDec y k
  let hMin := fam.isIwasawaCompact_index hK (fam.indexOfSimpleRoots ∅)
  let hKI := fam.isIwasawaCompact_index hK I
  obtain ⟨b⟩ := fam.nonempty_standardBruhatConstantTermData P I
  obtain ⟨term, D, hD, hTerm, ⟨Rt, hRt⟩, hWeak⟩ := hWB F G fam P I b K hKP hMin hMax hMaxM
    rho hsmooth hrho φ hφ r hA hT E DE hDE hE hReg
  let lam := imaginaryParameter F (fam.P P) x
  let strict := Finset.univ.filter (fun w : b.FullSourceIndex => b.targetIndex w.val ≠ I)
  obtain ⟨m, u, mu, hu, hSum⟩ := fam.weakBruhatInducingSum hK rho hsmooth hcalc b hKP r hA hT
    hMax hrho φ hφ term D hD hTerm ⟨Rt, hRt⟩ lam (mem_range_self x)
  have hRem : χ - (∑ i, hKI.parameterTwist (u i) (mu i)) = ∑ w ∈ strict, term w lam := by
    rw [hχ.unique (hWeak x).2, hSum, add_sub_cancel_left]
  have hStrict (w : b.FullSourceIndex) (hw : w ∈ strict) : b.targetIndex w.val < I :=
    b.targetIndex_lt_of_not_equal w (Finset.mem_filter.mp hw).2
  have hOrthG (w : b.FullSourceIndex) (hw : w ∈ strict) :
      fam.IsSquareIntegrableOrthogonal K hK.isCompact rho hsmooth hcalc I (term w lam) :=
    onAxisProperTargetBruhatFromEisenstein hCont intertwiningSquareIntegrableExpansion hOrth
      F G fam K hK hMax hMaxM hPos rho hN hrho hsmooth hcalc P I φ hφ b w (hStrict w hw)
      r hi hW hF hA hT (term w) D hD (hTerm w) ⟨Rt, fun z hz => hRt z hz w⟩
      (fun z => ((hWeak z).1 w).1) x
  have hRemOrth : fam.IsSquareIntegrableOrthogonal K hK.isCompact rho hsmooth hcalc I
      (χ - ∑ i, hKI.parameterTwist (u i) (mu i)) := by
    rw [hRem]
    exact (fam.squareIntegrableOrthogonalSubmodule I hK.isCompact rho hsmooth hcalc).sum_mem hOrthG
  have hUniq := IsSquareIntegrableTwistDecomposition.twistSum_eq fam rho hsmooth hcalc
    hKI hDec Finset.univ mu u (fun i _ => hu i) hRemOrth
  rw [hUniq, hRem, fam.normalizedRelativeLeviSlice_finsetSum]
  let L := fam.intrinsicStandardIndex J I hI
  have hMaxL := (fam.intrinsicStandardCompact J hK hMaxM hPos).2.2.1 L
  apply ((low[J]).squareIntegrableOrthogonalSubmodule L (hKM J).isCompact (rhoM[J]) (hsM[J]) (hcM[J])).sum_mem
  intro w hw
  have hFib := fam.properBruhatNormOneFibrePairings I rho hsmooth hcalc b hK hKP r hA hT
    hCont hOrth intertwiningSquareIntegrableExpansion hMax (hMaxM I) (hKM I) hrho φ hφ w
    (hStrict w hw) (term w) D hD (hTerm w) ⟨Rt, fun z hz => hRt z hz w⟩ x
  exact fam.nestedLeviFibreOrthogonality hI rho hsmooth hN hrho hMax (hMaxM J) (hMaxM I) hMaxL
    (term w lam) (b.splitWeylCharacter w.val lam) ((hWeak x).1 w).1 ((hWeak x).1 w).2 hFib y k

end Langlands.Global.StandardParabolicFamily
