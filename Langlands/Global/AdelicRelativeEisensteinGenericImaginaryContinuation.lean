import Langlands.Global.AdelicEisensteinGenericImaginaryContinuation
import Langlands.Global.AdelicRelativeEisensteinHolomorphyAutomorphyReduction
import Langlands.Global.AdelicParabolicSliceAutomorphyProof
import Langlands.Global.AdelicNestedParabolicParameterRestriction
import Langlands.Global.AdelicSymmetricFamilyDensity
import Langlands.Global.AdelicEisensteinConvolutionIdentity
import Langlands.Automorphic.GroupSchemePositiveMatrixEmbedding

/-! # Relative Eisenstein continuation on a dense imaginary domain

Apply generic holomorphy of ordinary Eisenstein series to finitely many normalized slices on the
outer Levi. The common domain of holomorphy pulls back to an open dense set of real parameters
under the imaginary parameter map. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

attribute [local instance] relativeImaginaryIsAffineHomLevi relativeImaginaryMonoSplit
  relativeImaginaryFintypeWeyl relativeImaginaryMonoRoot

local notation "root[" sfam "," L "]" =>
  (⟨⟨(sfam).T, (sfam).i, (sfam).ν, (L).val, (sfam).f L⟩, (sfam).isCompatible L⟩ :
    ParabolicRootPresentation ((sfam).p L) ((sfam).l L) ((sfam).a L))

/-- The relative Eisenstein series of an automorphic inducing form has a pointwise meromorphic
continuation whose domain of holomorphy meets the imaginary parameters in an open dense set.
It agrees with the absolutely convergent relative series in the intrinsic regular region and
takes automorphic values at all parameters in its domain of holomorphy. -/
def RelativeEisensteinGenericImaginaryContinuationStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (L J : StandardIndex F G fam.i fam.ν) (hLJ : L ≤ J)
    (t : StandardParabolicFamily.NestedLeviParabolic fam L J)
    (K : Subgroup (AdelicGroupPoints F G)) (hKL : IsIwasawaCompact (fam.p L) K),
    IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K →
    IsMaximalCompactSubgroup F G K →
    (∀ L', IsMaximalCompactSubgroup F (fam.M L')
      (K.comap (map F (fam.M L') G (fam.l L' ≫ fam.p L')).toMonoidHom)) →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom),
      IsClosedSubgroup rho →
    ∀ ψ : AdelicGroupPoints F G → ℂ,
      fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho L ψ →
    ∃ (E : ComplexCharacterParameter F (fam.P L) → AdelicGroupPoints F G → ℂ)
      (D : Set (ComplexCharacterParameter F (fam.P L))),
      (∀ {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P L)),
        IsOpen ((imaginaryParameter F (fam.P L) ∘ e) ⁻¹' D) ∧
          Dense ((imaginaryParameter F (fam.P L) ∘ e) ⁻¹' D)) ∧
      (∀ g, IsMeromorphicInCoordinatesOn (fun mu => E mu g) D) ∧
      (∃ R : ℝ, ∀ mu : ComplexCharacterParameter F (fam.P L),
        (root[fam.intrinsicStandardFamily J, fam.intrinsicStandardIndex J L hLJ]).IsRegularParameter
            ((fam.intrinsicStandardFamily J).isCompatible
              (fam.intrinsicStandardIndex J L hLJ)).splitComponent.1.isSplitSubtorus.1
            fam.maximalSplit.isSplitSubtorus.1 R (fam.intrinsicNestedParameterEquiv hLJ mu) →
          t.HasSummableRelativeSeries (hKL.parameterTwist ψ mu) ∧
          E mu = t.relativeEisensteinSeries (hKL.parameterTwist ψ mu)) ∧
      ∀ mu ∈ D,
        fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho J (E mu)

set_option maxHeartbeats 4000000 in
/-- Construct the generic relative continuation from ordinary continuations on the outer Levi. -/
theorem relativeEisensteinGenericImaginaryContinuation :
    RelativeEisensteinGenericImaginaryContinuationStatement := by
  classical
  intro F _ _ G _ _ _ fam L J hLJ t K hKL hKbot hKmax hKlevi N d rho hsmooth hrho ψ hψ
  have hbot : fam.indexOfSimpleRoots ∅ = fam.bot :=
    Subtype.ext (Langlands.Aubert.General.RationalPointFamily.rootSet_empty fam.i fam.ν)
  have hKbot' : IsIwasawaCompact (fam.p fam.bot) K := hbot ▸ hKbot
  have hKJ := fam.isIwasawaCompact_of_bot hKbot' J
  let M := fam.M J
  let mG := map F M G (fam.l J ≫ fam.p J)
  let KM := K.comap mG.toMonoidHom
  let t' := t.intrinsicPresentation hLJ
  let J' := fam.intrinsicStandardIndex J L hLJ
  let S := fam.intrinsicStandardFamily J
  let r : ParabolicRootPresentation t'.p t'.l (S.a J') := root[S, J']
  let hA := (S.isCompatible J').splitComponent.1.isSplitSubtorus.1
  let hT := fam.maximalSplit.isSplitSubtorus.1
  let : IsAffine t'.P.X.left := S.affineP J'
  let : IsClosedImmersion t'.p.hom.hom.left := S.isClosedImmersion_p J'
  let : IsClosedImmersion (t'.inclusion ≫ fam.p J).hom.hom.left := by
    rw [t'.inclusion_comp]
    exact fam.isClosedImmersion_p L
  let : IsClosedImmersion (fam.p L).hom.hom.left := fam.isClosedImmersion_p L
  let : IsAffine (fam.P J).X.left := fam.affineP J
  let : LocallyOfFiniteType (fam.P J).X.hom := fam.finiteTypeP J
  let : IsAffine M.X.left := fam.affineM J
  let : FiniteDimensional ℂ (ComplexCharacterParameter F (fam.P L)) :=
    finiteDimensional_complexCharacterParameter root[fam, L] fam.connectedReductive
  have hKMmax : IsMaximalCompactSubgroup F M KM := hKlevi J
  have hKM : IsIwasawaCompact t'.p KM := t.intrinsicPresentation_isIwasawaCompact hLJ hKbot' hKMmax
  have hK' : IsIwasawaCompact (t'.inclusion ≫ fam.p J) K := by
    rw [t'.inclusion_comp]
    exact hKL
  have htwist (mu : ComplexCharacterParameter F (fam.P L)) :
      hK'.parameterTwist ψ mu = hKL.parameterTwist ψ mu := by
    have key (p : fam.P L ⟶ G) (hp : p = fam.p L) (hpK : IsIwasawaCompact p K) :
        hpK.parameterTwist ψ mu = hKL.parameterTwist ψ mu := by
      subst p
      rfl
    exact key _ t'.inclusion_comp hK'
  have hrat : IsLeftInvariantUnder F G (rationalImage F (t'.inclusion ≫ fam.p J)) ψ := by
    rw [t'.inclusion_comp]
    exact fun x hx g => hψ.1 x (fam.rationalImage_le_parabolicQuotientSubgroup_of_le le_rfl hx) g
  let eC : ComplexCharacterParameter F (fam.P L) ≃ₗ[ℂ] ComplexCharacterParameter F t'.P :=
    fam.intrinsicNestedParameterEquiv hLJ
  have hπ (mu : ComplexCharacterParameter F (fam.P L)) :
      parameterRestrict (F := F) t'.ambientParabolicHom mu = eC mu := by
    have hamb : t'.ambientParabolicHom = fam.intrinsicNestedParabolicHom hLJ := by
      apply cancel_mono_of_left (fam.p L)
      rw [fam.intrinsicNestedParabolicHom_comp hLJ, ← t'.inclusion_comp]
      exact t'.ambientParabolicHom_comp =≫ fam.p J
    rw [hamb, ← fam.intrinsicNestedParameterEquiv_toLinearMap hLJ]
    rfl
  let resR := realCharacterParameterPullback (F := F) t'.ambientParabolicHom
  have hImag (x : RealCharacterParameter F (fam.P L)) :
      eC (imaginaryParameter F (fam.P L) x) = imaginaryParameter F t'.P (resR x) := by
    rw [← hπ]
    exact t'.ambientParabolicHom_imaginaryParameter x
  have hresR : Function.Bijective resR := by
    constructor
    · intro x y hxy
      apply imaginaryParameter_injective (fam.P L)
      apply eC.injective
      rw [hImag, hImag, hxy]
    · intro y
      refine ⟨realCharacterParameterPullback t'.innerParabolicProjection y, ?_⟩
      change (resR.comp (realCharacterParameterPullback t'.innerParabolicProjection)) y = y
      rw [show resR = realCharacterParameterPullback t'.ambientParabolicHom from rfl,
        ← realCharacterParameterPullback_comp, t'.ambientParabolicHom_comp_innerParabolicProjection,
        realCharacterParameterPullback_id, LinearMap.id_apply]
  let eR := LinearEquiv.ofBijective resR hresR
  -- A finite basis of normalized inducing slices on the outer Levi.
  obtain ⟨n, κ₀, c, -, hc⟩ := normalizedLeviSliceBasis (fam.p J) (fam.l J) hKmax ψ hψ.2.1 hψ.2.2.1
  let v (i : Fin n) (m : AdelicGroupPoints F M) := normalizedLeviValue (fam.p J) (fam.l J) ψ m (κ₀ i).val
  let rhoM := rho.restrict (fam.l J ≫ fam.p J)
  have hρM : IsClosedSubgroup rhoM := (fam.isClosedSubgroup_levi J).comp hrho
  let hsM := fam.leviSmooth J
  let calcM := adelicDifferentialCommutator_of_smooth F M hsM
  obtain ⟨_, rho', hN', hρ', htransfer⟩ :=
    exists_positiveMatrixEmbedding_of_isClosedSubgroup rhoM hρM hsM calcM
  have hv (i : Fin n) := t'.normalizedNestedLeviAutomorphy rho hsmooth hsM (KM := KM)
    hLJ hKmax hKbot' hKlevi hrho (fun _ hm => hm) ψ (κ₀ i) hψ
  have hcont (i : Fin n) := eisensteinGenericImaginaryContinuation t'.iU r hA hT hKM
    S.connectedReductive t'.unipotentRadical rho' hN' hρ' hsM calcM hKMmax (v i)
    ((htransfer _ _ _).mp (hv i))
  choose Ev Dv hEv hreg htrace using hcont
  choose Rc hRc using hreg
  let D := ⋂ i, eC ⁻¹' Dv i
  have hD : IsOpenDenseInCoordinates D := isOpenDenseInCoordinates_iInter_of_finite fun i =>
    ((hEv i 1).comp_linearEquiv eC).isOpenDenseInCoordinates
  have hDtrace {k : ℕ} (e : (Fin k → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P L)) :
      IsOpen ((imaginaryParameter F (fam.P L) ∘ e) ⁻¹' D) ∧
        Dense ((imaginaryParameter F (fam.P L) ∘ e) ⁻¹' D) := by
    let e' := e.trans eR
    have heq : (imaginaryParameter F (fam.P L) ∘ e) ⁻¹' D =
        ⋂ i, (imaginaryParameter F t'.P ∘ e') ⁻¹' Dv i := by
      ext x
      simp only [D, Set.mem_preimage, Set.mem_iInter, Function.comp_apply, hImag]
      rfl
    rw [heq]
    exact ⟨isOpen_iInter_of_finite fun i => (htrace i e').1,
      dense_iInter_of_isOpen (fun i => (htrace i e').1) fun i => (htrace i e').2⟩
  -- The ambient family is evaluated in an outer Iwasawa decomposition.
  choose u m κ hg using ParabolicSliceAutomorphy.exists_radical_levi_compact fam J hKJ
  let scale (g : AdelicGroupPoints F G) := parameterPower F (fam.P J)
    (halfModulusParameter F (fam.P J)) (map F M (fam.P J) (fam.l J) (m g))
  let E (mu : ComplexCharacterParameter F (fam.P L)) (g : AdelicGroupPoints F G) :=
    scale g * ∑ i, c (κ g) i * Ev i (eC mu) (m g)
  have hE (g : AdelicGroupPoints F G) : IsMeromorphicInCoordinatesOn (fun mu => E mu g) D := by
    apply UnitaryExponent.isMeromorphicInCoordinatesOn_mul_entire
      (c := fun _ => scale g) (fun _ _ => differentiable_const _)
    apply UnitaryExponent.isMeromorphicInCoordinatesOn_finsetSum Finset.univ hD
    exact fun i _ => UnitaryExponent.isMeromorphicInCoordinatesOn_mul_entire
      (c := fun _ => c (κ g) i) (fun _ _ => differentiable_const _)
      (((hEv i (m g)).comp_linearEquiv eC).mono' hD (Set.iInter_subset _ i))
  -- Both the continuation identity and summability hold past a common threshold.
  have hsum (i : Fin n) := eisensteinAbsoluteConvergence.exists_summable_eisensteinTerm
    r hA hT S.connectedReductive t'.unipotentRadical hKM rhoM hsM calcM hKMmax hρM (hv i)
  choose Rs hRs using hsum
  obtain ⟨R, hR⟩ := (Set.finite_range fun i : Fin n => max (Rc i) (Rs i)).bddAbove
  have hR' (i : Fin n) : max (Rc i) (Rs i) ≤ R := hR (Set.mem_range_self i)
  have hregular (mu : ComplexCharacterParameter F (fam.P L))
      (hmu : r.IsRegularParameter hA hT R (eC mu)) :
      t.HasSummableRelativeSeries (hKL.parameterTwist ψ mu) ∧
        E mu = t.relativeEisensteinSeries (hKL.parameterTwist ψ mu) := by
    have heval (g : AdelicGroupPoints F G) :
        Summable (fun z : t.RelativeCosets => hKL.parameterTwist ψ mu ((z.out : AdelicGroupPoints F G) * g)) ∧
          E mu g = t.relativeEisensteinSeries (hKL.parameterTwist ψ mu) g := by
      let g₀ := mG (m g) * (κ g).val
      let slice := fun y => normalizedLeviValue (fam.p J) (fam.l J) ψ y (κ g).val
      have hs (i : Fin n) := hRs i _ (isRegularParameter_mono r hA hT
        ((le_max_right _ _).trans (hR' i)) hmu) (m g)
      have hslice : slice = fun y => ∑ i, c (κ g) i * v i y := funext (hc (κ g))
      have hterms : Summable (hKM.eisensteinTerm slice (eC mu) (m g)) := by
        have heq : hKM.eisensteinTerm slice (eC mu) (m g) =
            fun z => ∑ i, c (κ g) i * hKM.eisensteinTerm (v i) (eC mu) (m g) z := by
          funext z
          simp only [hslice, IsIwasawaCompact.eisensteinTerm, IsIwasawaCompact.parameterTwist,
            Finset.sum_mul, mul_assoc]
        rw [heq]
        exact summable_sum (s := Finset.univ) fun i _ => (hs i).mul_left _
      have hseries : hKM.eisensteinSeries slice (eC mu) (m g) =
          ∑ i, c (κ g) i * Ev i (eC mu) (m g) := by
        rw [hslice, hKM.eisensteinSeries_sum_mul v (c (κ g)) _ _ hs]
        exact Finset.sum_congr rfl fun i _ => by
          rw [hRc i _ (isRegularParameter_mono r hA hT ((le_max_left _ _).trans (hR' i)) hmu)]
      obtain ⟨hvalue, habs⟩ := t'.relativeEisensteinLeviComparison hK' hKM
        (fun _ hm => hm) ψ hrat mu (m g) (κ g)
      rw [hπ, htwist] at hvalue habs
      have hterm (z : t.RelativeCosets) :
          hKL.parameterTwist ψ mu ((z.out : AdelicGroupPoints F G) * g) =
            hKL.parameterTwist ψ mu ((z.out : AdelicGroupPoints F G) * g₀) := by
        obtain ⟨q, hq⟩ := (z.out : rationalImage F (fam.p J)).property
        change map F (fam.P J) G (fam.p J) (rational F (fam.P J) q) =
          (z.out : AdelicGroupPoints F G) at hq
        obtain ⟨w, hw⟩ := ParabolicSliceAutomorphy.exists_map_mul_radical_eq fam J
          (rational F (fam.P J) q) (u g)
        rw [hq] at hw
        have hprod : (z.out : AdelicGroupPoints F G) * g =
            map F (fam.U J) G (fam.iU J ≫ fam.p J) w * ((z.out : AdelicGroupPoints F G) * g₀) := by
          conv_lhs => rw [hg g, ← mul_assoc, hw, mul_assoc]
        rw [hprod]
        exact hKL.isLeftInvariantUnder_parameterTwist (fam.iU L) (fam.l L)
          (fam.isUnipotentRadical L).1.isUnipotent hψ.1 mu _
          (Subgroup.mem_sup_left (fam.radical_le_of_le hLJ _ ⟨w, rfl⟩)) _
      refine ⟨(habs hterms).congr fun z => (hterm z).symm, ?_⟩
      calc
        E mu g = scale g * hKM.eisensteinSeries slice (eC mu) (m g) :=
          congrArg (scale g * ·) hseries.symm
        _ = t.relativeEisensteinSeries (hKL.parameterTwist ψ mu) g₀ := hvalue.symm
        _ = t.relativeEisensteinSeries (hKL.parameterTwist ψ mu) g :=
          tsum_congr fun z => (hterm z).symm
    exact ⟨fun g => (heval g).1, funext fun g => (heval g).2⟩
  have hAuto : RelativeEisensteinHolomorphyAutomorphyStatement :=
    relativeEisensteinHolomorphyAutomorphyReduction parabolicSliceAutomorphyCriterion
  exact ⟨E, D, fun {_} e => hDtrace e, hE, ⟨R, hregular⟩,
    hAuto F G fam L J hLJ t K hKL hKbot hKmax hKlevi rho hsmooth hrho ψ hψ E D hE
      ⟨R, fun mu hmu => (hregular mu hmu).2⟩⟩

end Langlands.Global
