import Langlands.Global.AdelicEisensteinConstantTermPartsReduction
import Langlands.Global.AdelicEisensteinGenericConstantTermPartsStatement
import Langlands.Global.AdelicRelativeEisensteinGenericImaginaryContinuation
import Langlands.Global.AdelicEisensteinFamilyImaginaryAutomorphyProof
import Langlands.Global.AdelicEisensteinPartsRegularExpansionFromRegularAgreement
import Langlands.Global.AdelicEisensteinPartsConstantTermMeromorphyReduction
import Langlands.Global.AdelicRelativeEisensteinConstantTermMeromorphyProof
import Langlands.Global.AdelicPolynomialOrbitRegularContinuationProof
import Langlands.Global.AdelicBruhatLabelRealPartProof
import Langlands.Global.AdelicBruhatSlopeContractionProof
import Langlands.Global.LocalWavePacketMainTermWeylSets

/-! # Splitting of Eisenstein constant terms on a dense imaginary domain -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces Langlands.Aubert.General.RationalPointFamily
  StandardParabolicFamily

attribute [local instance] relativeImaginaryIsAffineHomLevi relativeImaginaryMonoSplit
  relativeImaginaryFintypeWeyl relativeImaginaryMonoRoot

open EisensteinConstantTermPartsReduction

section Continuation

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "root[" sfam "," L "]" =>
  (⟨⟨(sfam).T, (sfam).i, (sfam).ν, (L).val, (sfam).f L⟩, (sfam).isCompatible L⟩ :
    ParabolicRootPresentation ((sfam).p L) ((sfam).l L) ((sfam).a L))

/-- The generic relative continuation works in any presentation and is the twist for equal parabolics. -/
private theorem exists_relativeContinuationOnImaginaryDomain
    (L J : StandardIndex F G fam.i fam.ν) (hLJ : L ≤ J)
    (K : Subgroup (AdelicGroupPoints F G)) (hKL : IsIwasawaCompact (fam.p L) K)
    (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
    (hKmax : IsMaximalCompactSubgroup F G K)
    (hKlevi : ∀ L', IsMaximalCompactSubgroup F (fam.M L')
      (K.comap (map F (fam.M L') G (fam.l L' ≫ fam.p L')).toMonoidHom))
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hrho : IsClosedSubgroup rho)
    (ψ : AdelicGroupPoints F G → ℂ)
    (hψ : fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho L ψ) :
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
          ∀ np : NestedLeviParabolic fam L J,
            np.HasSummableRelativeSeries (hKL.parameterTwist ψ mu) ∧
            E mu = np.relativeEisensteinSeries (hKL.parameterTwist ψ mu)) ∧
      (∀ x : RealCharacterParameter F (fam.P L),
        imaginaryParameter F _ x ∈ D →
        fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho J
          (E (imaginaryParameter F (fam.P L) x))) ∧
      (J = L → ∀ x : RealCharacterParameter F (fam.P L),
        imaginaryParameter F _ x ∈ D →
        E (imaginaryParameter F (fam.P L) x) =
          hKL.parameterTwist ψ (imaginaryParameter F (fam.P L) x)) := by
  obtain ⟨t⟩ := standardNestedLeviParabolic fam L J hLJ
  obtain ⟨E, D, hDim, hEmer, ⟨R, hER⟩, hEaut⟩ :=
    relativeEisensteinGenericImaginaryContinuation F G fam L J hLJ t K hKL hKmin hKmax
      hKlevi rho hsmooth hrho ψ hψ
  by_cases hJL : J = L
  · subst hJL
    have : FiniteDimensional ℂ (ComplexCharacterParameter F (fam.P J)) := (hEmer 1).1
    let : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J
    refine ⟨fun mu => hKL.parameterTwist ψ mu, Set.univ, fun {_} _ => by simp, fun g => ?_,
      ⟨0, fun mu _ np => twist_relativeSeries_of_eq hKL hψ.1 np rfl mu⟩, fun x _ => ?_,
      fun _ _ _ => rfl⟩
    · exact isMeromorphicInCoordinatesOn_univ (fun n e =>
        (differentiable_const (ψ g)).mul (hKL.differentiable_heightPower e.toLinearMap g))
    · have hidx : fam.indexOfSimpleRoots ∅ = ⟨∅, Set.empty_subset _⟩ :=
        Subtype.ext (by simp [StandardParabolicFamily.indexOfSimpleRoots])
      have hKe : IsIwasawaCompact (fam.p ⟨∅, Set.empty_subset _⟩) K := hidx ▸ hKmin
      exact parameterTwistAutomorphy F G fam J K hKL hKmax hKe hKlevi rho hsmooth hrho ψ hψ
        (imaginaryParameter F (fam.P J) x)
  · refine ⟨E, D, hDim, hEmer, ⟨R, fun mu hmu np => ?_⟩, fun _ hx => hEaut _ hx,
      fun h => absurd h hJL⟩
    have h := hER mu hmu
    have hc := relativeSeries_congr t np (hKL.parameterTwist ψ mu)
    exact ⟨hc.1.mp h.1, h.2.trans hc.2⟩

end Continuation

set_option maxHeartbeats 2600000 in
/-- The generic relative domains give a common source domain on which both parts have
the exponent bounds of Lapid's Corollary 2. -/
theorem eisensteinGenericConstantTermParts : EisensteinGenericConstantTermPartsStatement := by
  let hauto := eisensteinFamilyImaginaryAutomorphy
  let hgen := eisensteinPartsRegularExpansionFromRegularAgreement
  let hmer := eisensteinPartsConstantTermMeromorphyOnCommonDomain
    relativeEisensteinConstantTermMeromorphy
  let hspec := polynomialOrbitRegularContinuation
  let hsign := bruhatLabelRealPart
  let hnorm := bruhatSlopeContraction
  intro F _ _ G _ _ T i _ ν hG hi hν 𝓕 idx K hKmax hK hKlevi
    D N d rho hsmooth hcalc hrho π hπ
    J q v b E DE hv hb hE hEreg Ω _ w cw hW hinj hsurj k ψ coeff DM hψ hcoeff hexp
    Kinf Δ0 wpar IsReduced
  let _ : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  -- the compact `K` serves the minimal parabolic
  let S0 : ArthurTruncation.StandardIndex hG hi ν := ⟨∅, Finset.empty_mem_powerset _⟩
  have h0 : 𝓕.indexOfSimpleRoots ∅ = ⟨∅, Set.empty_subset _⟩ :=
    Subtype.ext (by simp [StandardParabolicFamily.indexOfSimpleRoots])
  have hKmin : IsIwasawaCompact (𝓕.p (𝓕.indexOfSimpleRoots ∅)) K := by
    have h : 𝓕.indexOfSimpleRoots ∅ = idx S0 := h0.trans (Subtype.ext Finset.coe_empty.symm)
    rw [h]
    exact hK S0
  have hKe : IsIwasawaCompact (𝓕.p ⟨∅, Set.empty_subset _⟩) K := h0 ▸ hKmin
  -- standard indices
  have hle : ∀ (SQ : Finset (characterLattice T)) (S : ArthurTruncation.StandardIndex hG hi ν),
      S.1 ⊆ SQ → idx S ≤ 𝓕.finsetIndex SQ := by
    intro SQ S h α hα
    exact ⟨h hα, (idx S).2 hα⟩
  have hfull : ∀ S : ArthurTruncation.StandardIndex hG hi ν, 𝓕.finsetIndex S.1 = idx S :=
    fun S => Subtype.ext (Set.inter_eq_left.mpr (idx S).2)
  -- the continued relative Eisenstein series
  have hErelEx := fun (SQ : Finset (characterLattice T)) (S : ArthurTruncation.StandardIndex hG hi ν)
      (t : Ω S) (a : Fin k) (hLJ : idx S ≤ 𝓕.finsetIndex SQ) =>
    exists_relativeContinuationOnImaginaryDomain 𝓕 (idx S) (𝓕.finsetIndex SQ) hLJ K (hK S)
      hKmin hKmax hKlevi rho hsmooth hrho (ψ S t a) (hψ S t a).1
  choose Erel' DR' hErel' using hErelEx
  obtain ⟨Erel, hErel⟩ : ∃ Erel : Finset (characterLattice T) →
      ∀ S : ArthurTruncation.StandardIndex hG hi ν, Ω S → Fin k →
        ComplexCharacterParameter F (Standard.parabolicScheme i ν S.roots) →
          AdelicGroupPoints F G → ℂ,
      ∀ SQ S t a (h : idx S ≤ 𝓕.finsetIndex SQ), Erel SQ S t a = Erel' SQ S t a h :=
    ⟨fun SQ S t a => if h : idx S ≤ 𝓕.finsetIndex SQ then Erel' SQ S t a h else fun _ _ => 0,
      fun SQ S t a h => dite_eq_left h⟩
  obtain ⟨DR, hDR⟩ : ∃ DR : Finset (characterLattice T) →
      ∀ S : ArthurTruncation.StandardIndex hG hi ν, Ω S → Fin k →
        Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν S.roots)),
      ∀ SQ S t a (h : idx S ≤ 𝓕.finsetIndex SQ), DR SQ S t a = DR' SQ S t a h :=
    ⟨fun SQ S t a => if h : idx S ≤ 𝓕.finsetIndex SQ then DR' SQ S t a h else ∅,
      fun SQ S t a h => dite_eq_left h⟩
  have hc2 : ∀ (S : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S) (a : Fin k)
      (x : RealCharacterParameter F (Standard.parabolicScheme i ν S.roots)),
      imaginaryParameter F _ x ∈ DR S.1 S t a →
      Erel S.1 S t a (imaginaryParameter F _ x) =
        (hK S).parameterTwist (ψ S t a) (imaginaryParameter F _ x) := by
    intro S t a x hx
    have hLJ := hle S.1 S subset_rfl
    rw [hErel S.1 S t a hLJ]
    rw [hDR S.1 S t a hLJ] at hx
    exact (hErel' S.1 S t a hLJ).2.2.2.2 (hfull S) x hx
  -- One source domain works for all the individually continued summands.
  let ΛR := RealCharacterParameter F (Standard.parabolicScheme i ν J.roots)
  let Summand := { p : (↥Δ0.powerset) ×
      (Σ S : ArthurTruncation.StandardIndex hG hi ν, Ω S × Fin k) //
    idx p.2.1 ≤ 𝓕.finsetIndex p.1.val }
  let U (p : Summand) : Set ΛR :=
    (fun x => wpar p.val.2.1 p.val.2.2.1 (imaginaryParameter F _ x)) ⁻¹'
      DR p.val.1.val p.val.2.1 p.val.2.2.1 p.val.2.2.2
  let good := ⋂ p : Summand, U p
  have hGoodTrace {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] ΛR) :
      IsOpen (e ⁻¹' good) ∧ Dense (e ⁻¹' good) := by
    have hU (p : Summand) : IsOpen (e ⁻¹' U p) ∧ Dense (e ⁻¹' U p) := by
      rcases p with ⟨⟨⟨SQ, hSQ⟩, S, t, a⟩, hLJ⟩
      obtain ⟨σ, hσ⟩ := (hW S t).exists_realWeylParameter_linearEquiv
        (𝓕.isCompatible (idx J)).levi (𝓕.isCompatible (idx S)).levi (hπ J) (hπ S)
      have heq : e ⁻¹' U ⟨⟨⟨SQ, hSQ⟩, S, t, a⟩, hLJ⟩ =
          (imaginaryParameter F _ ∘ e.trans σ) ⁻¹' DR SQ S t a := by
        ext x
        change wpar S t (imaginaryParameter F _ (e x)) ∈ DR SQ S t a ↔
          imaginaryParameter F _ (σ (e x)) ∈ DR SQ S t a
        simp only [wpar, weylParameter_imaginaryParameter, ← hσ, LinearEquiv.coe_coe]
      rw [heq, hDR SQ S t a hLJ]
      exact (hErel' SQ S t a hLJ).1 (e.trans σ)
    change IsOpen (e ⁻¹' (⋂ p, U p)) ∧ Dense (e ⁻¹' (⋂ p, U p))
    rw [Set.preimage_iInter]
    exact ⟨isOpen_iInter_of_finite fun p => (hU p).1,
      dense_iInter_of_isOpen (fun p => (hU p).1) fun p => (hU p).2⟩
  have hGoodMem : ∀ x ∈ good, ∀ SQ ∈ Δ0.powerset,
      ∀ (S : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S) (a : Fin k),
        idx S ≤ 𝓕.finsetIndex SQ → wpar S t (imaginaryParameter F _ x) ∈ DR SQ S t a :=
    fun _ hx SQ hSQ S t a hLJ => Set.mem_iInter.mp hx ⟨⟨⟨SQ, hSQ⟩, S, t, a⟩, hLJ⟩
  obtain ⟨bruhat⟩ : Nonempty (∀ R : StandardIndex F G i ν,
      StandardBruhatConstantTermData 𝓕 (idx J) R) :=
    ⟨fun R => (𝓕.nonempty_standardBruhatConstantTermData (idx J) R).some⟩
  have hgen' := hgen F G T i ν hG hi hν K hKmax hK hKlevi D rho hsmooth hcalc hrho π hπ J q v b E
    DE hv hb hE hEreg Ω w cw hW hinj hsurj k ψ coeff DM hψ hcoeff hexp Erel (by
      intro SQ S t a hLJ
      rw [hErel SQ S t a hLJ]
      exact (hErel' SQ S t a hLJ).2.2.1) bruhat
  have hmer' := hmer F G T i ν hG hi hν K hKmax hK hKlevi D rho hsmooth hcalc hrho π hπ J q v b E
    DE hv hb hE hEreg Ω w cw hW hinj hsurj k ψ coeff DM hψ hcoeff hexp Erel DR (by
      intro SQ S t a hLJ
      rw [hErel SQ S t a hLJ, hDR SQ S t a hLJ]
      exact ⟨(hErel' SQ S t a hLJ).2.1, (hErel' SQ S t a hLJ).2.2.1⟩)
  obtain ⟨m, e0, he0⟩ := hnorm F G T i ν hG hi hν
  let φM (SQ : Finset (characterLattice T))
      (lam : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)) :=
    ∑ S : ArthurTruncation.StandardIndex hG hi ν,
      ∑ t ∈ Finset.univ.filter (fun t : Ω S => S.1 ⊆ SQ ∧ IsReduced SQ S t),
        ∑ a, coeff S t a lam • Erel SQ S t a (wpar S t lam)
  let φE (SQ : Finset (characterLattice T))
      (lam : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)) :=
    𝓕.constantTerm (𝓕.finsetIndex SQ) (E lam) - φM SQ lam
  -- Automorphy of the Eisenstein family and of the two parts.
  have hautE : ∀ x : RealCharacterParameter F (Standard.parabolicScheme i ν J.roots),
      imaginaryParameter F _ x ∈ DE →
        𝓕.IsAutomorphicOn hsmooth Kinf rho 𝓕.top (E (imaginaryParameter F _ x)) :=
    fun x hx => hauto F G T i ν hG hi hν K hKmax hK hKlevi D rho hsmooth hcalc hrho J q v b E DE
      hv hb hE hEreg x hx
  have hautM : ∀ x ∈ good, ∀ SQ ∈ Δ0.powerset,
      𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ) (φM SQ (imaginaryParameter F _ x)) := by
    intro x hx SQ hSQ
    change φM SQ (imaginaryParameter F _ x) ∈ 𝓕.automorphicSubmodule hsmooth Kinf rho (𝓕.finsetIndex SQ)
    refine Submodule.sum_mem _ fun S _ => Submodule.sum_mem _ fun t ht =>
      Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
    have hLJ := hle SQ S (Finset.mem_filter.mp ht).2.1
    show 𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ) _
    rw [hErel SQ S t a hLJ]
    have hx' := hGoodMem x hx SQ hSQ S t a hLJ
    rw [hDR SQ S t a hLJ] at hx'
    simp only [wpar, weylParameter_imaginaryParameter] at hx' ⊢
    exact (hErel' SQ S t a hLJ).2.2.2.1 _ hx'
  have hautQE : ∀ x ∈ good,
      imaginaryParameter F _ x ∈ DE → ∀ SQ ∈ Δ0.powerset,
      𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ) (φE SQ (imaginaryParameter F _ x)) := by
    intro x hx hxe SQ hSQ
    have hautQ := constantTermAutomorphy F G 𝓕 Kinf rho hsmooth hrho 𝓕.top (𝓕.finsetIndex SQ)
      (𝓕.le_top _) _ (hautE x hxe)
    exact Submodule.sub_mem (𝓕.automorphicSubmodule hsmooth Kinf rho (𝓕.finsetIndex SQ))
      hautQ (hautM x hx SQ hSQ)
  -- The exponent clauses for one pair `(Q, R)`, with a budget and sets of real parts.
  let PP : Finset (characterLattice T) × StandardIndex F G i ν → ℕ →
      Finset (V T →ₗ[ℝ] ℝ) → Finset (V T →ₗ[ℝ] ℝ) → Prop := fun p kb AM AE =>
    p.2 ≤ 𝓕.finsetIndex p.1 →
    ∀ x ∈ good, imaginaryParameter F _ x ∈ DE ∩ DM →
      letI := 𝓕.affineP p.2
      letI := 𝓕.finiteTypeP p.2
      (∃ (n : ℕ) (nu : Fin n → ComplexCharacterParameter F (𝓕.P p.2)) (deg : Fin n → ℕ)
          (f : Fin n → AdelicGroupPoints F G → ℂ),
        ∑ j, (deg j + 1) ≤ kb ∧
        (∀ j, 𝓕.HasPolynomialOrbit p.2 (nu j) (deg j) (f j)) ∧
        𝓕.constantTerm p.2 (φM p.1 (imaginaryParameter F _ x)) = ∑ j, f j ∧
        ∀ j, (∃ a ∈ AM, (∀ X : V T, pair T (restrictToTorus F i ν p.2.1
              (parameterRealPart F (Standard.parabolicScheme i ν p.2.1)
                (nu j - halfModulusParameter F (𝓕.P p.2)))) X = a X) ∧
            ∀ X : V T, (truncatedInnerProductExponent F i ν hG hi hν D p.2 (nu j)
              (halfModulusParameter F (𝓕.P p.2)) X).re = a X) ∧
          ‖e0 (parameterRestrict (torusToParabolic F i ν p.2.1)
              (nu j - halfModulusParameter F (𝓕.P p.2)))‖ ≤
            ‖e0 (parameterRestrict (torusToParabolic F i ν J.roots)
              (imaginaryParameter F _ x))‖ + kb) ∧
      (∃ (n : ℕ) (nu : Fin n → ComplexCharacterParameter F (𝓕.P p.2)) (deg : Fin n → ℕ)
          (f : Fin n → AdelicGroupPoints F G → ℂ),
        ∑ j, (deg j + 1) ≤ kb ∧
        (∀ j, 𝓕.HasPolynomialOrbit p.2 (nu j) (deg j) (f j)) ∧
        𝓕.constantTerm p.2 (φE p.1 (imaginaryParameter F _ x)) = ∑ j, f j ∧
        ∀ j, (∃ a ∈ AE, (∀ X : V T, pair T (restrictToTorus F i ν p.2.1
              (parameterRealPart F (Standard.parabolicScheme i ν p.2.1)
                (nu j - halfModulusParameter F (𝓕.P p.2)))) X = a X) ∧
            ∀ X : V T, (truncatedInnerProductExponent F i ν hG hi hν D p.2 (nu j)
              (halfModulusParameter F (𝓕.P p.2)) X).re = a X) ∧
          ‖e0 (parameterRestrict (torusToParabolic F i ν p.2.1)
              (nu j - halfModulusParameter F (𝓕.P p.2)))‖ ≤
            ‖e0 (parameterRestrict (torusToParabolic F i ν J.roots)
              (imaginaryParameter F _ x))‖ + kb ∧
          ∃ (s : (bruhat p.2).Index) (l : Fin q)
            (es : Finset (ComplexCharacterParameter F (𝓕.P ((bruhat p.2).sourceIndex s))))
            (ec : ComplexCharacterParameter F (𝓕.P ((bruhat p.2).sourceIndex s)) →
              AdelicGroupPoints F G → ℂ),
            (∃ β ∈ J.roots, schemeWeylCharacterAction 𝓕.i s.val β ∉
              AddSubgroup.closure (p.1 : Set (characterLattice T))) ∧
            𝓕.IsAutomorphicExponentDecomposition hsmooth Kinf rho ((bruhat p.2).sourceIndex s)
              (𝓕.constantTerm ((bruhat p.2).sourceIndex s) (v l)) es ec ∧
            ∃ mu ∈ es, ec mu ≠ 0 ∧
              nu j = ((bruhat p.2).piece s).exponentSlope ((bruhat p.2).targetIndex_le s)
                  ((bruhat p.2).targetLeviRetraction s) (imaginaryParameter F _ x) +
                ((bruhat p.2).piece s).exponentOffset ((bruhat p.2).targetIndex_le s)
                  ((bruhat p.2).targetLeviRetraction s)
                  (mu + halfModulusParameter F (𝓕.P ((bruhat p.2).sourceIndex s))))
  have hmono : ∀ p kb kb' AM AM' AE AE', kb ≤ kb' → AM ⊆ AM' → AE ⊆ AE' →
      PP p kb AM AE → PP p kb' AM' AE' := by
    intro p kb kb' AM AM' AE AE' hkb hAM hAE hP hS x hx hxe
    obtain ⟨⟨n, nu, deg, f, h1, h2, h3, h4⟩, ⟨n', nu', deg', f', h1', h2', h3', h4'⟩⟩ :=
      hP hS x hx hxe
    have hkb' : (kb : ℝ) ≤ kb' := Nat.cast_le.mpr hkb
    refine ⟨⟨n, nu, deg, f, h1.trans hkb, h2, h3, fun j => ⟨?_, (h4 j).2.trans (by linarith)⟩⟩,
      ⟨n', nu', deg', f', h1'.trans hkb, h2', h3', fun j =>
        ⟨?_, (h4' j).2.1.trans (by linarith), (h4' j).2.2⟩⟩⟩
    · obtain ⟨a, ha, h⟩ := (h4 j).1
      exact ⟨a, hAM ha, h⟩
    · obtain ⟨a, ha, h⟩ := (h4' j).1
      exact ⟨a, hAE ha, h⟩
  -- one pair `(Q, R)`
  have hpair : ∀ SQ ∈ Δ0.powerset, ∀ S : StandardIndex F G i ν, S ≤ 𝓕.finsetIndex SQ →
      ∃ (kb : ℕ) (AM AE : Finset (V T →ₗ[ℝ] ℝ)), (∀ a ∈ AM ∪ AE, ∃ y : characterLattice T → ℝ,
        (∀ α, y α ≤ 0) ∧ a = ∑ α ∈ Δ0, y α • eval T α) ∧ (0 : V T →ₗ[ℝ] ℝ) ∉ AE ∧
        PP (SQ, S) kb AM AE := by
    intro SQ hSQ S hS
    have hSsub : S.1 ⊆ (SQ : Set (characterLattice T)) := fun α hα => (hS hα).1
    obtain ⟨R₀, n, ⟨mM, LM, cM, hlabM, hregM⟩, ⟨mE, LE, cE, hlabE, hregE⟩⟩ := hgen' SQ hSQ S hS
    obtain ⟨D', hD', hmerD'⟩ := hmer' SQ hSQ S hS
    have hlabM' :
        letI := 𝓕.affineP S
        letI := 𝓕.finiteTypeP S
        ∀ kk : Fin mM, ∃ a : V T →ₗ[ℝ] ℝ,
        (∃ y : characterLattice T → ℝ, (∀ α, y α ≤ 0) ∧ a = ∑ α ∈ Δ0, y α • eval T α) ∧
        (∀ x : RealCharacterParameter F (Standard.parabolicScheme i ν J.roots),
          (∀ X : V T, pair T (restrictToTorus F i ν S.1
              (parameterRealPart F (Standard.parabolicScheme i ν S.1)
                (LM kk (imaginaryParameter F _ x) + cM kk -
                  halfModulusParameter F (𝓕.P S)))) X = a X) ∧
            ∀ X : V T, (truncatedInnerProductExponent F i ν hG hi hν D S
              (LM kk (imaginaryParameter F _ x) + cM kk)
              (halfModulusParameter F (𝓕.P S)) X).re = a X) ∧
        ∀ lam, ‖e0 (parameterRestrict (torusToParabolic F i ν S.1) (LM kk lam))‖ ≤
          ‖e0 (parameterRestrict (torusToParabolic F i ν J.roots) lam)‖ := by
      intro kk
      obtain ⟨s, l, es, ec, -, hdec, mu, hmu, hne, hL, hc⟩ := hlabM kk
      obtain ⟨a, hsg, -, hre⟩ := hsign F G T i ν hG hi hν K hKmax hK hKlevi D rho hsmooth hcalc
        hrho J (v l) (hv l) S (bruhat S) s es ec hdec mu hmu hne
      refine ⟨a, hsg, fun x => ?_, fun lam => ?_⟩
      · rw [hL, hc]
        exact hre x
      · rw [hL]
        exact he0 (idx J) S (bruhat S) s lam
    have hlabE' :
        letI := 𝓕.affineP S
        letI := 𝓕.finiteTypeP S
        ∀ kk : Fin mE, ∃ a : V T →ₗ[ℝ] ℝ,
        ((∃ y : characterLattice T → ℝ, (∀ α, y α ≤ 0) ∧ a = ∑ α ∈ Δ0, y α • eval T α) ∧
          a ≠ 0) ∧
        (∀ x : RealCharacterParameter F (Standard.parabolicScheme i ν J.roots),
          (∀ X : V T, pair T (restrictToTorus F i ν S.1
              (parameterRealPart F (Standard.parabolicScheme i ν S.1)
                (LE kk (imaginaryParameter F _ x) + cE kk -
                  halfModulusParameter F (𝓕.P S)))) X = a X) ∧
            ∀ X : V T, (truncatedInnerProductExponent F i ν hG hi hν D S
              (LE kk (imaginaryParameter F _ x) + cE kk)
              (halfModulusParameter F (𝓕.P S)) X).re = a X) ∧
        ∀ lam, ‖e0 (parameterRestrict (torusToParabolic F i ν S.1) (LE kk lam))‖ ≤
          ‖e0 (parameterRestrict (torusToParabolic F i ν J.roots) lam)‖ := by
      intro kk
      obtain ⟨s, l, es, ec, hiff, hdec, mu, hmu, hne, hL, hc⟩ := hlabE kk
      obtain ⟨a, hsg, ha0, hre⟩ := hsign F G T i ν hG hi hν K hKmax hK hKlevi D rho hsmooth hcalc
        hrho J (v l) (hv l) S (bruhat S) s es ec hdec mu hmu hne
      refine ⟨a, ⟨hsg, fun h0 => hiff.mp fun β hβ =>
        AddSubgroup.closure_mono hSsub (ha0 h0 β hβ)⟩, fun x => ?_, fun lam => ?_⟩
      · rw [hL, hc]
        exact hre x
      · rw [hL]
        exact he0 (idx J) S (bruhat S) s lam
    choose aM haM using hlabM'
    choose aE haE using hlabE'
    obtain ⟨CM, hCM⟩ := exists_nat_bound (fun kk : Fin mM =>
      letI := 𝓕.affineP S
      letI := 𝓕.finiteTypeP S
      ‖e0 (parameterRestrict (torusToParabolic F i ν S.1)
        (cM kk - halfModulusParameter F (𝓕.P S)))‖)
    obtain ⟨CE, hCE⟩ := exists_nat_bound (fun kk : Fin mE =>
      letI := 𝓕.affineP S
      letI := 𝓕.finiteTypeP S
      ‖e0 (parameterRestrict (torusToParabolic F i ν S.1)
        (cE kk - halfModulusParameter F (𝓕.P S)))‖)
    obtain ⟨kb, hkbM, hkbE, hkbCM, hkbCE⟩ : ∃ kb : ℕ, mM * (n + 1) ≤ kb ∧ mE * (n + 1) ≤ kb ∧
        CM ≤ kb ∧ CE ≤ kb := by
      generalize mM * (n + 1) = A
      generalize mE * (n + 1) = B
      exact ⟨A + B + CM + CE, by omega, by omega, by omega, by omega⟩
    have hCMk : (CM : ℝ) ≤ kb := by exact_mod_cast hkbCM
    have hCEk : (CE : ℝ) ≤ kb := by exact_mod_cast hkbCE
    refine ⟨kb, Finset.univ.image aM, Finset.univ.image aE, ?_, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · obtain ⟨kk, -, rfl⟩ := Finset.mem_image.mp ha
        exact (haM kk).1
      · obtain ⟨kk, -, rfl⟩ := Finset.mem_image.mp ha
        exact (haE kk).1.1
    · intro h0
      obtain ⟨kk, -, hkk⟩ := Finset.mem_image.mp h0
      exact (haE kk).1.2 hkk
    · intro _ x hx hxe
      try dsimp only
      have hlamD' := hD' (imaginaryParameter F _ x) hxe (hGoodMem x hx SQ hSQ)
      have hct := constantTermAutomorphy F G 𝓕 Kinf rho hsmooth hrho (𝓕.finsetIndex SQ) S hS _
        (hautM x hx SQ hSQ)
      obtain ⟨es, h, hsum, hh⟩ := automorphicExponentDecomposition F G 𝓕 K hKmax hKe hKlevi rho
        hsmooth hrho S _ hct
      obtain ⟨r, nu, deg, f, hdeg, horb, heq, hnu⟩ := hspec F G T i ν hG hi hν D J S _ D' mM n LM
        cM R₀ (imaginaryParameter F _ x) (fun g => (hmerD' g).1) hlamD' hregM es h hsum
        (fun κ hκ => (hh κ hκ).2.1)
      have hctE := constantTermAutomorphy F G 𝓕 Kinf rho hsmooth hrho (𝓕.finsetIndex SQ) S hS _
        (hautQE x hx hxe.1 SQ hSQ)
      obtain ⟨esE, hE', hsumE, hhE⟩ := automorphicExponentDecomposition F G 𝓕 K hKmax hKe hKlevi
        rho hsmooth hrho S _ hctE
      obtain ⟨rE, nuE, degE, fE, hdegE, horbE, heqE, hnuE⟩ := hspec F G T i ν hG hi hν D J S _ D'
        mE n LE cE R₀ (imaginaryParameter F _ x) (fun g => (hmerD' g).2) hlamD' hregE esE hE'
        hsumE (fun κ hκ => (hhE κ hκ).2.1)
      refine ⟨⟨r, nu, deg, f, hdeg.trans hkbM, horb, heq, fun j => ?_⟩,
        ⟨rE, nuE, degE, fE, hdegE.trans hkbE, horbE, heqE, fun j => ?_⟩⟩
      · obtain ⟨kk, hkk⟩ := hnu j
        refine ⟨⟨aM kk, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩, ?_⟩
        · rw [hkk]
          exact (haM kk).2.1 x
        · have h1 := (haM kk).2.2 (imaginaryParameter F _ x)
          have h2 := hCM kk
          have e1 :
              letI := 𝓕.affineP S
              letI := 𝓕.finiteTypeP S
              e0 (parameterRestrict (torusToParabolic F i ν S.1)
                  (nu j - halfModulusParameter F (𝓕.P S))) =
                e0 (parameterRestrict (torusToParabolic F i ν S.1)
                    (LM kk (imaginaryParameter F _ x))) +
                  e0 (parameterRestrict (torusToParabolic F i ν S.1)
                    (cM kk - halfModulusParameter F (𝓕.P S))) := by
            rw [hkk, add_sub_assoc]
            exact (congrArg e0 (map_add (parameterRestrict (torusToParabolic F i ν S.1)) _ _)).trans
              (map_add e0 _ _)
          refine (le_of_eq (congrArg norm e1)).trans ((norm_add_le _ _).trans ?_)
          linarith
      · obtain ⟨kk, hkk⟩ := hnuE j
        obtain ⟨s, l, es', ec', hiff, hdec, mu, hmu, hne, hL, hc⟩ := hlabE kk
        have hex : ∃ β ∈ J.roots, schemeWeylCharacterAction 𝓕.i s.val β ∉
            AddSubgroup.closure (SQ : Set (characterLattice T)) := by
          by_contra hcon
          simp only [not_exists, not_and, not_not] at hcon
          exact hiff.mp hcon
        refine ⟨⟨aE kk, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩, ?_,
          s, l, es', ec', hex, hdec, mu, hmu, hne, ?_⟩
        · rw [hkk]
          exact (haE kk).2.1 x
        · have h1 := (haE kk).2.2 (imaginaryParameter F _ x)
          have h2 := hCE kk
          have e1 :
              letI := 𝓕.affineP S
              letI := 𝓕.finiteTypeP S
              e0 (parameterRestrict (torusToParabolic F i ν S.1)
                  (nuE j - halfModulusParameter F (𝓕.P S))) =
                e0 (parameterRestrict (torusToParabolic F i ν S.1)
                    (LE kk (imaginaryParameter F _ x))) +
                  e0 (parameterRestrict (torusToParabolic F i ν S.1)
                    (cE kk - halfModulusParameter F (𝓕.P S))) := by
            rw [hkk, add_sub_assoc]
            exact (congrArg e0 (map_add (parameterRestrict (torusToParabolic F i ν S.1)) _ _)).trans
              (map_add e0 _ _)
          refine (le_of_eq (congrArg norm e1)).trans ((norm_add_le _ _).trans ?_)
          linarith
        · rw [hkk, hL, hc]
          rfl
  -- all pairs together
  have : Finite (StandardIndex F G i ν) :=
    (𝓕.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots 𝓕.i 𝓕.ν).finite_subsets.to_subtype
  let : Fintype (StandardIndex F G i ν) := Fintype.ofFinite _
  obtain ⟨kb, AM, AE, hgood, hz, hP⟩ := exists_common_budget
    (Δ0.powerset ×ˢ (Finset.univ : Finset (StandardIndex F G i ν)))
    (fun a : V T →ₗ[ℝ] ℝ => ∃ y : characterLattice T → ℝ, (∀ α, y α ≤ 0) ∧
      a = ∑ α ∈ Δ0, y α • eval T α) 0 PP hmono (by
      rintro ⟨SQ, S⟩ hp
      obtain ⟨hSQ, -⟩ := Finset.mem_product.mp hp
      by_cases hS : S ≤ 𝓕.finsetIndex SQ
      · exact hpair SQ hSQ S hS
      · exact ⟨0, ∅, ∅, by simp, by simp, fun h => absurd h hS⟩)
  refine ⟨kb, AM, AE, hgood, hz, m, e0, bruhat, Erel, DR, ?_, hc2,
    good, hGoodTrace, hGoodMem, fun x hx hxe =>
    ⟨hautE x hxe.1, fun SQ hSQ => ⟨hautM x hx SQ hSQ, hautQE x hx hxe.1 SQ hSQ, fun S hS =>
      hP (SQ, S) (Finset.mem_product.mpr ⟨hSQ, Finset.mem_univ _⟩) hS x hx hxe⟩⟩⟩
  intro SQ S t a hLJ
  obtain ⟨h1, h2, h3, h4, -⟩ := hErel' SQ S t a hLJ
  rw [hErel SQ S t a hLJ, hDR SQ S t a hLJ]
  exact ⟨h1, h2, h3, h4⟩

end Langlands.Global
