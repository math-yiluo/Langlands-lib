import Langlands.Global.AdelicRelativeEisensteinRegularAffineLabels
import Langlands.Global.AdelicRelativeEisensteinGenericAffineLabelsStatement
import Langlands.Global.AdelicRelativeEisensteinGenericLeviExpansion
import Langlands.Global.AdelicReferenceIwasawaCompact
import Langlands.Global.AdelicRelativeEisensteinConstantTermMeromorphyProof
import Langlands.Global.AdelicEisensteinPartsConstantTermMeromorphyReduction
import Langlands.Global.AdelicConstantTermAffineExponentContinuation
import Langlands.Global.AdelicEisensteinFamilyCompactChange

/-! # Signed affine labels for continued relative Eisenstein series -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  ArthurTruncation StandardParabolicFamily StandardParabolicFamily.NestedLeviParabolic
  Langlands.Aubert.General.RationalPointFamily

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
  relativeImaginaryIsAffineHomLevi relativeImaginaryMonoSplit relativeImaginaryFintypeWeyl relativeImaginaryMonoRoot

section Translation

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (R : Langlands.Global.StandardIndex F G fam.i fam.ν)

local notation "Points" => AdelicGroupPoints F G

private theorem constantTerm_translate (f : Points → ℂ) (b g : Points) :
    fam.constantTerm R (fun x => f (x * b)) g = fam.constantTerm R f (g * b) := by
  unfold StandardParabolicFamily.constantTerm AdelicGroupPoints.subgroupConstantTerm
  simp only [mul_assoc]

private theorem polynomialOrbit_translate {lam : ComplexCharacterParameter F (fam.P R)}
    {n : ℕ} {f : Points → ℂ} (hf : fam.HasPolynomialOrbit R lam n f) (b : Points) :
    fam.HasPolynomialOrbit R lam n (fun x => f (x * b)) := by
  intro g
  obtain ⟨p, hp, he⟩ := hf (g * b)
  exact ⟨p, hp, fun x hx => by
    simpa only [StandardParabolicFamily.unnormalizedAction, mul_assoc] using he x hx⟩

end Translation

set_option maxHeartbeats 8500000 in
/-- The signed affine labels of the regular relative series remain valid at
imaginary parameters on a common open dense trace. -/
theorem relativeEisensteinGenericAffineLabels : RelativeEisensteinGenericAffineLabelsStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν fam D hρ K hKmax hK₀ hK hPos N d rho hsmooth hcalc hrho hN
    SQ S hS Q I hIQ ψ hψ t E DE hImag hMer hReg hAuto n e
  let r := fam.rootPresentation I
  let hA := (fam.isCompatible I).splitComponent.1.1.1
  let hT := hi.isSplitSubtorus.1
  let : Fintype (relativeWeylGroup fam.i) := @Fintype.ofFinite _ (hG.finite_relativeWeylGroup i hi)
  let : ∀ L, Mono (CommGroupScheme.groupHom (fam.f L)).hom.hom.left :=
    fun L => (fam.rootPresentation L).mono_groupHom_f
  have hQ : Q.val = (SQ.1 : Set (characterLattice T)) := Set.inter_eq_left.mpr
    (fun _ hα => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp SQ.2 hα))
  obtain ⟨L, hL, hLevi, -⟩ := fam.referenceIwasawaCompact
  let hBot : IsIwasawaCompact (fam.p fam.bot) L := ⟨hL.1.1, hL.2⟩
  let hLI := fam.isIwasawaCompact_of_bot hBot I
  have hLmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) L :=
    fam.isIwasawaCompact_of_bot hBot _
  have hKmin : IsIwasawaCompact (fam.p ⟨∅, Set.empty_subset _⟩) K := hK₀
  let dc := adelicDifferentialCommutator_of_smooth F G hsmooth
  obtain ⟨b, q, φ, ell, hφ, hCompare⟩ := t.relativeEisensteinCompactContinuation hIQ (hK S) hLI
    hKmax hL.1 rho hsmooth dc ψ hψ
  let s := ofInfinite F G b
  have hSlices (j : Fin q) :=
    t.relativeEisensteinGenericLeviExpansion hIQ hLI rho hsmooth hBot hN hrho hL.1 hLevi (φ j) (hφ j)
  choose m v E' U C S' hv hE' hEreg hU hC hS'Mer hS'Imag hSlice hS'Reg using hSlices
  let V (j : Fin q) := ⋂ l, (parameterRestrict (F := F) (t.intrinsicPresentation hIQ).ambientParabolicHom) ⁻¹' U j l
  let D₀ := DE ∩ ⋂ j, V j
  have hD₀ : IsOpenDenseInCoordinates D₀ := (hMer 1).isOpenDenseInCoordinates.inter
    (isOpenDenseInCoordinates_iInter (fun j => (hS'Mer j 1).isOpenDenseInCoordinates))
  have hReal : IsOpen ((imaginaryParameter F (fam.P I) ∘ e) ⁻¹' D₀) ∧
      Dense ((imaginaryParameter F (fam.P I) ∘ e) ⁻¹' D₀) := by
    rw [preimage_inter, preimage_iInter]
    exact ⟨(hImag e).1.inter (isOpen_iInter_of_finite fun j => (hS'Imag j e).1),
      (hImag e).2.inter_of_isOpen_right (dense_iInter_of_isOpen (fun j => (hS'Imag j e).1)
        (fun j => (hS'Imag j e).2)) (isOpen_iInter_of_finite fun j => (hS'Imag j e).1)⟩
  obtain ⟨RI, hRI⟩ := hReg
  have hEreg' : ∃ B, ∀ lam, t.IsIntrinsicRegularParameter hIQ B lam →
      E lam = t.relativeEisensteinSeries ((hK S).parameterTwist ψ lam) := by
    refine ⟨RI, fun lam hl => (hRI lam ?_).2⟩
    simpa only [IsIntrinsicRegularParameter, t.parameterRestrict_intrinsicPresentation hIQ] using hl
  choose B hB using hS'Reg
  obtain ⟨B₀, hB₀⟩ := Finite.exists_le B
  have hS'reg' : ∀ lam, t.IsIntrinsicRegularParameter hIQ B₀ lam → ∀ j,
      S' j lam = t.relativeEisensteinSeries (hLI.parameterTwist (φ j) lam) ∧
        t.HasSummableRelativeSeries (hLI.parameterTwist (φ j) lam) :=
    fun lam hl j => hB j lam (fun α hα => (hB₀ j).trans_lt (hl α hα))
  have hMerCT (j : Fin q) := relativeEisensteinConstantTermMeromorphy F G fam I Q hIQ t L hLI
    hLmin hL.1 hLevi rho hsmooth hrho (φ j) (hφ j) (S' j) (V j) (hS'Mer j) (by
      refine ⟨B j, fun lam hreg => ?_⟩
      have h := hB j lam (by simpa only [IsIntrinsicRegularParameter,
        t.parameterRestrict_intrinsicPresentation hIQ] using hreg)
      exact ⟨h.2, h.1⟩)
  obtain ⟨bQ⟩ := fam.nonempty_standardBruhatConstantTermData I Q
  obtain ⟨B₁, hB₁⟩ := bQ.exists_intrinsicRegular_of_ambientRegular hIQ B₀
  have hRegOn (lam : ComplexCharacterParameter F (fam.P I))
      (hl : r.IsRegularParameter hA hT B₁ lam) (j : Fin q) :=
    hS'reg' lam (by simpa only [IsIntrinsicRegularParameter,
      t.parameterRestrict_intrinsicPresentation hIQ] using hB₁ lam hl) j
  have hR (R : Langlands.Global.StandardIndex F G i ν) (hRQ : R ≤ Q) :
      ∃ a : fam.AffineExponentLabels I R,
        (∃ U₀ : Set (Fin n → ℝ), IsOpen U₀ ∧ Dense U₀ ∧
          ∀ x ∈ U₀, let lam := imaginaryParameter F (fam.P I) (e x)
            ∃ (f : Fin a.size → AdelicGroupPoints F G → ℂ) (k : ℕ),
              (∀ j, fam.HasPolynomialOrbit R (a.label j lam) k (f j)) ∧
              fam.constantTerm R (E lam) = ∑ j, f j) ∧
        HasRelativeAffineEdgeSigns hG hi hν D Q.val I R a := by
    have hCT (lam : ComplexCharacterParameter F (fam.P I)) (h : lam ∈ D₀)
        (g : AdelicGroupPoints F G) :
        fam.constantTerm R (E lam) g = ∑ j, Complex.exp (ell j lam) *
          fam.constantTerm R (S' j lam) (g * s⁻¹) := by
      have he : (fun x => E lam (x * s)) = ∑ j, Complex.exp (ell j lam) • S' j lam := by
        funext x
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          hCompare E DE S' V hMer hS'Mer hEreg' ⟨B₀, hS'reg'⟩ lam h x
      have hint (j : Fin q) : fam.HasIntegrableConstantTerm R (S' j lam) := by
        obtain ⟨hc, hi⟩ := (hMerCT j).1 lam (mem_iInter.mp h.2 j)
        exact fam.integrable_constantTermIntegrand_of_le Q R hRQ hc hi
      have hsum := (fam.constantTerm_finsetSum_smul_of_integrable Finset.univ
        (Q := R) (fun j => Complex.exp (ell j lam)) (fun j _ => hint j)).2 (g * s⁻¹)
      simpa only [← he, constantTerm_translate, mul_assoc, inv_mul_cancel, mul_one] using hsum
    have hMerR (g : AdelicGroupPoints F G) :
        IsMeromorphicInCoordinatesOn (fun lam => fam.constantTerm R (E lam) g) D₀ := by
      let : FiniteDimensional ℂ (ComplexCharacterParameter F (fam.P I)) := (hMer 1).1
      have hsum : IsMeromorphicInCoordinatesOn (fun lam => ∑ j, Complex.exp (ell j lam) *
          fam.constantTerm R (S' j lam) (g * s⁻¹)) D₀ := by
        apply UnitaryExponent.isMeromorphicInCoordinatesOn_finsetSum Finset.univ hD₀
        intro j _
        have h : IsMeromorphicInCoordinatesOn (fun lam => fam.constantTerm R (S' j lam) (g * s⁻¹)) D₀ :=
          ((hMerCT j).2 R hRQ (g * s⁻¹)).congr_mono hD₀
            (fun _ h => mem_iInter.mp h.2 j) (fun _ _ => rfl)
        simpa only [mul_comm] using h.mul_exp (ell j)
      exact hsum.congr_mono hD₀ Subset.rfl (fun lam h => hCT lam h g)
    have hlab (j : Fin q) := relativeEisensteinRegularAffineLabels (𝓕 := fam) D hIQ hRQ t hBot hL.1
      hLevi rho hsmooth hrho (φ j) (hφ j)
    choose lab deg B₂ hsign hExpand using hlab
    obtain ⟨B₃, hB₃⟩ := Finite.exists_le B₂
    let X := Σ j : Fin q, Fin (lab j).size
    let d := (Fintype.equivFin X).symm
    let a : fam.AffineExponentLabels I R :=
      ⟨Fintype.card X, fun p => (lab (d p).1).linear (d p).2, fun p => (lab (d p).1).offset (d p).2⟩
    obtain ⟨p, ⟨c⟩⟩ := exists_complexParameterEquiv hG (fam.isCompatible I).parabolic
    let W := {z | r.IsRegularParameter hA hT (max B₁ B₃) (c z)}
    have hOpen : IsOpen W := r.isOpen_regularParameter_inCoordinates hA hT _ c
    have hNonempty : W.Nonempty := r.nonempty_regularParameter_inCoordinates hA hT _ c
    have hPatch (z : Fin p → ℂ) (hz : z ∈ W) (hz' : c z ∈ D₀) :
        ∃ f : Fin a.size → AdelicGroupPoints F G → ℂ,
          (∀ j, fam.HasUnnormalizedExponent R (a.label j (c z)) (f j)) ∧
          fam.constantTerm R (E (c z)) = ∑ j, f j := by
      have hp (j : Fin q) := hExpand j (c z) (isRegularParameter_mono r hA hT
        ((hB₃ j).trans (le_max_right _ _)) hz)
      choose f hf he using hp
      let g (x : X) (y : AdelicGroupPoints F G) := Complex.exp (ell x.1 (c z)) * f x.1 x.2 (y * s⁻¹)
      refine ⟨fun j => g (d j), fun j => ⟨deg (d j).1, fam.hasPolynomialOrbit_const_mul R
        (polynomialOrbit_translate fam R (hf (d j).1 (d j).2) s⁻¹) _⟩, ?_⟩
      have hF (j : Fin q) := (hRegOn (c z) (isRegularParameter_mono r hA hT (le_max_left _ _) hz) j).1
      funext y
      rw [hCT (c z) hz', Equiv.sum_comp d g, Fintype.sum_sigma]
      simp only [Finset.sum_apply, g, ← Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hF j, he j, Finset.sum_apply]
    refine ⟨a, ⟨_, hReal.1, hReal.2, fun x hx => ?_⟩,
      hasRelativeAffineEdgeSigns_of_hasAffineEdgeSigns hG hi hν D Q.val I R a
        (fun j => hsign (d j).1 (d j).2)⟩
    have hD : imaginaryParameter F (fam.P I) (e x) ∈ D₀ := hx
    simpa only [AffineExponentLabels.label] using
      fam.exists_constantTerm_polynomialOrbit_of_regularAffineLabels R hRQ hKmax hKmin rho hsmooth hrho
        E hMerR a.linear a.offset c hOpen hNonempty hPatch hD (hAuto (e x) hD.1)
  classical
  choose a ha using fun R : {R : Langlands.Global.StandardIndex F G i ν // R ≤ Q} => hR R.val R.property
  let labels (R : Langlands.Global.StandardIndex F G i ν) : fam.AffineExponentLabels I R :=
    if hr : R ≤ Q then a ⟨R, hr⟩ else ⟨0, Fin.elim0, Fin.elim0⟩
  refine ⟨labels, fun R hRQ => ?_⟩
  have hRQ' : R ≤ Q := hRQ
  have hl : labels R = a ⟨R, hRQ'⟩ := dite_eq_left_of_eq_true (eq_true hRQ')
  have h := ha ⟨R, hRQ'⟩
  rw [hQ] at h
  rw [hl]
  exact h

end Langlands.Global
