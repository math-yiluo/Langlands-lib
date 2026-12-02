import Langlands.Global.AdelicOnAxisEqualLeviInducingPart
import Langlands.Global.AdelicSectorRegularizedTestedDecay
import Langlands.Global.AdelicWeakPairingFiniteAssembly
import Langlands.Global.AdelicAffineRegularizedSpectralPairing
import Langlands.Global.AdelicTruncationCorootPairing
import Langlands.Global.AdelicWeakConstantTermUnitaryComponents
import Langlands.Global.AdelicWeakConstantTermComponentPairingIntegrableProof
import Langlands.Global.AdelicWeakConstantTermAssembly
import Langlands.Global.AdelicNormalizedExponentDecompositionReduction
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Automorphic.GroupSchemeHarishChandraFinitenessProof
import Langlands.Global.LocalWavePacketMainTermWeylSets

/-! # Labelled weak pairing data of an Eisenstein series

For a proper standard parabolic `P`, a square-integrable inducing form `φ` and a meromorphic
continuation `E` of the Eisenstein series `E(P, φ, λ)`, holomorphic on a domain containing the
imaginary axis, this module produces the spectral data
that `TruncationAnalyticAssemblyStatement` (module `AdelicTruncationAnalyticAssembly`) takes as
inputs: fixed affine exponent labels `λ ↦ sλ − μ` (Delorme 2023, (7.12), journal p. 25), the
unitary pairing data of the weak constant terms of `E(λ)` and of a test form `Φ` at every point of
the imaginary axis, an open dense complex domain `D` meeting the imaginary axis in the generic
region of the labels, and functions `f T` holomorphic on `D` with local hyperplane presentations
that equal the regularized pairing `ω^T_{P_0}` on the imaginary axis and test to zero along every
truncation sector (Delorme's Lemma 7.6, journal p. 32).

The statement `EisensteinLabelledPairingDataStatement` assumes
`OnAxisEqualLeviEisensteinInducingPartStatement` (the inducing part of the weak constant terms,
Delorme (4.3) with (4.6), journal pp. 16–18, at every imaginary point); everything else is proved
from Library theorems: the unitary components of the weak constant terms of `Φ`, the finite
assembly `weakPairingFiniteAssembly`, the presentation `affineRegularizedSumPresentation` and the
sector decay `sectorRegularizedTestedDecay`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter MeasureTheory Set TensorProduct
open scoped CategoryTheory.MonObj Topology ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic ImaginaryAxis AdelicSiegelFactors
  Langlands.Aubert.General.RationalPointFamily

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Param[" P "]" => ComplexCharacterParameter F (fam.P P)
local notation "Fun" => (AdelicGroupPoints F G → ℂ)

omit [NumberField F] in
/-- The pairing of an imaginary parameter `i y` with a real dual vector is `i ⟨y, H⟩`. -/
private theorem labelled_pairing_imaginary {H : GroupScheme (Spec (CommRingCat.of F))}
    (y : RealCharacterParameter F H) (Y : RealCharacterDual F H) :
    complexParameterPairing F H (imaginaryParameter F H y) Y =
      Complex.I * (realParameterPairing F H y Y : ℂ) := by
  induction y using TensorProduct.inductionOn with
  | tmul t χ =>
    change complexParameterPairing F H (((t : ℂ) * Complex.I) ⊗ₜ[ℤ] χ) Y = _
    simp only [complexParameterPairing_tmul, realParameterPairing_tmul, Complex.ofReal_mul]
    ring
  | add x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, Complex.ofReal_add, mul_add, hx, hx']

/-- The central translate by the unit is the identity. -/
private theorem labelled_centralTranslate_one (f : Fun) :
    fam.centralTranslate (1 : fam.positiveSplitComponent fam.top) f = f := by
  funext g
  change f (g * map F (fam.P fam.top) G (fam.p fam.top) 1) = f g
  rw [map_one, mul_one]

omit [NumberField F] in
/-- A standard index other than the top one has a nonempty set of relative simple roots. -/
private theorem labelled_relativeSimpleRoots_nonempty {Q : Idx} (hQ : Q ≠ fam.top) :
    (fam.relativeSimpleRoots Q).Nonempty := by
  classical
  by_contra h
  apply hQ
  apply Subtype.ext
  change Q.val = simpleRelativeRoots fam.i fam.ν
  refine le_antisymm Q.property fun α hα => ?_
  by_contra hαQ
  apply h
  refine ⟨α, Finset.mem_filter.mpr ⟨?_, hαQ⟩⟩
  exact (ArthurTruncation.mem_simpleFinset _ _).mpr hα

/-- No Weyl class carries the full set of simple roots onto the simple roots of a proper
standard index. -/
private theorem labelled_not_top_of_match {P : Idx} (hP : P ≠ fam.top)
    (w : relativeWeylGroup fam.i)
    (hw : schemeWeylCharacterAction fam.i w '' (fam.top).val = P.val) : False := by
  apply hP
  apply Subtype.ext
  have hfin : (simpleRelativeRoots fam.i fam.ν).Finite := fam.finite_simpleRoots
  have hcard : (P.val).ncard = (simpleRelativeRoots fam.i fam.ν).ncard := by
    rw [← hw]
    exact Set.ncard_image_of_injective _ (schemeWeylCharacterAction fam.i w).injective
  exact Set.eq_of_subset_of_ncard_le P.property hcard.ge hfin

open Classical in
/-- Extension by zero of a function holomorphic on an open set to the open dense union of
that set with the complement of its closure. -/
private theorem labelled_extension {n : ℕ} {W : Set (Fin n → ℂ)} (hW : IsOpen W)
    {g : (Fin n → ℂ) → ℂ} (hg : DifferentiableOn ℂ g W) :
    IsOpen (W ∪ (closure W)ᶜ) ∧ Dense (W ∪ (closure W)ᶜ) ∧
      DifferentiableOn ℂ (fun s => if s ∈ W then g s else 0) (W ∪ (closure W)ᶜ) := by
  classical
  refine ⟨hW.union isClosed_closure.isOpen_compl, ?_, ?_⟩
  · rw [dense_iff_closure_eq, closure_union, eq_univ_iff_forall]
    intro s
    by_cases hs : s ∈ closure W
    · exact Or.inl hs
    · exact Or.inr (subset_closure hs)
  · intro s hs
    apply DifferentiableAt.differentiableWithinAt
    rcases hs with hs | hs
    · have hev : (fun t => if t ∈ W then g t else 0) =ᶠ[𝓝 s] g :=
        Filter.eventually_of_mem (hW.mem_nhds hs) fun t ht => by simp [ht]
      exact (hg.differentiableAt (hW.mem_nhds hs)).congr_of_eventuallyEq hev
    · have hev : (fun t => if t ∈ W then g t else 0) =ᶠ[𝓝 s] fun _ => 0 :=
        Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hs) fun t ht => by
          have htW : t ∉ W := fun htW => ht (subset_closure htW)
          simp [htW]
      exact (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq hev


omit [NumberField F] in
/-- Evaluation of the complex parameter pairing at a fixed real dual vector, as a complex linear
form on the parameters. -/
private def labelledPairingAt {H : GroupScheme (Spec (CommRingCat.of F))}
    (v : RealCharacterDual F H) : ComplexCharacterParameter F H →ₗ[ℂ] ℂ where
  toFun lam := complexParameterPairing F H lam v
  map_add' x y := by rw [map_add, LinearMap.add_apply]
  map_smul' c x := by rw [map_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- Real coordinates are `-i` times the imaginary slice. -/
private theorem labelled_real_eq_smul {n : ℕ} (x : Fin n → ℝ) :
    (fun j => (x j : ℂ)) = (-Complex.I) • imaginarySlice x := by
  funext j
  simp only [imaginarySlice, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

/-- **Labelled weak pairing data of an Eisenstein series on the imaginary axis.**

Assume the on-axis equal-Levi inducing part of the weak constant terms of `E(P, φ, λ)`. For a
proper standard parabolic `P`, a square-integrable inducing form `φ`, a log-square-integrable
automorphic form `Φ`, a function `E` of the parameter whose scalar evaluations `λ ↦ E λ g` are
meromorphic on the whole parameter space in linear coordinates with domain of holomorphy a set
`DE` containing the imaginary axis (`IsMeromorphicInCoordinatesOn`, so they are holomorphic on
`DE`, in particular at every imaginary parameter) and which equals the Eisenstein series of `φ`
in a regular chamber, a
complex chart `ec` of the parameters whose imaginary slice is the imaginary axis through the
real chart `eI`, and a linear chart `eT` of `𝔞_0`, there
are fixed affine exponent labels `L`, unitary pairing data `e₀ x` at every real chart point, an
open dense complex domain `D` and functions `f T` such that:
the labels have nonvanishing coroot values somewhere on the imaginary slice; `D` meets the
imaginary slice exactly in the generic region of `L`; at every real chart point the data `e₀ x`
describe the extended pairings of the weak constant terms of `E` and `Φ` at the unit central
translate, with exponents among the labels; every `f T` is holomorphic on `D`, has the local
hyperplane presentation there, and equals the regularized pairing of `e₀ x` on the imaginary
slice; and every smooth compactly supported test supported in the generic region tests `f` to
zero along every truncation sector. -/
def EisensteinLabelledPairingDataStatement : Prop :=
  OnAxisEqualLeviEisensteinInducingPartStatement →
  ∀ {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K),
  IsMaximalCompactSubgroup F G K →
  (∀ Q : Idx, IsMaximalCompactSubgroup F (fam.M Q)
    (K.comap (map F (fam.M Q) G (fam.l Q ≫ fam.p Q)).toMonoidHom)) →
  IsPositiveTorusCompatible F G fam.T fam.i fam.ν fam.T (𝟙 fam.T) K →
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N)), 0 < N → IsClosedSubgroup rho →
  ∀ (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth)
    (vol : Idx → ℝ) (P : Idx) (φ Φ : Fun), P ≠ fam.top →
  IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc (fam.p P) (fam.iU P) (fam.l P) φ →
  IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
  ∀ (r : ParabolicRootPresentation (fam.p P) (fam.l P) (fam.a P))
    (_ : Mono r.data.i.hom.hom.left) (_ : Fintype (relativeWeylGroup r.data.i))
    (_ : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left)
    (hA : IsSplitTorus (fam.A P).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (E : Param[P] → Fun) (DE : Set Param[P]),
    range (imaginaryParameter F (fam.P P)) ⊆ DE →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE) →
    (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
      E lam = (fam.isIwasawaCompact_index hK P).eisensteinSeries φ lam) →
  ∀ {n m : ℕ} (ec : (Fin n → ℂ) ≃ₗ[ℂ] Param[P])
    (eI : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P P)),
    (∀ x, ec (imaginarySlice x) = imaginaryParameter F (fam.P P) (eI x)) →
  ∀ eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ),
  ∃ (L : ∀ Q : Idx, fam.AffineExponentLabels P Q)
    (e₀ : (Fin n → ℝ) → ∀ Q : Idx, fam.UnitaryPairingExpansion Q)
    (D : Set (Fin n → ℂ)) (f : V fam.T → (Fin n → ℂ) → ℂ),
    (∀ Q (k : Fin (L Q).size) (α : fam.relativeSimpleRoots Q), ∃ x : Fin n → ℝ,
      fam.corootValue Q ((L Q).label k (ec (imaginarySlice x))) α ≠ 0) ∧
    IsOpen D ∧ Dense D ∧
    imaginarySlice ⁻¹' D = {x | ec (imaginarySlice x) ∈ fam.genericParameterRegion P L} ∧
    (∀ x, fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK 1
        (E (ec (imaginarySlice x))) Φ (e₀ x) ∧
      ∀ Q, (e₀ x Q).IsLabelledBy (L Q) (ec (imaginarySlice x))) ∧
    (∀ T, DifferentiableOn ℂ (f T) D ∧ HasImaginaryHyperplanePresentation (f T) D ∧
      ∀ x, f T (imaginarySlice x) = fam.regularizedPairing vol (e₀ x) T) ∧
    ∀ δ : ℝ, 0 < δ → ∀ β : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ β → HasCompactSupport β →
      tsupport β ⊆ {x | ec (imaginarySlice x) ∈ fam.genericParameterRegion P L} →
      Tendsto (fun t => ∫ x, β x • f (eT.symm t) (imaginarySlice x))
        (comap (fun t : Fin m → ℝ => ‖t‖) atTop ⊓ 𝓟 (fam.truncationSector eT δ)) (𝓝 0)

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Take the on-axis inducing data of `E` (Weyl conjugations `c Q i` with retractions `π Q i`,
square-integrable vectors and coefficients holomorphic on an open set `hol` containing the
imaginary slice) and the unitary components of the weak constant terms of `Φ` (frequencies
`freq Q j`). For every `Q`, `weakPairingFiniteAssembly` with the linear maps
`A_i = weylParameter (c Q i) (π Q i)` and the exponents `μ_j = i·freq Q j` gives the labels
`λ ↦ A_i λ − μ_j`, polynomials `poly Q i j` and, at every imaginary point, the pairing data
`e₀ x Q`. The function `f T` is the affine regularized sum over the triples `(Q, i, j)` with
coefficients `vol Q · coeff Q i` (extended by zero off `hol`) on `W = hol ∪ (closure hol)ᶜ`, and
`D` is `W` intersected with the generic region. Its presentation comes from
`affineRegularizedSumPresentation`, its values from the cone-integral identity of the assembly,
and its tested decay from `sectorRegularizedTestedDecay`; there `Δ_Q` is nonempty because no Weyl
class carries all simple roots onto those of `P ≠ G`, and a positive direction is the preimage of
the sum of the dual vectors of the coroots under the real Weyl transport. -/
theorem eisensteinLabelledPairingData : fam.EisensteinLabelledPairingDataStatement := by
  classical
  intro hInd K hK hMax hLevi hTorus N d rho hN hrho hsmooth hcalc vol P φ Φ hP hφ hΦ r hi hW hF
    hA hT E DE hDE hEmer hEreg n m ec eI hec eT
  -- The on-axis inducing data.
  obtain ⟨count, a, c, π, vectors, coeff, hol, identity, hhol, hAxis, hπ, hConj, hMatch, hVec,
    hCoeff, -, -, -, -, hPart⟩ :=
    hInd F G fam K hK hMax hLevi hTorus rho hN hrho hsmooth hcalc P φ hP hφ r hi hW hF hA hT E DE
      hDE hEmer hEreg eI
  choose EQ hEQ hOrth using hPart
  have hLm (x : Fin n → ℝ) : realChart eI (imaginarySlice x) = ec (imaginarySlice x) := by
    rw [hec, show imaginarySlice x = (fun j => (x j : ℂ) * Complex.I) from
      funext fun _ => mul_comm _ _, realChart_I_mul]
  have hxOf (x : Fin n → ℝ) : (fun j => (ec.symm (ec (imaginarySlice x)) j).im) = x := by
    funext j
    simp [imaginarySlice]
  -- The unitary components of the weak constant terms of the test form.
  have hDec : AdelicAutomorphicExponentDecompositionStatement :=
    adelicNormalizedExponentDecompositionReduction parabolicHarishChandraFiniteness
  have hCTAut : AdelicStandardConstantTermAutomorphyStatement := by
    intro F _ _ G _ _ _ _ K _ _ rho hsmooth _ hrho fam _ Q₁ Q₂ hQP f hf
    exact constantTermAutomorphy F G fam (K.comap (ofInfinite F G).toMonoidHom) rho hsmooth hrho
      Q₂ Q₁ hQP f hf
  have hTest : ∀ Q : Idx, ∃ w,
      fam.IsWeakConstantTerm hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q Φ w :=
    fun Q => logSquareIntegrableWeakConstantTermExistence_of_automorphy hCTAut hDec F G
      fam.connectedReductive K rho hsmooth hcalc hMax hrho fam hK Φ hΦ Q
  choose ψQ hψQ using hTest
  choose size freq component hDistinct hSum hExponent hAut hIntegrable using fun Q =>
    weakConstantTermUnitaryComponents weakConstantTermComponentPairingIntegrable F G K rho
      hsmooth hcalc hMax hrho fam hK Φ hΦ Q (ψQ Q) (hψQ Q)
  -- Fixed labels and polynomials for every target.
  have hAsm (Q : Idx) := fam.weakPairingFiniteAssembly P Q (fam.isIwasawaCompact_index hK Q) rho
    hsmooth hcalc (fun i => weylParameter (fam.l P) (c Q i) (π Q i))
    (fun i lam => coeff Q i (ec.symm lam)) (vectors Q)
    (fun j => imaginaryParameter F (fam.P Q) (freq Q j)) (component Q)
    (fun lam => EQ (fun j => (ec.symm lam j).im) Q) (hVec Q)
    (fun j => ⟨hExponent Q j, parameterRealPart_imaginaryParameter _⟩)
    (fun i j y hy => hIntegrable Q j (vectors Q i) (hVec Q i) y hy)
  choose L poly hLab hLab' hExp using hAsm
  -- The pairing data at every imaginary point.
  have hxI (x : Fin n → ℝ) : (fun j => (imaginarySlice x j).im) = x := by
    funext j
    simp [imaginarySlice]
  have hPt (x : Fin n → ℝ) (Q : Idx) := hExp Q (ec (imaginarySlice x))
    (fun i => by
      rw [hec, weylParameter_imaginaryParameter, parameterRealPart_imaginaryParameter])
    (by
      have h := hOrth x Q
      rw [hLm x] at h
      rwa [LinearEquiv.symm_apply_apply, hxI])
  choose s φs e₀ hTw hNorm hLabel hEval hCone using hPt
  simp only [LinearEquiv.symm_apply_apply] at hCone
  -- The finite index set of the regularized sum.
  let : Finite Idx := fam.finite_standardIndex
  let : Fintype Idx := Fintype.ofFinite _
  let Ix := Σ Q : Idx, Fin (count Q) × Fin (size Q)
  let lin (u : Ix) (α : fam.relativeSimpleRoots u.1) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
    (labelledPairingAt (fam.relativeCoroot u.1 α)).comp
      ((weylParameter (fam.l P) (c u.1 u.2.1) (π u.1 u.2.1)).comp ec.toLinearMap)
  let b (u : Ix) (α : fam.relativeSimpleRoots u.1) : ℂ :=
    -fam.corootValue u.1 (imaginaryParameter F (fam.P u.1) (freq u.1 u.2.2)) α
  let cf (u : Ix) (s : Fin n → ℂ) : ℂ :=
    if s ∈ hol then (vol u.1 : ℂ) * coeff u.1 u.2.1 s else 0
  let W := hol ∪ (closure hol)ᶜ
  let D := W ∩ {s | ∀ u α, lin u α s + b u α ≠ 0}
  let f (T : V fam.T) := affineRegularizedSum (fun u α s => lin u α s + b u α) cf
    (fun u α => fam.weightCoordinate u.1 T α) (fun u => poly u.1 u.2.1 u.2.2)
  have hZ (u : Ix) (α : fam.relativeSimpleRoots u.1) (s : Fin n → ℂ) :
      lin u α s + b u α = fam.corootValue u.1
        (weylParameter (fam.l P) (c u.1 u.2.1) (π u.1 u.2.1) (ec s) -
          imaginaryParameter F (fam.P u.1) (freq u.1 u.2.2)) α := by
    simp only [lin, b, corootValue, sub_eq_add_neg, map_add, map_neg, LinearMap.add_apply,
      LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rfl
  have hGen (s : Fin n → ℂ) :
      (∀ u α, lin u α s + b u α ≠ 0) ↔ ec s ∈ fam.genericParameterRegion P L := by
    constructor
    · intro h Q k α
      obtain ⟨i, j, hl, ho⟩ := hLab Q k
      have h' := h ⟨Q, i, j⟩ α
      rw [hZ] at h'
      simpa only [AffineExponentLabels.label, hl, ho, sub_eq_add_neg] using h'
    · rintro h ⟨Q, i, j⟩ α
      obtain ⟨k, hl, ho⟩ := hLab' Q i j
      rw [hZ]
      have h' := h Q k α
      simpa only [AffineExponentLabels.label, hl, ho, sub_eq_add_neg] using h'
  have hSet : {s | ∀ u α, lin u α s + b u α ≠ 0} = ec ⁻¹' fam.genericParameterRegion P L :=
    Set.ext hGen
  -- Nonvanishing witnesses for the labels and for the summands.
  have hNe : ∀ Q (k : Fin (L Q).size) (α : fam.relativeSimpleRoots Q), ∃ x : Fin n → ℝ,
      fam.corootValue Q ((L Q).label k (ec (imaginarySlice x))) α ≠ 0 := by
    intro Q k α
    obtain ⟨i, j, hl, ho⟩ := hLab Q k
    let : IsIso (c Q i) := (hConj Q i).isIso
    obtain ⟨x, hx⟩ := fam.exists_imaginary_weylCoroot_ne_zero Q P ec (c Q i) (π Q i) (hπ Q i)
      (-imaginaryParameter F (fam.P Q) (freq Q j)) α
    exact ⟨x, by simpa only [AffineExponentLabels.label, hl, ho] using hx⟩
  have hnz (u : Ix) (α : fam.relativeSimpleRoots u.1) :
      ∃ x : Fin n → ℝ, lin u α (imaginarySlice x) + b u α ≠ 0 := by
    let : IsIso (c u.1 u.2.1) := (hConj u.1 u.2.1).isIso
    obtain ⟨x, hx⟩ := fam.exists_imaginary_weylCoroot_ne_zero u.1 P ec (c u.1 u.2.1)
      (π u.1 u.2.1) (hπ u.1 u.2.1) (-imaginaryParameter F (fam.P u.1) (freq u.1 u.2.2)) α
    exact ⟨x, by rw [hZ, sub_eq_add_neg]; exact hx⟩
  obtain ⟨hDo, hDd, -, -⟩ := fam.open_dense_genericParameterRegion P L ec hNe
  -- The coefficient domain.
  obtain ⟨hWo, hWd, -⟩ := labelled_extension hhol (g := fun _ => (0 : ℂ))
    (differentiableOn_const 0)
  have hAxisW : range (imaginarySlice (n := n)) ⊆ W := fun s hs => Or.inl (hAxis hs)
  have hcf (u : Ix) : DifferentiableOn ℂ (cf u) W :=
    (labelled_extension hhol ((hCoeff u.1 u.2.1).const_mul (vol u.1 : ℂ))).2.2
  -- The linear parts are real on real vectors.
  have hlinI (u : Ix) (α : fam.relativeSimpleRoots u.1) (x : Fin n → ℝ) :
      lin u α (imaginarySlice x) = Complex.I * (realParameterPairing F (fam.P u.1)
        (realWeylParameter (fam.l P) (c u.1 u.2.1) (π u.1 u.2.1) (eI x))
        (fam.relativeCoroot u.1 α) : ℂ) := by
    simp only [lin, LinearMap.comp_apply, LinearEquiv.coe_coe, hec,
      weylParameter_imaginaryParameter]
    exact labelled_pairing_imaginary _ _
  have hlinR (u : Ix) (α : fam.relativeSimpleRoots u.1) (x : Fin n → ℝ) :
      lin u α (fun j => (x j : ℂ)) = (realParameterPairing F (fam.P u.1)
        (realWeylParameter (fam.l P) (c u.1 u.2.1) (π u.1 u.2.1) (eI x))
        (fam.relativeCoroot u.1 α) : ℂ) := by
    rw [labelled_real_eq_smul, map_smul, hlinI, smul_eq_mul, ← mul_assoc, neg_mul,
      Complex.I_mul_I, neg_neg, one_mul]
  have hreal (u : Ix) (α : fam.relativeSimpleRoots u.1) (x : Fin n → ℝ) :
      (lin u α (fun j => (x j : ℂ))).im = 0 := by
    rw [hlinR]
    exact Complex.ofReal_im _
  have hbre (u : Ix) (α : fam.relativeSimpleRoots u.1) : (b u α).re = 0 := by
    simp only [b, corootValue, labelled_pairing_imaginary, Complex.neg_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hne (u : Ix) : (fam.relativeSimpleRoots u.1).Nonempty := by
    obtain ⟨Q, i, j⟩ := u
    apply labelled_relativeSimpleRoots_nonempty
    intro hQ
    subst hQ
    exact fam.labelled_not_top_of_match hP _ (hMatch fam.top i)
  have hpos (u : Ix) : ∃ x : Fin n → ℝ, ∀ α, 0 < (lin u α (fun j => (x j : ℂ))).re := by
    obtain ⟨Q, i, j⟩ := u
    obtain ⟨-, -, πP, -, -, hπP, -⟩ := (fam.isCompatible P).levi.exists_unipotentRadical_retraction
    obtain ⟨σ, hσ⟩ := (hConj Q i).exists_realWeylParameter_linearEquiv
      (fam.isCompatible P).levi (fam.isCompatible Q).levi hπP (hπ Q i)
    choose y hy using fam.relativeCorootDuality Q
    refine ⟨eI.symm (σ.symm (∑ β, y β)), fun α => ?_⟩
    have hσy : realWeylParameter (fam.l P) (c Q i) (π Q i) (eI (eI.symm (σ.symm (∑ β, y β)))) =
        ∑ β, y β := by
      rw [LinearEquiv.apply_symm_apply, ← hσ]
      exact σ.apply_symm_apply _
    have hsum : realParameterPairing F (fam.P Q) (∑ β, y β) (fam.relativeCoroot Q α) = 1 := by
      rw [map_sum, LinearMap.sum_apply]
      simp only [hy, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hlinR]
    change 0 < ((realParameterPairing F (fam.P Q) (realWeylParameter (fam.l P) (c Q i) (π Q i)
      (eI (eI.symm (σ.symm (∑ β, y β))))) (fam.relativeCoroot Q α) : ℝ) : ℂ).re
    rw [hσy, hsum, Complex.ofReal_re]
    exact one_pos
  refine ⟨L, e₀, D, f, hNe, hWo.inter (hSet ▸ hDo), hWd.inter_of_isOpen_left (hSet ▸ hDd) hWo,
    ?_, ?_, ?_, ?_⟩
  · ext x
    change (imaginarySlice x ∈ W ∧ ∀ u α, lin u α (imaginarySlice x) + b u α ≠ 0) ↔
      ec (imaginarySlice x) ∈ fam.genericParameterRegion P L
    rw [hGen]
    exact ⟨fun h => h.2, fun h => ⟨hAxisW ⟨x, rfl⟩, h⟩⟩
  · intro x
    refine ⟨fun Q => ⟨EQ (fun j => (ec.symm (ec (imaginarySlice x)) j).im) Q, ψQ Q, s x Q, φs x Q,
      ?_, hψQ Q, hTw x Q, ?_⟩, hLabel x⟩
    · rw [hxOf x, ← hLm x]
      exact hEQ x Q
    · simp only [labelled_centralTranslate_one]
      rw [hSum Q]
      exact hNorm x Q
  · intro T
    have hPres := affineRegularizedSumPresentation (n := n)
      (σ := fun u : Ix => fam.relativeSimpleRoots u.1) lin b cf
      (fun u α => fam.weightCoordinate u.1 T α) (fun u => poly u.1 u.2.1 u.2.2) W hWo hAxisW hcf
      hreal hnz
    refine ⟨hPres.1, hPres.2, fun x => ?_⟩
    have hcfx (u : Ix) : cf u (imaginarySlice x) =
        (vol u.1 : ℂ) * coeff u.1 u.2.1 (imaginarySlice x) :=
      by simp only [cf, hAxis ⟨x, rfl⟩, ↓reduceIte]
    change ∑ u : Ix, cf u (imaginarySlice x) *
        (Complex.exp (∑ α, (fam.weightCoordinate u.1 T α : ℂ) * (lin u α (imaginarySlice x) +
          b u α)) * negativeOrthantRegularizedIntegral
            (fun α => lin u α (imaginarySlice x) + b u α)
            (polynomialShift (fun α => fam.weightCoordinate u.1 T α) (poly u.1 u.2.1 u.2.2))) = _
    simp only [hcfx, hZ]
    rw [Fintype.sum_sigma]
    simp only [regularizedPairing, finsum_eq_sum_of_fintype, hCone, Fintype.sum_prod_type,
      Finset.mul_sum, mul_assoc]
  · intro δ hδ β hβ hβc hβU
    exact fam.sectorRegularizedTestedDecay eT (fun u : Ix => u.1) lin b cf
      (fun u => poly u.1 u.2.1 u.2.2) W {x | ec (imaginarySlice x) ∈ fam.genericParameterRegion P L}
      hWo hcf hreal hbre hne hpos
      (fun x hx => ⟨hAxisW ⟨x, rfl⟩, (hGen _).mpr hx⟩) δ hδ β hβ hβc hβU

end Langlands.Global.StandardParabolicFamily
