import Langlands.Shimura.Unitary.HarrisNormalizedCochainForms
import Langlands.Shimura.Unitary.HarrisNormalizedSmoothCohomology
import Langlands.Shimura.PEL.HarrisTaylorCMCochainFormsInjectivity

/-! # Relative cohomology and normalized section cohomology -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra _root_.CategoryTheory CategoryTheory.Limits KottwitzReal
  Langlands.Archimedean HarishChandraPair Langlands.Analysis Langlands.Cohomology groupCohomology
open scoped Classical TensorProduct ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower E F A]
  [Module.Finite ℚ A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "Gℚ" => (σ).similitudes
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "Gᵘ" => HarrisUnitaryGroup (r + 1) I d
local notation "Kc" => harrisUnitaryCompact (r + 1) I d
local notation "L" => HarrisUnitaryLieAlgebra (r + 1) I
local notation "Q" => harrisUnitaryStabilizerPair (r + 1) I d
local notation "B" => harrisNegativeBallSet r
local notation "hB" => isOpen_harrisNegativeBallSet r
local notation "Inv" => Rep.invariantsFunctor ℂ Gℚ
local notation "j" => (harrisArchimedeanInvolution (r + 1) I d).unitaryInclusion

private local instance : Fintype I := Fintype.ofFinite I

variable {W : Type} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]

variable (χ : positiveRealScalars →* ℂˣ) (U : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints)
  (τ : Representation ℂ (D.rationalInvolution.Points ℝ) W)
  (ξ : HarrisUnitaryLieAlgebra (r + 1) (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ W)
  (e : W ≃ₗ[ℂ] V) (hξ : IsHarrisUnitaryDifferential (D.normalizedUnitaryCoefficientRep C τ) ξ)
  (hτ : ∀ (a : positiveRealScalars) (w : W),
    τ (scalarPoint D.rationalInvolution a.val) w = (χ a : ℂ)⁻¹ • w)
  (hD : D.IsDivision)

local notation "Aχ" => D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ
local notation "Forms" => fixedVectors (R := ℂ) (V := Aχ)
  (D.automorphicCharacterFiniteAction C (D.positiveRealScalarStabilizer C) χ) U.subgroup
local notation "ρu" => D.normalizedUnitaryCoefficientRep C τ
local notation "ρw" => (ρu).comp (Kc).subtype
local notation "ρT" => (D.harrisLevelUnitaryKAction C U χ).tprod ρw
local notation "πT" => lieTensorRepresentation (D.harrisLevelUnitaryLieAction C U χ) ξ
local notation "τn" => D.normalizedRationalCoefficientRep τ e
local notation "R" => D.normalizedSmoothResolution C hD U τn
local notation "Alt(" q ")" => (Fin r → ℂ) [⋀^Fin q]→L[ℝ] V
local notation "Δ(" s "," g ")" => D.normalizedChartLatticeAt C U ((s).out, g)
local notation "eFrame(" s ")" => D.normalizedFrameCoordinates τ e s

private local instance : AddCommGroup Aχ := Submodule.addCommGroup _
private local instance : AddCommGroup Forms := Submodule.addCommGroup _
private local instance (Δ : Subgroup Gᵘ) :
    AddCommGroup (harrisUnitarySmoothQuotient (r + 1) I d Δ) :=
  Submodule.addCommGroup _
private local instance {X : Type} [AddCommGroup X] [Module ℂ X]
    (ρX : Representation ℂ Kc X) (πX : L →ₗ⁅ℂ⁆ Module.End ℂ X) (q : ℕ) :
    AddCommGroup ((Q).cocycles ρX πX q) :=
  Submodule.addCommGroup _

include hτ in
/-- The form of a relative cocycle is a rationally invariant closed section. -/
def normalizedCocycleForms (q : ℕ) :
    (Q).cocycles ρT πT q →ₗ[ℂ] (Inv).obj ((R).cycles q) := by
  let a₀ := D.normalizedCochainBallSections C χ U τ ξ e hξ q
  let f : (Q).cocycles ρT πT q →ₗ[ℂ] D.NormalizedLevelSet U → closedForms V hB q :=
    LinearMap.pi fun p => (((smoothSections B (Alt(q))).subtype ∘ₗ LinearMap.proj p) ∘ₗ a₀ ∘ₗ
      ((Q).cocycles ρT πT q).subtype).codRestrict _ (fun a => by
        change (a₀ a.val p).val ∈ closedForms V hB q
        refine ⟨(a₀ a.val p).property, fun x hx => ?_⟩
        have hd := D.normalizedCochainBallSections_derivative C χ U τ ξ e hξ p
          a.property.1 (Submodule.zero_mem ((Q).cochains ρT πT (q + 1))) a.property.2
        have hz := congrFun hd x
        rw [formDerivative, Set.indicator_of_mem hx, map_zero] at hz
        exact hz)
  let t := D.normalizedClosedFormTransport C U τn q
  change (Q).cocycles ρT πT q →ₗ[ℂ] t.sections.ρ.invariants
  refine f.codRestrict _ (fun a γ => ?_)
  have ha := (D.normalizedInvariantCochainForms C χ U τ ξ e hξ hτ q ⟨a.val, a.property.1⟩).property γ
  funext p
  apply Subtype.ext
  exact congrArg (fun z : D.NormalizedLevelSet U → smoothSections B (Alt(q)) => (z p).val) ha

include hτ in
/-- The closed section of a cocycle has the underlying form of that cochain. -/
theorem normalizedCocycleForms_apply (q : ℕ) (a : (Q).cocycles ρT πT q) (p : D.NormalizedLevelSet U) :
    (((D.normalizedCocycleForms C χ U τ ξ e hξ hτ hD q a).val :
      D.NormalizedLevelSet U → closedForms V hB q) p).val =
      (D.normalizedCochainBallSections C χ U τ ξ e hξ q a.val p).val := rfl

include hτ in
private theorem normalizedCocycleForms_eq_derivative {q : ℕ} (a : (Q).cocycles ρT πT (q + 1))
    (b : (Q).cochains ρT πT q) (hd : chevalleyEilenbergDifferential πT q b.val = ⇑a.val) :
    (Inv).map ((R).differential q) (D.normalizedInvariantCochainForms C χ U τ ξ e hξ hτ q b) =
      D.normalizedCocycleForms C χ U τ ξ e hξ hτ hD (q + 1) a := by
  apply Subtype.ext
  funext p
  apply Subtype.ext
  exact D.normalizedCochainBallSections_derivative C χ U τ ξ e hξ p b.property a.property.1 hd

include hτ in
private def normalizedCocycleToSectionCohomology (q : ℕ) :
    (Q).cocycles ρT πT q →ₗ[ℂ] groupCohomology (D.normalizedLevelSections U (Rep.of τn)) q :=
  (D.normalizedInvariantFormsToCohomology C hD U τn q).hom ∘ₗ
    D.normalizedCocycleForms C χ U τ ξ e hξ hτ hD q

include hτ in
private theorem coboundaries_le_ker_normalizedCocycleToSectionCohomology (q : ℕ) :
    (Q).coboundaries ρT πT q ≤
      LinearMap.ker (D.normalizedCocycleToSectionCohomology C χ U τ ξ e hξ hτ hD q) := by
  cases q with
  | zero => exact bot_le
  | succ q =>
    intro a ha
    obtain ⟨b, hb, hd⟩ := ha
    have hmem : D.normalizedCocycleForms C χ U τ ξ e hξ hτ hD (q + 1) a ∈
        LinearMap.ker (D.normalizedInvariantFormsToCohomology C hD U τn (q + 1)).hom := by
      rw [D.ker_normalizedInvariantFormsToCohomology]
      exact ⟨D.normalizedInvariantCochainForms C χ U τ ξ e hξ hτ q ⟨b, hb⟩,
        D.normalizedCocycleForms_eq_derivative C χ U τ ξ e hξ hτ hD a ⟨b, hb⟩ hd⟩
    exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hmem)

set_option backward.isDefEq.respectTransparency true in
include hξ hτ hD in
/-- The map from unitary relative cohomology to group cohomology with normalized
section coefficients. -/
def normalizedRelativeToSectionCohomology (q : ℕ) :
    (Q).cohomology ρT πT q →ₗ[ℂ] groupCohomology (D.normalizedLevelSections U (Rep.of τn)) q := by
  let p := (Q).coboundaries ρT πT q
  let f := D.normalizedCocycleToSectionCohomology C χ U τ ξ e hξ hτ hD q
  have hp : p ≤ LinearMap.ker f :=
    D.coboundaries_le_ker_normalizedCocycleToSectionCohomology C χ U τ ξ e hξ hτ hD q
  let l := Submodule.liftQ (M := (Q).cocycles ρT πT q) (τ₁₂ := RingHom.id ℂ)
    (M₂ := groupCohomology (D.normalizedLevelSections U (Rep.of τn)) q) p f hp
  exact l

include hτ in
/-- On a cocycle representative, the relative cohomology comparison applies the
invariant smooth resolution map to the closed form. -/
theorem normalizedRelativeToSectionCohomology_mk (q : ℕ) (a : (Q).cocycles ρT πT q) :
    D.normalizedRelativeToSectionCohomology C χ U τ ξ e hξ hτ hD q (Submodule.Quotient.mk a) =
      D.normalizedInvariantFormsToCohomology C hD U τn q
        (D.normalizedCocycleForms C χ U τ ξ e hξ hτ hD q a) := rfl

omit [IsScalarTower ℚ F A] [Module.Finite ℂ W] in
private theorem normalizedInvariantSections_at (s : D.NormalizedRealSign) (g : Gf) (q : ℕ)
    (α : (D.normalizedFormTransport C U τn q).sections.ρ.invariants) :
    α.val (s, g) ∈ (formRep (harrisTransportedRep (Δ(s,g)) ρu (eFrame(s))) hB
      (contDiffOn_harrisBallMap_subgroup (Δ(s,g))) (harrisBallMap_subgroup_val (Δ(s,g))) q).invariants := by
  intro δ
  obtain ⟨γ, hγ⟩ := δ.property
  let t := D.normalizedFormTransport C U τn q
  let p : D.NormalizedLevelSet U := (s, g)
  have hp : D.normalizedLevelPoint U (s.out, g) = p :=
    Prod.ext (QuotientGroup.out_eq' s) rfl
  have hfix : γ.val • p = p := by
    apply MulAction.mem_stabilizer_iff.mp
    rw [← hp, D.stabilizer_normalizedLevelPoint C U]
    exact γ.property
  have hinv : γ.val⁻¹ • p = p := by
    calc
      γ.val⁻¹ • p = γ.val⁻¹ • (γ.val • p) := congrArg (γ.val⁻¹ • ·) hfix.symm
      _ = p := inv_smul_smul _ _
  have hj : D.normalizedRealTransition C (D.normalizedRationalDiagonal γ.val).1 s = (δ : Gᵘ) :=
    (D.normalizedRealTransition_chart C U s g γ).trans hγ
  have hτδ : harrisTransportedRep (Δ(s,g)) ρu (eFrame(s)) δ = (τn) γ.val := by
    have hconj : s.out.val * C.realSimilitudesHomeomorph.symm (j (δ : Gᵘ)) * s.out.val⁻¹ =
        (σ).diagonalPoints ℝ γ.val := by
      apply C.realSimilitudesHomeomorph.injective
      simp only [_root_.map_mul, _root_.map_inv, ContinuousMulEquiv.apply_symm_apply,
        C.realSimilitudesHomeomorph_diagonal]
      rw [← hγ, D.chartUnitaryMap_inclusion]
      let a := C.realSimilitudesHomeomorph s.out.val
      change a * (a⁻¹ * C.rationalMap γ.val * a) * a⁻¹ = C.rationalMap γ.val
      group
    apply LinearMap.ext
    intro w
    rw [harrisTransportedRep_apply, D.normalizedRationalCoefficientRep_apply]
    change e (τ s.out.val (τ (C.realSimilitudesHomeomorph.symm (j (δ : Gᵘ)))
        (τ s.out.val⁻¹ (e.symm w)))) = e (τ ((σ).diagonalPoints ℝ γ.val) (e.symm w))
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← _root_.map_mul τ,
      ← _root_.map_mul τ, hconj]
  have ha : (t.sections.ρ γ.val α.val : D.NormalizedLevelSet U → smoothSections B (Alt(q))) p =
      α.val p := congrFun (α.property γ.val) p
  rw [t.sections_apply, hinv] at ha
  have ha' := congrArg Subtype.val ha
  let τ₀ : Representation ℂ (Gᵘ × Gℚ) V := (τn).comp (MonoidHom.snd Gᵘ Gℚ)
  change formAction τ₀ B (fun b => harrisBallMap b.1)
      (D.normalizedRealTransition C (D.normalizedRationalDiagonal γ.val).1 s, γ.val)
      (α.val p).val = (α.val p).val at ha'
  rw [hj] at ha'
  apply Subtype.ext
  change formAction (harrisTransportedRep (Δ(s,g)) ρu (eFrame(s))) B
      (fun a => harrisBallMap (a : Gᵘ)) δ (α.val p).val = (α.val p).val
  have heq : τ₀ (δ.val, γ.val) = (τn) γ.val := rfl
  unfold formAction coefficientCLM at ha' ⊢
  simpa only [hτδ, heq, Prod.fst_inv, Subgroup.coe_inv] using ha'

include hτ in
private theorem sliceCohomologyMap_eq_zero (s : D.NormalizedRealSign) (g : Gf) {q : ℕ}
    (x : (Q).cohomology ρT πT q)
    (hx : D.normalizedRelativeToSectionCohomology C χ U τ ξ e hξ hτ hD q x = 0) :
    (Q).cohomologyMap (W := ↥(harrisUnitarySmoothQuotient (r + 1) I d (Δ(s,g))) ⊗[ℂ] W)
      (D.normalizedCochainSliceTensor C χ U τ ξ s g) q x = 0 := by
  revert hx
  refine relativeCohomology_induction (Q) (ρ := ρT) (π := πT) ?_ x
  intro a hx
  rw [D.normalizedRelativeToSectionCohomology_mk C χ U τ ξ e hξ hτ hD q a] at hx
  let t := D.normalizedCochainSliceTensor C χ U τ ξ s g
  let ρs : Representation ℂ Kc (↥(harrisUnitarySmoothQuotient (r + 1) I d (Δ(s,g))) ⊗[ℂ] W) :=
    (harrisUnitarySmoothCompactAction (r + 1) I d (Δ(s,g))).tprod ρw
  let πs : L →ₗ⁅ℂ⁆ Module.End ℂ (↥(harrisUnitarySmoothQuotient (r + 1) I d (Δ(s,g))) ⊗[ℂ] W) :=
    lieTensorRepresentation (harrisUnitarySmoothLieAction (Δ(s,g))) ξ
  have hs : t.1.compAlternatingMap a.val ∈ (Q).cochains ρs πs q :=
    (Q).compAlternatingMap_mem_cochains t q a.property.1
  let τs := harrisTransportedRep (Δ(s,g)) ρu (eFrame(s))
  cases q with
  | zero =>
    have hzero : D.normalizedCocycleForms C χ U τ ξ e hξ hτ hD 0 a = 0 :=
      D.normalizedInvariantFormsToCohomology_zero_injective C hD U τn
        (hx.trans (map_zero (D.normalizedInvariantFormsToCohomology C hD U τn 0).hom).symm)
    let b : (formRep τs hB (contDiffOn_harrisBallMap_subgroup (Δ(s,g)))
      (harrisBallMap_subgroup_val (Δ(s,g))) 0).invariants := 0
    have hb : b.val.val =
        harrisCochainForm (Δ := Δ(s,g)) (eFrame(s)) hξ (t.1.compAlternatingMap a.val) :=
      (congrArg (fun y : (Inv).obj ((R).cycles 0) =>
        ((y.val : D.NormalizedLevelSet U → closedForms V hB 0) (s, g)).val) hzero).symm
    have hz := harrisInvariantsCochain_eq_of_val_eq (Δ(s,g)) ρu (eFrame(s)) hξ hs b hb
    change (harrisInvariantsCochain (Δ(s,g)) ρu (eFrame(s)) hξ 0) 0 = _ at hz
    rw [map_zero] at hz
    exact relativeCohomologyMap_mk_eq_zero_of_eq_zero (Q) t a hz.symm
  | succ q =>
    have hmem : D.normalizedCocycleForms C χ U τ ξ e hξ hτ hD (q + 1) a ∈
        LinearMap.ker (D.normalizedInvariantFormsToCohomology C hD U τn (q + 1)).hom :=
      LinearMap.mem_ker.mpr hx
    rw [D.ker_normalizedInvariantFormsToCohomology] at hmem
    obtain ⟨b, hb⟩ := hmem
    let b' : (formRep τs hB (contDiffOn_harrisBallMap_subgroup (Δ(s,g)))
        (harrisBallMap_subgroup_val (Δ(s,g))) q).invariants :=
      ⟨b.val (s, g), D.normalizedInvariantSections_at C U τ e s g q b⟩
    let db' := harrisClosedToInvariants (Δ(s,g)) ρu (eFrame(s)) (q + 1)
      (harrisInvariantsDerivative (Δ(s,g)) ρu (eFrame(s)) q b')
    have hb' : db'.val.val =
        harrisCochainForm (Δ := Δ(s,g)) (eFrame(s)) hξ (t.1.compAlternatingMap a.val) :=
      congrArg (fun y : (Inv).obj ((R).cycles (q + 1)) =>
        ((y.val : D.NormalizedLevelSet U → closedForms V hB (q + 1)) (s, g)).val) hb
    have hCE := chevalleyEilenbergDifferential_harrisInvariantsCochain
      (Δ(s,g)) ρu (eFrame(s)) hξ b'
    have hz := harrisInvariantsCochain_eq_of_val_eq (Δ(s,g)) ρu (eFrame(s)) hξ hs db' hb'
    exact relativeCohomologyMap_mk_eq_zero_of_differential (Q) t q a
      (harrisInvariantsCochain_mem (Δ(s,g)) ρu (eFrame(s)) hξ b')
      (hCE.trans (congrArg DFunLike.coe hz))

local notation "reps" => D.normalizedSignChartRepresentative U
local notation "idW" => coefficientIntertwinersId ρw ξ

set_option maxHeartbeats 2500000 in
include hτ in
private theorem chartFamilyCohomologyMap_eq_zero {q : ℕ} (x : (Q).cohomology ρT πT q)
    (hx : D.normalizedRelativeToSectionCohomology C χ U τ ξ e hξ hτ hD q x = 0) :
    (Q).cohomologyMap
      (tensorMapCoefficientIntertwiners
        (D.harrisAutomorphicChartFamilyRestrictionIntertwiner C U χ reps) idW) q x = 0 := by
  let : Finite (D.NormalizedChartIndex U) := D.finite_normalizedChartIndex C hD U
  let : Fintype (D.NormalizedChartIndex U) := Fintype.ofFinite _
  let s (i : D.NormalizedChartIndex U) : D.NormalizedRealSign := (D.normalizedLevelPoint U i.out).1
  let Δs (i : D.NormalizedChartIndex U) := D.normalizedChartLatticeAt C U (reps i)
  let f (i : D.NormalizedChartIndex U) := D.normalizedCochainSliceTensor C χ U τ ξ (s i) i.out.2
  let g (i : D.NormalizedChartIndex U) :=
    tensorMapCoefficientIntertwiners (harrisUnitaryFamilySingle Δs i) idW
  have he : tensorMapCoefficientIntertwiners
      (D.harrisAutomorphicChartFamilyRestrictionIntertwiner C U χ reps) idW =
        ∑ i, coefficientIntertwinersComp (f i) (g i) := by
    apply Subtype.ext
    refine TensorProduct.ext' fun φ w => ?_
    let v := D.harrisAutomorphicChartFamilyRestriction C χ U reps φ
    rw [Submodule.coe_sum, LinearMap.sum_apply]
    simp only [tensorMapCoefficientIntertwiners_coe, TensorProduct.map_tmul,
      coefficientIntertwinersId, LinearMap.id_apply]
    change v ⊗ₜ[ℂ] w = ∑ i, Pi.single i (v i) ⊗ₜ[ℂ] w
    rw [← TensorProduct.sum_tmul, Finset.univ_sum_single]
  rw [he]
  let ρf := (harrisUnitaryFamilyCompactAction Δs).tprod ρw
  let πf := lieTensorRepresentation (harrisUnitaryFamilyDifferential Δs) ξ
  let H := (Q).cohomologyMapLinear (ρV := ρT) (πV := πT) (ρW := ρf) (πW := πf) q
  change H (∑ i, coefficientIntertwinersComp (f i) (g i)) x = 0
  have hvanish (i : D.NormalizedChartIndex U) : H (coefficientIntertwinersComp (f i) (g i)) x = 0 := by
    let ρs := (harrisUnitarySmoothCompactAction (r + 1) I d (Δs i)).tprod ρw
    let πs := lieTensorRepresentation (harrisUnitarySmoothLieAction (Δs i)) ξ
    let fH := (Q).cohomologyMap (ρV := ρT) (πV := πT) (ρW := ρs) (πW := πs) (f i) q
    let gH := (Q).cohomologyMap (ρV := ρs) (πV := πs) (ρW := ρf) (πW := πf) (g i) q
    have hi : fH x = 0 :=
      D.sliceCohomologyMap_eq_zero C χ U τ ξ e hξ hτ hD (s i) i.out.2 x hx
    have hc := (Q).cohomologyMap_comp (ρV := ρT) (πV := πT) (ρW := ρs) (πW := πs)
      (ρX := ρf) (πX := πf) (f i) (g i) q
    exact (LinearMap.congr_fun hc x).trans ((congrArg gH hi).trans (map_zero gH))
  let k (i : D.NormalizedChartIndex U) := coefficientIntertwinersComp (f i) (g i)
  have hsum : H (∑ i, k i) = ∑ i, H (k i) := map_sum H k Finset.univ
  have happly : (∑ i, H (k i)) x = ∑ i, (H (k i)) x :=
    LinearMap.sum_apply Finset.univ (fun i => H (k i)) x
  exact (LinearMap.congr_fun hsum x).trans
    (happly.trans (Finset.sum_eq_zero fun i _ => hvanish i))

include hτ in
/-- The normalized form comparison is injective on relative cohomology for division data. -/
theorem normalizedRelativeToSectionCohomology_injective (q : ℕ) :
    Function.Injective (D.normalizedRelativeToSectionCohomology C χ U τ ξ e hξ hτ hD q) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply D.harrisAutomorphicChartFamilyRestriction_cohomologyMap_injective C U χ reps
    (D.normalizedSignChartRepresentative_mk U) hD idW idW (fun _ => rfl) q
  rw [map_zero]
  exact D.chartFamilyCohomologyMap_eq_zero C χ U τ ξ e hξ hτ hD x hx

end Langlands.Shimura.CentralSimpleUnitaryData
