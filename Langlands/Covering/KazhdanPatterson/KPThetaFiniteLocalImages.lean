import Langlands.Covering.KazhdanPatterson.KPThetaFiniteFactorizationStatement
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceCenterRoots
import Langlands.Covering.KazhdanPatterson.KPExceptionalLocalComponentProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalImageProof
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesInterpolation
import Langlands.Representation.Clifford.CoinductionDescent
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.Representation.Smooth.Admissibility.EmbeddingProof
import Langlands.Representation.Smooth.Schur.Proof

/-! # Admissibility and irreducibility of finite-place exceptional images -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global Langlands.GeneralLinear GeneralLinear.Iwasawa
open NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
  {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} {v : HeightOneSpectrum (𝓞 K)}

set_option hygiene false in
local notation "Fᵥ" => (HeightOneSpectrum.adicAbv K v).Completion
set_option hygiene false in
local notation "σᵥ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ
set_option hygiene false in
local notation "Hᵥ" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
set_option hygiene false in
local notation "εᵥ" => kpFinitePlaceCoefficientCharacter hζ v ε hε
set_option hygiene false in
local notation "hₙ" => kpFinitePlace_natCast_ne_zero v

variable {Dv : LocalSplitData (projection σᵥ)} {P : KPPrincipalSeriesCharacter σᵥ Dv εᵥ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- The finite-place image is admissible by its embedding into the target principal series. -/
theorem isAdmissible_kpFinitePlaceImageRepresentation
    {Q : KPPrincipalSeriesCharacter σᵥ Dv εᵥ}
    (I : KPPrincipalSeriesIntertwiner (F := Fᵥ) (r := r) (n := n) (σ := σᵥ)
      (D := Dv) (ε := εᵥ) hₙ P Q)
    (he : @IsHomeomorph _ _ _ Dv.topology
      (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs)) :
    IsAdmissible (kpFinitePlaceImageRepresentation hζ c hc ρ hJ s hs v
      (Dv := Dv) (P := P) (Q := Q) I) := by
  let := Dv.topology
  let ev := WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
  have hs' : Continuous ev.symm := by
    have heq : (ev.symm : _ → _) = (he.homeomorph ev).symm := by
      funext y
      apply ev.injective
      rw [MulEquiv.apply_symm_apply]
      exact ((he.homeomorph ev).apply_symm_apply y).symm
    rw [heq]
    exact (he.homeomorph ev).continuous_symm
  let e : ((D₀).localCocycle (.inl v)).Extension ≃ₜ* (σᵥ).Extension :=
    { ev with continuous_toFun := he.continuous, continuous_invFun := hs' }
  let V := (Q.principalSeries hₙ).obj
  have hV : V.IsAdmissible := Q.isAdmissible_principalSeries hₙ
  unfold SmoothRep.IsAdmissible at hV
  have ha : IsAdmissible (V.subrepresentation I.range).representation := by
    with_reducible_and_instances
      exact isAdmissible_of_injective (SmoothRep.hom (V.subtype I.range))
        (V.subtype_injective I.range) hV
  let E := kpPrincipalSeriesIntertwinerImage (F := Fᵥ) (r := r) (n := n) (σ := σᵥ)
    (D := Dv) (ε := εᵥ) hₙ (P := P) (Q := Q) I
  have hE : IsAdmissible E.obj.representation := by
    change IsAdmissible (V.subrepresentation I.range).representation
    exact ha
  change IsAdmissible (E.obj.representation.comp e.toMonoidHom)
  with_reducible_and_instances
    exact isAdmissible_comp_continuousMulEquiv E.obj.representation e hE

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- In positive matrix size, the actual standard integral has irreducible image by the
local exceptional image theorem. -/
theorem isIrreducible_kpFinitePlaceLocalImage_of_pos
    (hcoeff : ∀ (w : NumberFieldPlace K) (α : TypeARoot (r + 1))
      (a b : (placeCompletion K w)ˣ),
      ρ w (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)
    (hr : 0 < r) (hω : IsKPAdelicExceptionalCharacter D₀ c ω)
    {g : (σᵥ).Extension} {hg : projection σᵥ g = GeneralLinear.permutation r Fᵥ Fin.revPerm}
    {I : KPPrincipalSeriesIntertwiner (F := Fᵥ) (r := r) (n := n) (σ := σᵥ)
      (D := Dv) (ε := εᵥ) hₙ P (P.weylTwist hg)}
    (hreal : IsKPFinitePlaceExceptionalRealization hζ c hc ρ hJ s hs ε hε ω v Dv P g hg I) :
    letI := Dv.topology
    (kpPrincipalSeriesIntertwinerImage (F := Fᵥ) (r := r) (n := n) (σ := σᵥ)
      (D := Dv) (ε := εᵥ) hₙ (P := P) (Q := P.weylTwist hg) I).obj.representation.IsIrreducible := by
  let := Dv.topology
  have hζv := primitiveRoots_finitePlaceCompletion_nonempty hζ v
  have hA : ∀ a : rootsOfUnity n Fᵥ, a ^ n = 1 := kpFinitePlace_rootsOfUnity_pow v
  have hσ : ∀ t u : Fin r → Fᵥˣ,
      σᵥ (diagonalUnits t, diagonalUnits u) = torusPairing Hᵥ c t u :=
    WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v
  unfold IsKPFinitePlaceExceptionalRealization at hreal
  have hexc := kpExceptionalLocalComponent K n hζ r c hc ρ J hJ s hs hcoeff ω hω v
    P.centralCharacter hreal.2.1 hσ
  have himg : KPExceptionalImageAtCover σᵥ Hᵥ c hₙ hA hσ :=
    kpExceptionalImage Fᵥ r n hζv hₙ Hᵥ (Or.inr (by
      unfold WeilHilbertSymbol.kpFinitePlaceHilbertPairing kpFinitePlaceArithmeticPairing
      with_reducible_and_instances rfl)) c (hc (.inl v))
      (kpFinitePlaceKernelCharacter hζ v ρ)
      (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff) hr hσ
  have hex := hreal.2.2
  unfold KPExceptionalImageAtCover at himg
  unfold Langlands.Classification.IsIrreducibleSocle at himg
  with_reducible_and_instances
    exact ((himg Dv εᵥ P hexc g hg hex.choose hex.choose_spec.1).2 I hex.choose_spec.2).1.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
omit [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension] in
/-- Transport of irreducibility to the corresponding factor of the adelic cover. -/
theorem isIrreducible_kpFinitePlaceImageRepresentation
    {Q : KPPrincipalSeriesCharacter σᵥ Dv εᵥ}
    (I : KPPrincipalSeriesIntertwiner (F := Fᵥ) (r := r) (n := n) (σ := σᵥ)
      (D := Dv) (ε := εᵥ) hₙ P Q)
    (hirr : letI := Dv.topology
      (kpPrincipalSeriesIntertwinerImage (F := Fᵥ) (r := r) (n := n) (σ := σᵥ)
        (D := Dv) (ε := εᵥ) hₙ (P := P) (Q := Q) I).obj.representation.IsIrreducible) :
    (kpFinitePlaceImageRepresentation hζ c hc ρ hJ s hs v
      (Dv := Dv) (P := P) (Q := Q) I).IsIrreducible := by
  let := Dv.topology
  let ev := WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
  let E := kpPrincipalSeriesIntertwinerImage (F := Fᵥ) (r := r) (n := n) (σ := σᵥ)
    (D := Dv) (ε := εᵥ) hₙ (P := P) (Q := Q) I
  have hsurj : Function.Surjective ev.toMonoidHom := ev.surjective
  change Representation.IsIrreducible (E.obj.representation.comp ev.toMonoidHom)
  with_reducible_and_instances
    exact (Clifford.isIrreducible_comp_iff_of_surjective ev.toMonoidHom hsurj
      E.obj.representation).mpr hirr

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- The pointwise admissibility, irreducibility and endomorphism properties of a finite-place
image. -/
def KPFinitePlaceImageType
    {Q : KPPrincipalSeriesCharacter σᵥ Dv εᵥ}
    (I : KPPrincipalSeriesIntertwiner (F := Fᵥ) (r := r) (n := n) (σ := σᵥ)
      (D := Dv) (ε := εᵥ) hₙ P Q) : Prop :=
  let R := kpFinitePlaceImageRepresentation hζ c hc ρ hJ s hs v
    (Dv := Dv) (P := P) (Q := Q) I
  IsAdmissible R ∧ R.IsIrreducible ∧
    ∀ f : R.IntertwiningMap R, ∃! a : ℂ, f = a • Representation.IntertwiningMap.id R

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- Schur's lemma supplies the scalar-endomorphism property of an irreducible finite-place
image. -/
theorem kpFinitePlaceImageType_of_isIrreducible
    {Q : KPPrincipalSeriesCharacter σᵥ Dv εᵥ}
    (I : KPPrincipalSeriesIntertwiner (F := Fᵥ) (r := r) (n := n) (σ := σᵥ)
      (D := Dv) (ε := εᵥ) hₙ P Q)
    (he : @IsHomeomorph _ _ _ Dv.topology
      (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs))
    (hirr : letI := Dv.topology
      (kpPrincipalSeriesIntertwinerImage (F := Fᵥ) (r := r) (n := n) (σ := σᵥ)
        (D := Dv) (ε := εᵥ) hₙ (P := P) (Q := Q) I).obj.representation.IsIrreducible) :
    KPFinitePlaceImageType hζ c hc ρ hJ s hs ε hε (v := v) (Dv := Dv) (P := P) (Q := Q) I := by
  unfold KPFinitePlaceImageType
  let R := kpFinitePlaceImageRepresentation hζ c hc ρ hJ s hs v
    (Dv := Dv) (P := P) (Q := Q) I
  have ha : IsAdmissible R :=
    isAdmissible_kpFinitePlaceImageRepresentation hζ c hc ρ hJ s hs ε hε
      (v := v) (Dv := Dv) (P := P) (Q := Q) I he
  have hi : R.IsIrreducible :=
    isIrreducible_kpFinitePlaceImageRepresentation hζ c hc ρ hJ s hs ε hε
      (v := v) (Dv := Dv) (P := P) (Q := Q) I hirr
  exact ⟨ha, hi, admissibleSchur_scalarEndomorphism R ha hi⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- The pointwise local type of a realized exceptional image in positive matrix size. -/
theorem kpFinitePlaceImageType_of_pos
    (hcoeff : ∀ (w : NumberFieldPlace K) (α : TypeARoot (r + 1))
      (a b : (placeCompletion K w)ˣ),
      ρ w (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)
    (hr : 0 < r) (hω : IsKPAdelicExceptionalCharacter D₀ c ω)
    {g : (σᵥ).Extension} {hg : projection σᵥ g = GeneralLinear.permutation r Fᵥ Fin.revPerm}
    {I : KPPrincipalSeriesIntertwiner (F := Fᵥ) (r := r) (n := n) (σ := σᵥ)
      (D := Dv) (ε := εᵥ) hₙ P (P.weylTwist hg)}
    (hreal : IsKPFinitePlaceExceptionalRealization hζ c hc ρ hJ s hs ε hε ω v Dv P g hg I) :
    KPFinitePlaceImageType hζ c hc ρ hJ s hs ε hε (v := v) (Dv := Dv)
      (P := P) (Q := P.weylTwist hg) I := by
  have hirr := isIrreducible_kpFinitePlaceLocalImage_of_pos hζ c hc ρ hJ s hs ε hε
    hcoeff hr hω (v := v) (Dv := Dv) (P := P) (g := g) (hg := hg) (I := I) hreal
  unfold IsKPFinitePlaceExceptionalRealization at hreal
  with_reducible_and_instances
    exact kpFinitePlaceImageType_of_isIrreducible hζ c hc ρ hJ s hs ε hε
      (v := v) (Dv := Dv) (P := P) (Q := P.weylTwist hg) I hreal.1 hirr

end Langlands.KazhdanPatterson
