import Langlands.Global.AdelicWavePacketConvolutionReduction
import Langlands.Global.AdelicEisensteinContinuationProof
import Langlands.Global.AdelicInducedConvolutionFiniteSpanProof
import Langlands.Global.AdelicEisensteinImaginaryHolomorphyProof

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported ENNReal NNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P} {a : A.toGrp ⟶ M}
  (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  (hG : IsConnectedReductive G) {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)

local notation "H" => AdelicGroupPoints F G
local notation "Λ" => ComplexCharacterParameter F P

/-- A meromorphic family for a convolved section, with the same finite coefficients in
induction and in the regular-region Eisenstein series. -/
def IsConvolvedFamily (v : H → ℂ) (f : C_c(H, ℂ)) (B : Λ → H → ℂ) : Prop :=
  ∃ (m : ℕ) (w : Fin m → H → ℂ) (b : Fin m → Λ → ℂ) (D : Set Λ),
    (∀ i, IsSquareIntegrableInducedForm K hK.isCompact rho hs hc p iU l (w i)) ∧
    (∀ i, IsMeromorphicInCoordinatesOn (b i) univ) ∧
    (∀ lam, hK.inducedConvolution lam f v = fun g => ∑ i, b i lam * w i g) ∧
    range (imaginaryParameter F P) ⊆ D ∧
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => B lam g) D) ∧
    ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → ∀ g,
      B lam g = ∑ i, b i lam * hK.eisensteinSeries (w i) lam g

include hG in
/-- Right convolution by a left-finite test admits a single finite family on the entire
imaginary axis. The coefficient functions come from the induced convolution. -/
theorem exists_convolvedFamily (hu : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hN : 0 < N) (hr : IsClosedSubgroup rho) (hk : IsMaximalCompactSubgroup F G K)
    (hp : IsMinimalParabolicSubgroup p)
    {v : H → ℂ} (hv : IsSquareIntegrableInducedForm K hK.isCompact rho hs hc p iU l v)
    {E : Λ → H → ℂ} {D : Set Λ} (hD : range (imaginaryParameter F P) ⊆ D)
    (hE : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D)
    (hre : ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hK.eisensteinSeries v lam)
    {f : C_c(H, ℂ)} (hf : IsLeftFiniteTestFunction F G (K.comap (ofInfinite F G).toMonoidHom) f) :
    ∃ B : Λ → H → ℂ, IsConvolvedFamily (iU := iU) r hA hT hK rho hs hc v f B ∧
      ∀ t : RealCharacterParameter F P, ∀ g,
        rightConvolution F G f (E (imaginaryParameter F P t)) g = B (imaginaryParameter F P t) g := by
  classical
  have := finiteDimensional_complexCharacterParameter r hG
  obtain ⟨m, w, b, hw, hb, he⟩ := inducedConvolutionFiniteSpan F G P M U A p iU l a r hA hT hG hu K hK
    rho hs hc hk hr ⟨P, inferInstance, p, inferInstance, hp, hK⟩ v hv f hf
  obtain ⟨E', D', hi, hm, hreg⟩ := eisensteinImaginaryContinuationBridge eisensteinMeromorphicContinuation
    eisensteinImaginaryAxisHolomorphy eisensteinAbsoluteConvergence F G P M U A p iU l a r hA hT
    hG hu K hK rho hs hc hk hr m w hw
  let B := fun (lam : Λ) (g : H) => ∑ i, b i lam * E' i lam g
  refine ⟨B, ?_, fun t g => ?_⟩
  · have hbm : ∀ i, IsMeromorphicInCoordinatesOn (b i) univ := fun i =>
      isMeromorphicInCoordinatesOn_univ_of_isHolomorphicInCoordinatesOn (hb i)
    let S := ⋂ _i : Fin m, univ ∩ D'
    have hS : IsOpenDenseInCoordinates S := isOpenDenseInCoordinates_iInter fun i => by
      rw [univ_inter]
      exact (hm i 1).isOpenDenseInCoordinates
    refine ⟨m, w, b, S, hw, hbm, he, subset_iInter (fun _ => subset_inter (subset_univ _) hi), ?_, ?_⟩
    · intro g
      have hprod : ∀ i, IsMeromorphicInCoordinatesOn (fun lam => b i lam * E' i lam g) (univ ∩ D') :=
        fun i => (hbm i).mul (hm i g)
      have h := IsMeromorphicInCoordinatesOn.sum Finset.univ hS
        (fun i _ => (hprod i).congr_mono hS (iInter_subset _ i) fun _ _ => rfl)
      convert h using 1
      funext lam
      simp only [B, Finset.sum_apply]
    · choose R hR using hreg
      refine ⟨∑ i, |R i|, fun lam hlam g => Finset.sum_congr rfl fun i _ => ?_⟩
      have hle : R i ≤ ∑ j, |R j| := (le_abs_self _).trans (Finset.single_le_sum
        (f := fun j => |R j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
      rw [hR i lam (ParabolicRootPresentation.IsRegularParameter.mono r hA hT hle hlam)]
  · exact rightConvolution_eisensteinContinuation_eq r hA hT hK eisensteinMeromorphicContinuation
      hG hu rho hN hr hs hc hk hv.1 hE hre f.continuous f.hasCompactSupport (w := w)
      (fun i => (hw i).1) (E' := E') hm hreg hb he ⟨hD ⟨_, rfl⟩, hi ⟨_, rfl⟩⟩ g

end Langlands.KazhdanPatterson.RankTwoMoments
