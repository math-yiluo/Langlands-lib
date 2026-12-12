import Langlands.Covering.CentralCoverEisensteinMeromorphicContinuation
import Langlands.Analysis.Meromorphic.CoordinateGluing
import Langlands.Analysis.Meromorphic.LocalScalarMeromorphy

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

universe u v w

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))} {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
  (jU : parabolicUnipotentImage F p iU →* E)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

/-- A finite family of covering Eisenstein series has pointwise meromorphic
continuations with a common holomorphy domain in all linear coordinates. -/
def CoverEisensteinPointwiseContinuationStatement : Prop :=
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := ‹IsAffine P.X.left›;
  have := ‹IsTopologicalGroup E›
  have := ‹IsAffineHom G.X.hom›
  have := hN
  have := hrho
  IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
  IsFiniteCentralCovering π → IsRationalLift π σ → IsUnipotentLift π σ _ jU → IsMaximalCompactSubgroup F G K →
  ∀ {Index : Type w} [Fintype Index] (φ : Index → E → ℂ),
    (∀ i, IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU)
      (K.comap (ofInfinite F G).toMonoidHom) rho (φ i)) →
    ∃ (EP : Index → ComplexCharacterParameter F P → E → ℂ) (D : Set (ComplexCharacterParameter F P)),
      IsOpenDenseInCoordinates D ∧ (∀ i g, IsMeromorphicInCoordinatesOn (fun lam => EP i lam g) D) ∧
      ∀ i, ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → EP i lam = eisensteinSeries hK π σ (φ i) lam

set_option maxHeartbeats 3200000 in
theorem coverEisensteinPointwiseContinuation : CoverEisensteinPointwiseContinuationStatement.{u, v, w}
    r hA hT hK π σ jU rho hN hrho hsmooth hcalc := by
  intro hG hU hπ hσ hjU hKmax Index _ φ hφ
  classical
  obtain ⟨n, ⟨e⟩⟩ := exists_complexParameterEquiv hG r.isCompatible.parabolic
  let : FiniteDimensional ℂ (ComplexCharacterParameter F P) :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  have hPoint (i : Index) : ∃ (EP : ComplexCharacterParameter F P → E → ℂ) (D : Set (ComplexCharacterParameter F P)),
      (∀ g, IsMeromorphicInCoordinatesOn (fun lam => EP lam g) D) ∧
      ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → EP lam = eisensteinSeries hK π σ (φ i) lam := by
    obtain ⟨EP, hAgree, hloc⟩ := coverEisensteinMeromorphicContinuation F G P M U A p iU l a r hA hT hG hU
      E π σ jU hπ hσ hjU K hK rho hN hrho hsmooth hcalc (φ i) hKmax (hφ i)
    choose W hW R L _ f D hf hEP using hloc n e
    let S : Set (Fin n → ℂ) := ⋃ s₀, Subtype.val '' D s₀
    let U : Set (ComplexCharacterParameter F P) := e.symm ⁻¹' S
    refine ⟨EP, U, fun g => isMeromorphicInCoordinatesOn_of_coordinates e ?_, hAgree⟩
    have he : e ⁻¹' U = S := by
      ext x
      change e.symm (e x) ∈ S ↔ x ∈ S
      rw [LinearEquiv.symm_apply_apply]
    rw [he]
    apply isMeromorphicOn_of_openCover W D (fun s => ⟨s, hW s⟩)
    intro s₀
    let ev := UniformGrowthFrechetSpace.evalCLM hsmooth hcalc rho π σ hN hrho (R s₀) (L s₀) g
    exact ((hf s₀).comp_continuousLinearMap ev).congr_domain fun s hs =>
      (congrFun (hEP s₀ s hs).1 g).symm
  choose EP D hmer hAgree using hPoint
  let U := ⋂ i, D i
  have hOD : IsOpenDenseInCoordinates U := isOpenDenseInCoordinates_iInter_of_finite
    fun i => (hmer i 1).isOpenDenseInCoordinates
  exact ⟨EP, U, hOD, fun i g => (hmer i g).congr_mono hOD (iInter_subset D i) (fun _ _ => rfl), hAgree⟩

end Langlands.Covering.CentralCover
