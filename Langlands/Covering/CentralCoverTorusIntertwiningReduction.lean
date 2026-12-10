import Langlands.Covering.CentralCoverTorusIntertwiningAssembly

/-! # The split torus part of the smooth intertwining statement for one covering

Local Fréchet meromorphy of the fixed-level intertwining continuation and one domain of
holomorphy for the compact-finite torus sections give the intertwining continuation of all
smooth torus sections with one domain (`coverSmoothIntertwiningTorus_continuation`), by
`exists_coverTorusIntertwiningContinuation`.
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter Set Topology
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions

section Torus

variable (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffineHom G.X.hom] [IsAffine G.X.left]
  (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)

/-- The intertwining continuation of the smooth torus sections, for a positive matrix size. -/
theorem coverSmoothIntertwiningTorus_continuation (hπ : IsFiniteCentralCovering π)
    (hσ : IsRationalLift π σ) (hfrechet : CoverSmoothIntertwiningFrechetFixedLevelFor F G E π σ)
    (hcd : CoverTorusIntertwiningCommonDomainStatementFor F G E π σ)
    [LocallyOfFiniteType G.X.hom]
    (P M U Q M' V : GroupScheme (Spec (CommRingCat.of F)))
    (A A' : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
    [IsAffine Q.X.left] [LocallyOfFiniteType Q.X.hom] [IsAffine V.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (q : Q ⟶ G) [IsClosedImmersion q.hom.hom.left] (iV : V ⟶ Q) (l' : M' ⟶ Q)
    [IsClosedImmersion (iV ≫ q).hom.hom.left]
    (a' : A'.toGrp ⟶ M') (r' : ParabolicRootPresentation q l' a')
    [Mono r'.data.i.hom.hom.left] [Fintype (relativeWeylGroup r'.data.i)]
    [Mono (CommGroupScheme.groupHom r'.data.f).hom.hom.left]
    (hA' : IsSplitTorus A'.toGrp) (hT' : IsSplitTorus r'.data.T.toGrp) (π' : Q ⟶ M')
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M)
    (hG : IsConnectedReductive G) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hV : LeviSubgroup.IsGeometricUnipotentRadical iV) (hmul : IsIso (subgroupMultiplication l' iV))
    (hl' : l' ≫ π' = 𝟙 M') (hw : IsWeylConjugation p l q l' w c)
    (jU : parabolicUnipotentImage F p iU →* E) (jV : parabolicUnipotentImage F q iV →* E)
    (hjU : IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU)
    (hjV : IsUnipotentLift π σ (parabolicUnipotentImage F q iV) jV)
    (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K)
    (hK' : IsIwasawaCompact q K) {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth)
    (hmax : IsMaximalCompactSubgroup F G K) (hrho : IsClosedSubgroup rho) (hN : 0 < N)
    (H H' : Subgroup E) (χ : H →* ℂˣ) (χ' : H' →* ℂˣ)
    (hχ : IsCoverTorusInducingCharacter π p l σ H χ)
    (hχ' : IsCoverTorusInducingCharacter π q l' σ H' χ')
    (hH' : H' = H.map (MulAut.conj (σ (rationalInnerPoint F G w))).toMonoidHom)
    (hχχ' : ∀ (h : H) (h' : H'), (h' : E) = σ (rationalInnerPoint F G w) * h *
      (σ (rationalInnerPoint F G w))⁻¹ → χ' h' = χ h) :
    CoverSmoothIntertwiningMeromorphicContinuationFor
      (coverSmoothTorusSections hsmooth hcalc rho π (parabolicCoverSubgroup σ iU l jU) hK H χ)
      (coverSmoothTorusSections hsmooth hcalc rho π (parabolicCoverSubgroup σ iV l' jV) hK' H' χ')
      (r.IsRegularParameter hA hT) (intertwiningOperator hK hK' π σ iU l iV jV c π' w) := by
  have hq : IsParabolicSubgroup q := r'.isCompatible.parabolic
  refine exists_coverTorusIntertwiningContinuation r hA hT π' hG hU hq hV hmul hw hπ hσ hjU hjV
    hK hK' hmax hsmooth hcalc rho hN hrho H χ _ H' χ' (fun φ hφ => ?_)
    (hcd P M U Q M' V A A' p iU l a r hA hT q iV l' a' r' hA' hT' π' w c hG hU hV hmul hl' hw jU
      jV hjU hjV K hK hK' rho hsmooth hcalc hmax hrho H H' χ χ' hχ hχ' hH' hχχ')
  obtain ⟨L, J, hL, hLK, hJ, hφLJ⟩ := exists_level_of_mem_coverSmoothTorusSections hsmooth hcalc
    rho hπ hG hK hmax _ H χ hφ
  obtain ⟨M₁, D₁, h⟩ := hfrechet P M U Q M' V A A' p iU l a r hA hT q iV l' a' r' hA' hT' π' w c
    hG hU hV hmul hl' hw jU jV hjU hjV K hK hK' rho hN hrho hsmooth hcalc hmax L J hL hLK hJ
  obtain ⟨hcont, hval, hgerm⟩ := h φ hφLJ
  exact ⟨M₁ φ, D₁, hcont, fun lam hlam => (hval lam hlam).1.2.2.1, hgerm⟩

end Torus

end Langlands.Covering.CentralCover
