import Langlands.Covering.CentralCoverTorusFunctionalEquation
import Langlands.Covering.CentralCoverTorusEisensteinReduction
import Langlands.Automorphic.GroupSchemePositiveMatrixEmbedding

/-! # Reduction of the split torus parts for one covering

`coverSmoothTorusReduction` proves `CoverSmoothTorusReductionStatement`: the Eisenstein part
is `coverSmoothEisensteinSeriesTorusFor`; the intertwining part combines
`coverSmoothIntertwiningTorus_continuation`, `coverSmoothTorus_functionalEquation` and the
root-hyperplane singularities of the fixed-level part. Matrix embeddings of size zero, which
occur only for trivial adelic groups, are replaced by embeddings of positive size.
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

section TrivialGroup

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {E : Type v} [Group E]

/-- A closed matrix embedding of size zero forces the adelic points to be trivial. -/
theorem subsingleton_adelicGroupPoints_of_isClosedSubgroup
    (rho : MatrixRepresentation G (Fin 0)) (hrho : IsClosedSubgroup rho) :
    Subsingleton (AdelicGroupPoints F G) := by
  let : IsClosedImmersion rho.hom.hom.left := hrho
  let : Mono rho.hom.hom := Over.mono_of_mono_left _
  exact ⟨fun x y => rho.pointMatrix_injective _ (Subsingleton.elim _ _)⟩

/-- On trivial adelic points, moderate growth does not depend on the matrix representation. -/
theorem hasModerateGrowth_iff_of_subsingleton [Subsingleton (AdelicGroupPoints F G)] {N N' : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (rho' : MatrixRepresentation G (Fin N'))
    (π : E →* AdelicGroupPoints F G) (φ : E → ℂ) :
    HasModerateGrowth rho π φ ↔ HasModerateGrowth rho' π φ := by
  have key : ∀ {m m' : ℕ} (r₁ : MatrixRepresentation G (Fin m))
      (r₂ : MatrixRepresentation G (Fin m')),
      HasModerateGrowth r₁ π φ → HasModerateGrowth r₂ π φ := by
    rintro m m' r₁ r₂ ⟨C, -, s, h⟩
    let B := C * RepresentationGrowth.adelicSourceNorm F G r₁ 1 ^ s
    refine ⟨|B| + 1, by positivity, 0, fun e => ?_⟩
    rw [Real.rpow_zero, mul_one]
    have he := h e
    rw [Subsingleton.elim (π e) 1] at he
    linarith [le_abs_self B]
  exact ⟨key rho rho', key rho' rho⟩

variable [IsAffine G.X.left] [TopologicalSpace E] {N d : ℕ}
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

/-- On trivial adelic points, the smooth torus sections do not depend on the matrix
representation. -/
theorem coverSmoothTorusSections_eq_of_subsingleton [Subsingleton (AdelicGroupPoints F G)]
    {N' : ℕ} (rho : MatrixRepresentation G (Fin N)) (rho' : MatrixRepresentation G (Fin N'))
    (π : E →* AdelicGroupPoints F G) (Γ : Subgroup E) {P : GroupScheme (Spec (CommRingCat.of F))}
    {p : P ⟶ G} [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
    [IsClosedImmersion p.hom.hom.left] {K : Subgroup (AdelicGroupPoints F G)}
    (hK : IsIwasawaCompact p K) (H : Subgroup E) (χ : H →* ℂˣ) :
    coverSmoothTorusSections hsmooth hcalc rho π Γ hK H χ =
      coverSmoothTorusSections hsmooth hcalc rho' π Γ hK H χ := by
  ext φ
  simp only [coverSmoothTorusSections, IsCoverSmoothAutomorphicFunctionOn, Set.mem_ofPred_eq,
    hasModerateGrowth_iff_of_subsingleton rho rho' π φ]

end TrivialGroup

section Torus

variable (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffineHom G.X.hom] [IsAffine G.X.left]
  (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)

/-- Germs of fixed-level Eisenstein continuations of smooth torus sections. -/
theorem exists_eisensteinGerms_of_mem_coverSmoothTorusSections (hπ : IsFiniteCentralCovering π)
    (hfixed : CoverSmoothEisensteinSeriesFixedLevelFor F G E π σ)
    {P M U : GroupScheme (Spec (CommRingCat.of F))}
    {A : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
    {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
    {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (hG : IsConnectedReductive G) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    {jU : parabolicUnipotentImage F p iU →* E}
    (hjU : IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU)
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K) {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (hmax : IsMaximalCompactSubgroup F G K)
    (H : Subgroup E) (χ : H →* ℂˣ) :
    ∀ φ ∈ coverSmoothTorusSections hsmooth hcalc rho π
        (parabolicCoverSubgroup σ iU l jU) hK H χ,
      ∃ (c₁ : ComplexCharacterParameter F P → E → ℂ) (D₁ : Set (ComplexCharacterParameter F P)),
        IsCoverMeromorphicContinuationOn (r.IsRegularParameter hA hT)
          (eisensteinSeries hK π σ φ) c₁ D₁ ∧
        ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) (s₀ : Fin n → ℂ),
          ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
            ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
              ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
                let D' : Set W := {s | e s.val ∈ D₁}
                IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D' ∧
                  ∀ s ∈ D', UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L
                    (f s) = c₁ (e s.val) := by
  intro φ hφ
  obtain ⟨L, J, hL, hLK, hJ, hφLJ⟩ := exists_level_of_mem_coverSmoothTorusSections hsmooth hcalc
    rho hπ hG hK hmax _ H χ hφ
  obtain ⟨⟨c, D₁, hc⟩, -⟩ := hfixed P M U A p iU l a r hA hT hG hU jU hjU K hK rho hN hrho hsmooth
    hcalc hmax L J hL hLK hJ
  obtain ⟨hcont, -, hgerm⟩ := hc φ hφLJ
  exact ⟨c φ, D₁, hcont, hgerm⟩

/-- The split torus part of the smooth intertwining statement for one covering, for a positive
matrix size. -/
theorem coverSmoothIntertwiningTorus_of_pos (hπ : IsFiniteCentralCovering π)
    (hσ : IsRationalLift π σ) (hKf : CoverEisensteinTheoremStatement.{u, v})
    (hfixed : CoverSmoothFixedLevelFor F G E π σ)
    (hfrechet : CoverSmoothIntertwiningFrechetFixedLevelFor F G E π σ)
    (hcd : CoverTorusCommonDomainStatementFor F G E π σ)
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
        (coverSmoothTorusSections hsmooth hcalc rho π (parabolicCoverSubgroup σ iV l' jV) hK'
          H' χ')
        (r.IsRegularParameter hA hT) (intertwiningOperator hK hK' π σ iU l iV jV c π' w) ∧
      CoverSmoothEisensteinFunctionalEquationFor
        (coverSmoothTorusSections hsmooth hcalc rho π (parabolicCoverSubgroup σ iU l jU) hK H χ)
        (coverSmoothTorusSections hsmooth hcalc rho π (parabolicCoverSubgroup σ iV l' jV) hK'
          H' χ')
        (r.IsRegularParameter hA hT) (r'.IsRegularParameter hA' hT') (eisensteinSeries hK π σ)
        (intertwiningOperator hK hK' π σ iU l iV jV c π' w) (eisensteinSeries hK' π σ)
        (weylParameter l c π') ∧
      CoverSmoothRootHyperplaneSingularitiesFor r hA hT
        (coverSmoothTorusSections hsmooth hcalc rho π (parabolicCoverSubgroup σ iU l jU) hK H χ)
        (intertwiningOperator hK hK' π σ iU l iV jV c π' w) := by
  have hcdM := hcd.2 P M U Q M' V A A' p iU l a r hA hT q iV l' a' r' hA' hT' π' w c hG hU hV
    hmul hl' hw jU jV hjU hjV K hK hK' rho hsmooth hcalc hmax hrho H H' χ χ' hχ hχ' hH' hχχ'
  refine ⟨coverSmoothIntertwiningTorus_continuation F G E π σ hπ hσ hfrechet hcd.2 P M U Q M' V
    A A' p iU l a r hA hT q iV l' a' r' hA' hT' π' w c hG hU hV hmul hl' hw jU jV hjU hjV K hK
    hK' rho hsmooth hcalc hmax hrho hN H H' χ χ' hχ hχ' hH' hχχ', ?_, ?_⟩
  · refine coverSmoothTorus_functionalEquation (r := r) (hA := hA) (hT := hT) (r' := r')
      (hA' := hA') (hT' := hT') (π' := π') (hG := hG) (hU := hU) (hV := hV) (hmul := hmul)
      (hl' := hl') (hw := hw) (hπ := hπ) (hσ := hσ) (hjU := hjU) (hjV := hjV) (hK := hK)
      (hK' := hK') (hmax := hmax) (hsmooth := hsmooth) (hcalc := hcalc) (rho := rho) (hN := hN)
      (hrho := hrho) (hKfFE := hKf.2.2.1) (hKfM := hKf.2.1) (H := H) (χ := χ) (H' := H')
      (χ' := χ') ?_ ?_ ?_ hcdM
    · exact exists_eisensteinGerms_of_mem_coverSmoothTorusSections F G E π σ hπ hfixed.1 r hA hT
        hG hU hjU hK rho hN hrho hsmooth hcalc hmax H χ
    · intro φ hφ
      obtain ⟨L, J, hL, hLK, hJ, hφLJ⟩ := exists_level_of_mem_coverSmoothTorusSections hsmooth
        hcalc rho hπ hG hK hmax _ H χ hφ
      obtain ⟨M₁, D₁, h⟩ := hfrechet P M U Q M' V A A' p iU l a r hA hT q iV l' a' r' hA' hT' π' w
        c hG hU hV hmul hl' hw jU jV hjU hjV K hK hK' rho hN hrho hsmooth hcalc hmax L J hL hLK hJ
      obtain ⟨hcont, -, hgerm⟩ := h φ hφLJ
      exact ⟨M₁ φ, D₁, hcont, hgerm⟩
    · exact exists_eisensteinGerms_of_mem_coverSmoothTorusSections F G E π σ hπ hfixed.1 r' hA'
        hT' hG hV hjV hK' rho hN hrho hsmooth hcalc hmax H' χ'
  · refine CoverSmoothRootHyperplaneSingularitiesFor.of_forall_mem r hA hT fun φ hφ => ?_
    obtain ⟨L, J, hL, hLK, hJ, hφLJ⟩ := exists_level_of_mem_coverSmoothTorusSections hsmooth hcalc
      rho hπ hG hK hmax _ H χ hφ
    exact ⟨_, hφLJ, (hfixed.2 P M U Q M' V A A' p iU l a r hA hT q iV l' a' r' hA' hT' π' w c hG hU
      hV hmul hl' hw jU jV hjU hjV K hK hK' rho hsmooth hcalc hmax hrho L J hL hLK hJ).2.2⟩

end Torus

/-- **Reduction of the split torus parts for one covering.** -/
theorem coverSmoothTorusReduction : CoverSmoothTorusReductionStatement.{u, v} := by
  intro F _ _ G _ _ E _ _ _ π σ hπ hσ hKf hfixed hfrechet hcd
  refine ⟨coverSmoothEisensteinSeriesTorusFor F G E π σ hπ hσ hfixed.1 hcd.1, ?_⟩
  intro _ P M U Q M' V A A' _ _ _ _ _ p _ iU l a r _ _ _ hA hT q _ iV l' _ a' r' _ _ _ hA' hT' π'
    w c hG hU hV hmul hl' hw jU jV hjU hjV K hK hK' N d rho hsmooth hcalc hmax hrho H H' χ χ' hχ
    hχ' x hH' hχχ'
  cases N with
  | zero =>
    have : Subsingleton (AdelicGroupPoints F G) :=
      subsingleton_adelicGroupPoints_of_isClosedSubgroup rho hrho
    obtain ⟨N', rho', hN', hrho', -⟩ :=
      exists_positiveMatrixEmbedding_of_isClosedSubgroup rho hrho hsmooth hcalc
    have h := coverSmoothIntertwiningTorus_of_pos F G E π σ hπ hσ hKf hfixed hfrechet hcd P M U Q
      M' V A A' p iU l a r hA hT q iV l' a' r' hA' hT' π' w c hG hU hV hmul hl' hw jU jV hjU hjV K
      hK hK' rho' hsmooth hcalc hmax hrho' hN' H H' χ χ' hχ hχ' hH' hχχ'
    rw [← coverSmoothTorusSections_eq_of_subsingleton hsmooth hcalc rho rho' π,
      ← coverSmoothTorusSections_eq_of_subsingleton hsmooth hcalc rho rho' π] at h
    exact h
  | succ N =>
    exact coverSmoothIntertwiningTorus_of_pos F G E π σ hπ hσ hKf hfixed hfrechet hcd P M U Q M'
      V A A' p iU l a r hA hT q iV l' a' r' hA' hT' π' w c hG hU hV hmul hl' hw jU jV hjU hjV K hK
      hK' rho hsmooth hcalc hmax hrho (Nat.succ_pos N) H H' χ χ' hχ hχ' hH' hχχ'

end Langlands.Covering.CentralCover
