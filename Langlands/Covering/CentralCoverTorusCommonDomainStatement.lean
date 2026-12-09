import Langlands.Covering.CentralCoverSmoothEisensteinStatements

/-! # A domain of holomorphy common to all finite levels for torus inducing data

Statements that, for a fixed inducing character on a split torus Levi of a finite
central covering, the Eisenstein series and the intertwining operators of all
compact-finite smooth sections, of every finite level, have continuations with one
domain of holomorphy. They are the continuation parts of the split torus statements of
`CoverSmoothEisensteinSeriesStatement` and `CoverSmoothIntertwiningStatement`, with the
sections to be continued restricted to those that are finite under the preimage of the
archimedean part of the Iwasawa compact; `coverTorusCommonDomain_of_smooth` records the
implication.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct Manifold

set_option autoImplicit false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme
  Langlands.Automorphic.GroupSchemeFunctions

section Sections

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {K : Subgroup (AdelicGroupPoints F G)}
  {E : Type v} [Group E] [TopologicalSpace E]
  {N d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (rho : MatrixRepresentation G (Fin N)) (π : E →* AdelicGroupPoints F G)
  (Γ : Subgroup E)

/-- The smooth sections induced from `χ` (`coverSmoothTorusSections`) that are finite
under the preimage in `E` of the archimedean part of `K`. The finite level may vary with
the section. -/
def coverCompactFiniteTorusSections (hK : IsIwasawaCompact p K) (H : Subgroup E)
    (χ : H →* ℂˣ) : Set (E → ℂ) :=
  {φ | φ ∈ coverSmoothTorusSections hsmooth hcalc rho π Γ hK H χ ∧
    IsInfiniteSubgroupFinite π (K.comap (ofInfinite F G).toMonoidHom) φ}

end Sections

/-- For a fixed inducing character on a split torus Levi of a finite central covering, the
Eisenstein series of all compact-finite sections, of every finite level, have
continuations with one domain of holomorphy `D`, in the sense of
`CoverSmoothEisensteinMeromorphicContinuationFor`. -/
def CoverTorusEisensteinCommonDomainStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [IsAffine P.X.left]
    [LocallyOfFiniteType P.X.hom]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
      IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
      IsMaximalCompactSubgroup F G K →
    ∀ (H : Subgroup E) (χ : H →* ℂˣ), IsCoverTorusInducingCharacter π p l σ H χ →
      CoverSmoothEisensteinMeromorphicContinuationFor hsmooth hcalc rho hN hrho π σ hK
        (r.IsRegularParameter hA hT)
        (coverCompactFiniteTorusSections hsmooth hcalc rho π
          (parabolicCoverSubgroup σ iU l jU) hK H χ)

/-- For fixed conjugate inducing characters on split torus Levis of associated parabolics,
the intertwining operators of all compact-finite sections, of every finite level, have
continuations with one domain of holomorphy `D` and values on `D` among the smooth sections
for the conjugate character, in the sense of
`CoverSmoothIntertwiningMeromorphicContinuationFor`. The presentation `r'` of the associated
parabolic is part of the data, as in `CoverSmoothIntertwiningStatement`. -/
def CoverTorusIntertwiningCommonDomainStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F)))
    (A A' : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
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
    (_hA' : IsSplitTorus A'.toGrp) (_hT' : IsSplitTorus r'.data.T.toGrp) (π' : Q ⟶ M')
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    LeviSubgroup.IsGeometricUnipotentRadical iV → IsIso (subgroupMultiplication l' iV) →
    l' ≫ π' = 𝟙 M' → IsWeylConjugation p l q l' w c →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E) (jV : parabolicUnipotentImage F q iV →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
      IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU →
      IsUnipotentLift π σ (parabolicUnipotentImage F q iV) jV →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K)
      (hK' : IsIwasawaCompact q K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
      IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
      ∀ (H H' : Subgroup E) (χ : H →* ℂˣ) (χ' : H' →* ℂˣ),
        IsCoverTorusInducingCharacter π p l σ H χ →
        IsCoverTorusInducingCharacter π q l' σ H' χ' →
        let x := σ (rationalInnerPoint F G w)
        H' = H.map (MulAut.conj x).toMonoidHom →
        (∀ (h : H) (h' : H'), (h' : E) = x * h * x⁻¹ → χ' h' = χ h) →
          CoverSmoothIntertwiningMeromorphicContinuationFor
            (coverCompactFiniteTorusSections hsmooth hcalc rho π
              (parabolicCoverSubgroup σ iU l jU) hK H χ)
            (coverSmoothTorusSections hsmooth hcalc rho π
              (parabolicCoverSubgroup σ iV l' jV) hK' H' χ')
            (r.IsRegularParameter hA hT)
            (intertwiningOperator hK hK' π σ iU l iV jV c π' w)

/-- Domains of holomorphy common to all finite levels for the Eisenstein series and the
intertwining operators of compact-finite sections with fixed split torus inducing data on
finite central coverings, including the identity covering. -/
def CoverTorusCommonDomainStatement : Prop :=
  CoverTorusEisensteinCommonDomainStatement.{u, v} ∧
    CoverTorusIntertwiningCommonDomainStatement.{u, v}

/-- The smooth statements imply the common-domain statements: the latter restrict the
sections of the source space of the torus statements of
`CoverSmoothEisensteinTheoremStatement` to the compact-finite ones. -/
theorem coverTorusCommonDomain_of_smooth
    (h : CoverSmoothEisensteinTheoremStatement.{u, v}) :
    CoverTorusCommonDomainStatement.{u, v} := by
  refine ⟨?_, ?_⟩
  · intro F _ _ G P M U A _ _ _ _ p _ iU l a r _ _ _ hA hT hG hU E _ _ _ π σ jU hπ hσ hjU
      K hK N d rho hN hrho hsmooth hcalc hKmax H χ hχ
    obtain ⟨E', D, hE'⟩ := ((h.1 F G P M U A p iU l a r hA hT hG hU E π σ jU hπ hσ hjU
      K hK rho hN hrho hsmooth hcalc hKmax).2 H χ hχ).1
    exact ⟨E', D, fun φ hφ => hE' φ hφ.1⟩
  · intro F _ _ G P M U Q M' V A A' _ _ _ _ _ _ _ _ p _ iU l a r _ _ _ hA hT q _ iV l' _ a' r'
      _ _ _ hA' hT' π' w c hG hU hV hmul hπ' hw E _ _ _ π σ jU jV hcov hσ hjU hjV
      K hK hK' N d rho hsmooth hcalc hKmax hrho H H' χ χ' hχ hχ' x hH hχχ'
    obtain ⟨M'', D, hM⟩ := ((h.2 F G P M U Q M' V A A' p iU l a r hA hT q iV l' a' r' hA' hT'
      π' w c hG hU hV hmul hπ' hw E π σ jU jV hcov hσ hjU hjV K hK hK' rho hsmooth hcalc
      hKmax hrho).2 H H' χ χ' hχ hχ' hH hχχ').1
    exact ⟨M'', D, fun φ hφ => hM φ hφ.1⟩

end Langlands.Covering.CentralCover
