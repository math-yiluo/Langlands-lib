import Langlands.Representation.Plancherel.ParabolicPointUniformNumerator
import Langlands.Representation.Plancherel.AmbientCharacterFormNaturality
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegrabilityInputs
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalLeviTempered
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardLeviConstantTerm

/-! # Convergence in the open chamber for tempered inducing data -/

noncomputable section

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure TensorProduct
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard

namespace Langlands.Plancherel

open Aubert.General Induction StandardIntertwining

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

section Opposite
variable {F : Type u} [Field F]
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M G P : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] (hG : IsConnectedReductive G)
  {p : P ⟶ G} {l : M ⟶ P} {a : A.toGrp ⟶ M}
  (r : ParabolicRootPresentation p l a)

/-- The negative of the source defining cocharacter viewed in its maximal split torus. -/
def temperedOppositeIndex : SemistandardSpectralIndex r.data.i :=
  SemistandardSpectralIndex.ofCocharacter hG
    (RealTorusSpace.cocharacterMapInt r.data.f (-r.splitComponentCocharacter))

/-- The opposite index has exactly the given Levi subgroup of ambient points. -/
theorem temperedOppositeIndex_levi :
    levi (temperedOppositeIndex hG r) = parabolicLeviPointSubgroup p l := by
  change (Dynamic.centralizer ((CommGroupScheme.groupHom (-r.splitComponentCocharacter) ≫
    CommGroupScheme.groupHom r.data.f) ≫ r.data.i)).rationalPoints =
    (SubgroupFunctor.range (l ≫ p)).rationalPoints
  rw [Category.assoc, r.isCompatible.factor_comp, r.levi_eq_neg_splitComponentCocharacter]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The literal tempered coefficient condition is exactly rational temperedness
on the semistandard Levi scheme, with the restricted embedding and compact trace. -/
theorem temperedOppositeIndex_tempered_iff {K : OpenSubgroup (rationalPoints G)}
    (s : SemistandardLeviCompactTrace (temperedOppositeIndex hG r) K r.data.ν)
    {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
    (π : SmoothRep.{0, u, uV} ℂ (parabolicLeviPointSubgroup p l)) :
    letI : IsAffineHom s.model.scheme.X.hom := s.model.reductive.isAffineHom
    letI : LocallyOfFiniteType s.model.scheme.X.hom := by
      let := s.model.reductive.smooth
      infer_instance
    let e := RepresentedParabolic.subgroupCongrContinuous (temperedOppositeIndex_levi hG r)
    IsRationalTempered s.isCompact (ρ.restrict s.model.inclusion) s.iwasawa
        (SmoothRep.pullback (s.model.pointHomeomorph.trans e) π) ↔
      HasTemperedCoefficients (s.model.literalXi s.isCompact s.iwasawa ∘ e.symm)
        (fun m => rationalHeight (F := F) ρ (m : rationalPoints G)) π.representation := by
  intro e
  let : IsAffineHom s.model.scheme.X.hom := s.model.reductive.isAffineHom
  let : LocallyOfFiniteType s.model.scheme.X.hom := by
    let := s.model.reductive.smooth
    infer_instance
  let E := s.model.pointHomeomorph.trans e
  let ξ := s.model.literalXi s.isCompact s.iwasawa ∘ e.symm
  let σ := fun m : parabolicLeviPointSubgroup p l => rationalHeight (F := F) ρ (m : rationalPoints G)
  have hx : rationalXi s.isCompact s.iwasawa = ξ ∘ E := by
    funext m
    change _ = s.model.literalXi s.isCompact s.iwasawa (e.symm (e (s.model.pointHomeomorph m)))
    rw [e.symm_apply_apply, LeviModel.literalXi_pointHomeomorph]
  have hs : rationalHeight (F := F) (ρ.restrict s.model.inclusion) = σ ∘ E :=
    funext (rationalHeight_restrict_semistandardLevi ρ _ s.model)
  unfold IsRationalTempered
  rw [hx, hs]
  exact hasTemperedCoefficients_comp_continuousMulEquiv_iff ξ σ π.representation E

end Opposite

/-- Positivity of the normalized coroot evaluation for the Euclidean form `B`. -/
theorem pos_corootEvaluation_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : LinearMap.BilinForm ℝ E) (hB : ∀ {v}, v ≠ 0 → 0 < B v v) (x α : E) :
    0 < 2 * B x α / B α α ↔ 0 < B x α := by
  by_cases h : α = 0
  · simp [h]
  rw [lt_div_iff₀ (hB h), zero_mul, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)]

section Region
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {G M P P' Q U V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [Smooth G.X.hom] [IsAffine M.X.left]
  {p : P ⟶ G} {l : M ⟶ P} {p' : P' ⟶ G} {l' : M ⟶ P'}
  {a : A.toGrp ⟶ M} {n : U ⟶ P} {q : Q ⟶ G} {v : V ⟶ Q}
  (r : ParabolicRootPresentation p l a) (r' : ParabolicRootPresentation p' l' a)

/-- The full zero-threshold inequalities with the coroot normalized to take value two. -/
theorem mem_temperedIntertwiningRegion_iff (hM : l ≫ p = l' ≫ p')
    (hn : LeviSubgroup.IsGeometricUnipotentRadical n)
    (hQ : (Dynamic.parabolic
      (CommGroupScheme.groupHom (-r'.splitComponentCocharacter) ≫ a ≫ l' ≫ p')).IsRepresentedBy q)
    (hv : LeviSubgroup.IsGeometricUnipotentRadical v)
    (B : LinearMap.BilinForm ℝ (RealTorusSpace.Vstar A)) (hB : ∀ {x}, x ≠ 0 → 0 < B x x)
    (χ : unramifiedCharacters (parabolicLeviRationalNormCharacters r)) :
    χ ∈ parabolicPointUnramifiedIntertwiningRegion r B n q v 0 ↔
      ∀ α ∈ relativeRoots (a ≫ l ≫ p),
        0 < latticePairing A α r.splitComponentCocharacter →
          latticePairing A α r'.splitComponentCocharacter < 0 →
            let β := (1 : ℝ) ⊗ₜ[ℤ] α
            0 < 2 * B (SplitTorus.normalizedRealPart
              r.isCompatible.splitComponent.1.isSplitSubtorus.1
              (χ.val.toMonoidHom.comp (parabolicSplitComponentPointHom r))) β / B β β := by
  simp only [mem_parabolicPointUnramifiedIntertwiningRegion r r' hM hn hQ hv,
    pos_corootEvaluation_iff B hB]

end Region

/-- Waldspurger, Proposition IV.2.1. The inequalities use every root of the source
radical occurring in the opposite target radical. The output includes evaluation on
all actual sections with the supplied quotient measure. -/
def TemperedIntertwiningStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
    haveI := hG.isAffineHom
    haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    haveI := hG.smooth
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    letI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    ∀ (A : CommGroupScheme (Spec (CommRingCat.of F)))
      (M P P' Q U U' V : GroupScheme (Spec (CommRingCat.of F)))
      [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
      (p : P ⟶ G) (l : M ⟶ P) (p' : P' ⟶ G) (l' : M ⟶ P')
      (a : A.toGrp ⟶ M) (n : U ⟶ P) (n' : U' ⟶ P') (q : Q ⟶ G) (v : V ⟶ Q)
      (r : ParabolicRootPresentation p l a) (r' : ParabolicRootPresentation p' l' a)
      (_hLevi : l ≫ p = l' ≫ p')
      (_hn : LeviSubgroup.IsGeometricUnipotentRadical n)
      (_hn' : LeviSubgroup.IsGeometricUnipotentRadical n')
      (_hQ : (Dynamic.parabolic
        (CommGroupScheme.groupHom (-r'.splitComponentCocharacter) ≫ a ≫ l' ≫ p')).IsRepresentedBy q)
      (_hv : LeviSubgroup.IsGeometricUnipotentRadical v),
      letI : Mono r.data.i.hom.hom.left :=
        r.isCompatible.maximalSplit.isSplitSubtorus.mono
      letI : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left := by
        let := r.isCompatible.splitComponent.1.isSplitSubtorus.mono
        let := r.isCompatible.levi.isClosedSubgroup.mono
        let := r.isCompatible.parabolic.isClosedSubgroup.mono
        have : Mono (a ≫ l ≫ p).hom.hom.left := by
          change Mono (a.hom.hom.left ≫ l.hom.hom.left ≫ p.hom.hom.left)
          infer_instance
        exact mono_of_mono_fac
          (congrArg (fun z => z.hom.hom.left) r.isCompatible.factor_comp)
      ∀ [Fintype (relativeWeylGroup r.data.i)],
        let B := weylInducedCharacterForm r.isCompatible.splitComponent.1.isSplitSubtorus.1
          r.isCompatible.maximalSplit.isSplitSubtorus.1 r.data.f r.data.i
        let C := parabolicPointUnramifiedIntertwiningRegion r B n q v
        let Ppt := (SubgroupFunctor.range p).carrier
          (Over.mk (𝟙 (Spec (CommRingCat.of F))))
        let P'pt := (SubgroupFunctor.range p').carrier
          (Over.mk (𝟙 (Spec (CommRingCat.of F))))
        let Mpt := parabolicLeviPointSubgroup p l
        let Upt := (SubgroupFunctor.range (n ≫ p)).carrier
          (Over.mk (𝟙 (Spec (CommRingCat.of F))))
        let U'pt := (SubgroupFunctor.range (n' ≫ p')).carrier
          (Over.mk (𝟙 (Spec (CommRingCat.of F))))
        ∀ (h : IsSemidirectDecomposition Ppt Mpt Upt) (hU : IsClosed (Upt : Set (rationalPoints G)))
          (h' : IsSemidirectDecomposition P'pt Mpt U'pt)
          (hU' : IsClosed (U'pt : Set (rationalPoints G)))
          (K : OpenSubgroup (rationalPoints G)) (_hK : IsCompact (K : Set (rationalPoints G)))
          (_hKv : WeakExpansion.IsSpecialVertexCompact r.data.ν r.isCompatible.maximalSplit K)
          (_hPK : ∀ g : rationalPoints G, ∃ p : Ppt, ∃ k : K,
            g = (p : rationalPoints G) * (k : rationalPoints G))
          (s : SemistandardLeviCompactTrace (temperedOppositeIndex hG r) K r.data.ν)
          (N : ℕ) [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
          (_hρ : IsClosedSubgroup ρ),
          let e := RepresentedParabolic.subgroupCongrContinuous (temperedOppositeIndex_levi hG r)
          let ν := parabolicLeviRationalNormCharacters r
          let hM := isClosed_parabolicLeviPointSubgroup r
          ∀ [MeasurableSpace U'pt] [BorelSpace U'pt]
            [MeasurableSpace (Upt.subgroupOf U'pt)] [BorelSpace (Upt.subgroupOf U'pt)]
            [MeasurableSpace (QuotientSpace (U := Upt) U'pt)]
            [BorelSpace (QuotientSpace (U := Upt) U'pt)]
            (qν : Measure (QuotientSpace (U := Upt) U'pt))
            (μU' : Measure U'pt) (μI : Measure (Upt.subgroupOf U'pt))
            [IsHaarMeasure μU'] [μU'.Regular] [IsMulRightInvariant μU']
            [IsHaarMeasure μI] [μI.Regular] [IsMulRightInvariant μI]
            (hqν : QuotientIntegration.IsCompatible (Upt.subgroupOf U'pt) μU' μI qν)
            (π : SmoothRep.{0, u, uV} ℂ Mpt),
            π.IsAdmissible → π.HasFiniteLength →
            HasTemperedCoefficients (s.model.literalXi s.isCompact s.iwasawa ∘ e.symm)
              (fun m : Mpt => rationalHeight (F := F) ρ (m : rationalPoints G)) π.representation →
            ∀ χ ∈ C 0,
              let W := π.twist χ.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν χ)
              ∃ (hsq : SquaredModulusCompatibility h hU h' hU')
                (hfull : domain h hU U'pt W qν = ⊤),
                ∀ f : (DynamicNormalization.leviTwistedInductionFunctor h hU).obj W,
                  HasIntegral h hU U'pt W qν f
                    (Induction.eval P'pt (leviInflatedInducingRepresentation h' hU' W)
                      (fullSourceIntertwiner h hU h' hU' W qν μU' μI hqν hM hsq hfull f))

end Langlands.Plancherel
