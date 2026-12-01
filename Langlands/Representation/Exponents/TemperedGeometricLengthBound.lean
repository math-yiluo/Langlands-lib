import Langlands.Representation.Exponents.TemperedGeometricLemmaProof
import Langlands.Representation.Exponents.SelfUnitaryPieceMultiplicityUnconditional
import Langlands.Representation.Exponents.SquareIntegrableNormalizedTemperedProof
import Langlands.Representation.Exponents.LeviInductionEmbeddings
import Langlands.Representation.Filtration.RepresentationLength
import Langlands.GroupScheme.Rational.SplitComponentProof

/-! # Length of the unitary Jacquet module of an induced square-integrable representation -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands

section Generic

variable {k : Type*} {G : Type*} [Field k] [Monoid G]
  {V : Type*} {W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Length does not increase along an injective intertwiner. -/
theorem repLength_le_of_injective {ρ : Representation k G V} {σ : Representation k G W}
    (f : ρ.IntertwiningMap σ) (hf : Function.Injective f) : repLength ρ ≤ repLength σ :=
  Module.length_le_of_injective (Representation.IntertwiningMap.equivLinearMapAsModule ρ σ f)
    (fun _ _ h => hf h)

end Generic

end Langlands

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance temperedGeometricLengthAmbientTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  {P M N Q L U : GroupScheme (Spec (CommRingCat.of k))}
  {p : P ⟶ G} {l : M ⟶ P} {r : N ⟶ P} {hp : IsParabolicSubgroup p}
  {hr : LeviSubgroup.IsGeometricUnipotentRadical r} {hl : IsRationalLeviSubgroup l}
  {hmul : IsIso (subgroupMultiplication l r)}
  {q : Q ⟶ G} {lQ : L ⟶ Q} {rQ : U ⟶ Q} {hq : IsParabolicSubgroup q}
  {hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ} {hlQ : IsRationalLeviSubgroup lQ}
  {hmulQ : IsIso (subgroupMultiplication lQ rQ)} {z : rationalPoints G}

namespace GeometricLemmaIntersectionDatum

variable
  (D : GeometricLemmaIntersectionDatum p l r hp hr hl hmul q lQ rQ hq hrQ hlQ hmulQ z)
  {A' : CommGroupScheme (Spec (CommRingCat.of k))} {a' : A'.toGrp ⟶ D.M'}
  (ha' : IsSplitComponent a')
  (σ : letI := leviPointTopology l hl; SmoothRep.{0, u, v} ℂ (rationalPoints M))

set_option maxHeartbeats 800000 in
/-- The unitary piece `i^L_{Q'} e^* (r^M_{P'} σ)_0` embeds in the geometric piece
`i^L_{Q'} e^* r^M_{P'} σ`, so it is no longer. -/
theorem repLength_unitaryPieceRep_le :
    letI := leviPointTopology l hl
    repLength (D.unitaryPieceRep ha' σ).ρ ≤ repLength (D.pieceFunctor.obj σ).ρ := by
  have := hl.isConnectedReductive.isAffineHom
  have := hlQ.isConnectedReductive.isAffineHom
  let := leviPointTopology l hl
  let := leviPointTopology lQ hlQ
  have := leviPoints_locallyCompactSpace p l hp hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  have := leviPoints_locallyCompactSpace q lQ hq hlQ
  have := leviPoints_nonarchimedeanGroup q lQ hq hlQ
  let := leviPointTopology D.l' D.hl'
  let := leviPointTopology D.lQ' D.hlQ'
  have := D.hlQ'.isConnectedReductive.isAffineHom
  let J₀ := leviUnitaryJacquetModule D.p' D.l' D.r' D.hp' D.hl' D.hr' D.hmul' ha' σ
  let J := (leviJacquetFunctor D.p' D.l' D.r' D.hp' D.hr' D.hl' D.hmul').obj σ
  let i := SmoothRep.hom (leviUnitaryJacquetModuleι D.p' D.l' D.r' D.hp' D.hl' D.hr' D.hmul' ha' σ)
  let i' : (SmoothRep.pullback D.e J₀).representation.IntertwiningMap
      (SmoothRep.pullback D.e J).representation :=
    { toLinearMap := i.toLinearMap
      isIntertwining' := fun x => i.isIntertwining' (D.e x) }
  have hi' : Function.Injective i' :=
    leviUnitaryJacquetModuleι_injective D.p' D.l' D.r' D.hp' D.hl' D.hr' D.hmul' ha' σ
  exact repLength_le_of_injective
    (leviInductionMap D.q' D.lQ' D.rQ' D.hq' D.hlQ' D.hrQ' D.hmulQ' i')
    (leviInductionMap_injective D.q' D.lQ' D.rQ' D.hq' D.hlQ' D.hrQ' D.hmulQ' i' hi')

set_option maxHeartbeats 800000 in
/-- A unitary piece whose unitary Jacquet part vanishes has length zero. -/
theorem repLength_unitaryPieceRep_eq_zero
    (h : haveI := hl.isConnectedReductive.isAffineHom
      letI := leviPointTopology l hl
      haveI := leviPoints_locallyCompactSpace p l hp hl
      haveI := leviPoints_nonarchimedeanGroup p l hp hl
      unitaryJacquetPart D.p' D.l' D.r' D.hp' D.hl' D.hr' D.hmul' ha' σ = ⊥) :
    repLength (D.unitaryPieceRep ha' σ).ρ = 0 := by
  have := hl.isConnectedReductive.isAffineHom
  have := hlQ.isConnectedReductive.isAffineHom
  let := leviPointTopology l hl
  let := leviPointTopology lQ hlQ
  have := leviPoints_locallyCompactSpace p l hp hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  have := leviPoints_locallyCompactSpace q lQ hq hlQ
  have := leviPoints_nonarchimedeanGroup q lQ hq hlQ
  let := leviPointTopology D.l' D.hl'
  let := leviPointTopology D.lQ' D.hlQ'
  have hsub : Subsingleton
      (leviUnitaryJacquetModule D.p' D.l' D.r' D.hp' D.hl' D.hr' D.hmul' ha' σ) := by
    constructor
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have ha' : a ∈ (⊥ : Subrepresentation
        ((jacquetFunctor D.p' D.l' D.r' D.hp' D.hr' D.hl' D.hmul').obj σ).representation).toSubmodule := by
      rw [← h]
      exact ha
    have hb' : b ∈ (⊥ : Subrepresentation
        ((jacquetFunctor D.p' D.l' D.r' D.hp' D.hr' D.hl' D.hmul').obj σ).representation).toSubmodule := by
      rw [← h]
      exact hb
    have ha0 : a = 0 := ha'
    have hb0 : b = 0 := hb'
    subst ha0 hb0
    rfl
  rw [repLength_eq_zero_iff]
  constructor
  intro f g
  apply Subtype.ext
  apply Subtype.ext
  funext y
  exact hsub.elim _ _

end GeometricLemmaIntersectionDatum

open GeometricLemmaIntersectionDatum

end Langlands.Aubert.General.RepresentedParabolic

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme MeasureTheory

open scoped Classical in
set_option maxHeartbeats 1600000 in
/-- **Length of the unitary Jacquet module of an induced square-integrable
representation** (Waldspurger III.3.2 and III.3.3, length form). For `ρ` square
integrable modulo the center of `M(F)`, the unitary part of the Jacquet module along
`Q` of `i^G_P ρ` has length at most the sum of the lengths of the geometric-lemma
pieces `i^L_{Q'} e^* r^M_{P'} ρ` over those double cosets `P z Q` whose first
intersection parabolic `P' = M ∩ z Q z⁻¹` is all of `M`. -/
theorem repLength_leviUnitaryJacquetModule_le_sum_fullPieces
    (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [T2Space k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
    ∀ [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
      (P M N Q L U : GroupScheme (Spec (CommRingCat.of k)))
      (p : P ⟶ G) (l : M ⟶ P) (r : N ⟶ P)
      (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
      (hr : LeviSubgroup.IsGeometricUnipotentRadical r)
      (hmul : IsIso (subgroupMultiplication l r))
      (q : Q ⟶ G) (lQ : L ⟶ Q) (rQ : U ⟶ Q)
      (hq : IsParabolicSubgroup q) (hlQ : IsRationalLeviSubgroup lQ)
      (hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ)
      (hmulQ : IsIso (subgroupMultiplication lQ rQ))
      (AL : CommGroupScheme (Spec (CommRingCat.of k))) (aL : AL.toGrp ⟶ L)
      (haL : IsSplitComponent aL),
      haveI := hl.isConnectedReductive.isAffineHom
      letI : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
      haveI : LocallyCompactSpace (rationalPoints M) := leviPoints_locallyCompactSpace p l hp hl
      haveI : NonarchimedeanGroup (rationalPoints M) := leviPoints_nonarchimedeanGroup p l hp hl
      haveI := hlQ.isConnectedReductive.isAffineHom
      letI : TopologicalSpace (rationalPoints L) := leviPointTopology lQ hlQ
      ∀ [MeasurableSpace (rationalPoints M ⧸ Subgroup.center (rationalPoints M))]
        [BorelSpace (rationalPoints M ⧸ Subgroup.center (rationalPoints M))]
        (haarM : Measure (rationalPoints M ⧸ Subgroup.center (rationalPoints M)))
        [haarM.IsHaarMeasure] (ρ : SmoothRep.{0, u, v} ℂ (rationalPoints M)),
        IsSquareIntegrableModCenter ρ.representation haarM →
          ∃ (m : ℕ)
            (c : Fin m ≃ DoubleCoset.Quotient (pointImage p : Set (rationalPoints G))
              (pointImage q : Set (rationalPoints G)))
            (z : Fin m → rationalPoints G),
            (∀ i, DoubleCoset.mk (pointImage p) (pointImage q) (z i) = c i) ∧
            ∃ D : ∀ i, GeometricLemmaIntersectionDatum p l r hp hr hl hmul
                q lQ rQ hq hrQ hlQ hmulQ (z i),
              repLength (SmoothRep.toRep.obj
                  (leviUnitaryJacquetModule q lQ rQ hq hlQ hrQ hmulQ haL
                    ((leviInductionFunctor p l r hp hr hl hmul).obj ρ))).ρ ≤
                ∑ i ∈ Finset.univ.filter (fun i => IsIso (D i).p'),
                  repLength ((D i).pieceFunctor.obj ρ).ρ := by
  let := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ P M N Q L U p l r hp hl hr hmul q lQ rQ hq hlQ hrQ hmulQ AL aL haL _ _ haarM _ ρ
    hsq
  have := hl.isConnectedReductive.isAffineHom
  let := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace p l hp hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  have := hlQ.isConnectedReductive.isAffineHom
  let := leviPointTopology lQ hlQ
  have hρ := squareIntegrableNormalizedTempered.{u, v} k M hl.isConnectedReductive haarM ρ hsq
  obtain ⟨m, c, z, hz, D, h⟩ := temperedGeometricLemma.{u, v} k G hG P M N Q L U p l r hp hl
    hr hmul q lQ rQ hq hlQ hrQ hmulQ AL aL haL ρ hρ
  refine ⟨m, c, z, hz, D, ?_⟩
  choose A' a' ha' using fun i =>
    (splitComponentStatement k (D i).M' (D i).hl'.isConnectedReductive).1
  obtain ⟨s, e, hs⟩ := h A' a' ha'
  rw [repLength_eq_sum_of_filtration s]
  have hpiece : ∀ j, repLength (s.gradedRepresentation j).ρ =
      repLength ((D (e j)).unitaryPieceRep (ha' (e j)) ρ).ρ := fun j =>
    repLength_congr (hs j).some
  have hgraded : ∑ j, repLength (s.gradedRepresentation j).ρ =
      ∑ i, repLength ((D i).unitaryPieceRep (ha' i) ρ).ρ :=
    Fintype.sum_equiv e _ (fun i => repLength ((D i).unitaryPieceRep (ha' i) ρ).ρ) hpiece
  rw [hgraded, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => IsIso (D i).p')]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i => ¬ IsIso (D i).p'),
      repLength ((D i).unitaryPieceRep (ha' i) ρ).ρ = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hnot : ¬ IsIso (D i).p' := (Finset.mem_filter.mp hi).2
    exact (D i).repLength_unitaryPieceRep_eq_zero (ha' i) ρ
      (unitaryJacquetPart_eq_bot_of_tempered_squareIntegrable M hl.isConnectedReductive haarM ρ
        hρ hsq (D i).P' (D i).M' (D i).N' (A' i) (D i).p' (D i).l' (D i).r' (a' i) (D i).hp'
        (D i).hl' (D i).hr' (D i).hmul' (ha' i) hnot)
  rw [hzero, add_zero]
  exact Finset.sum_le_sum fun i _ => (D i).repLength_unitaryPieceRep_le (ha' i) ρ

end Langlands.Aubert.General.RepresentedParabolic
