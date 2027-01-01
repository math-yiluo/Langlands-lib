import Langlands.Stabilization.Local.WeightedPadic.PrimitivePiece
import Langlands.Representation.Exponents.TemperedJacquetStructure
import Langlands.Representation.Exponents.TemperedJacquetLinearRestriction
import Langlands.Representation.Exponents.LeviFrobeniusReciprocityProof

/-! # Fullness on intermediate discrete induction -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.Generation.Support
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarishChandraSchwartz
open Aubert.General Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace Intermediate
variable {X Y : SourceSpace F} {P : ParabolicDatum X.G} {L : SourceLevi X Y}
  (A : Intermediate P L) (σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M))

private theorem single_grade {G H : Type} [Group G] [Group H]
    {M R : Rep.{u} ℂ H} {n : ℕ} (s : ObjectRepFiltration M n)
    (e : Equiv.Perm (Fin n)) (D : Fin n → Rep.{u} ℂ H)
    (hD : ∀ j, Nonempty ((s.gradedRepresentation j).ρ.Equiv (D (e j)).ρ))
    (K Q : Subgroup G) (c : Fin n ≃ DoubleCoset.Quotient (K : Set G) Q)
    (z : Fin n → G) (hz : ∀ i, DoubleCoset.mk K Q (z i) = c i)
    (hb : ∀ i, ∀ f : (D i).ρ.IntertwiningMap R.ρ, f ≠ 0 →
      z i ∈ Q ∧ HomSpace.length (D i).ρ R.ρ ≤ HomSpace.length R.ρ R.ρ) :
    HomSpace.length M.ρ R.ρ ≤ HomSpace.length R.ρ R.ρ := by
  let i₀ := e.symm (c.symm (DoubleCoset.mk K Q 1))
  have key (j : Fin n) : HomSpace.length (s.gradedRepresentation j).ρ R.ρ = 0 ∨
      j = i₀ ∧ HomSpace.length (s.gradedRepresentation j).ρ R.ρ ≤ HomSpace.length R.ρ R.ρ := by
    obtain ⟨b⟩ := hD j
    rw [HomSpace.length_congr_left R.ρ b]
    by_cases h : ∃ f : (D (e j)).ρ.IntertwiningMap R.ρ, f ≠ 0
    · obtain ⟨f,hf⟩ := h
      obtain ⟨hq,hb'⟩ := hb _ f hf
      refine Or.inr ⟨?_,hb'⟩
      unfold i₀
      rw [Equiv.eq_symm_apply,Equiv.eq_symm_apply,← hz,DoubleCoset.eq]
      exact ⟨1,K.one_mem,_,Q.inv_mem hq,by simp⟩
    · push Not at h
      exact Or.inl (Module.length_eq_zero_iff.mpr ⟨fun f g => (h f).trans (h g).symm⟩)
  refine (HomSpace.length_le_of_single_piece s R.ρ i₀
    (fun j hj => (key j).resolve_right (fun h => hj h.1))).trans ?_
  exact (key i₀).elim (fun h => h.le.trans bot_le) (fun h => h.2)

variable {C : CommGroupScheme (Spec (CommRingCat.of F))} {a : C.toGrp ⟶ Y.G}
  (ha : IsSplitComponent a)

/-- The unitary part for the parabolic of the measured Levi. -/
abbrev restriction (L : SourceLevi X Y) {C : CommGroupScheme (Spec (CommRingCat.of F))}
    {a : C.toGrp ⟶ Y.G} (ha : IsSplitComponent a) (π : SmoothRep.{0,0,u} ℂ (rationalPoints X.G)) :=
  leviUnitaryJacquetModule L.L.incl L.L.levi L.L.radical L.L.parabolic L.L.rational
    L.L.unipotent L.L.decomposition ha π

section Raw

set_option maxHeartbeats 1500000 in
private theorem raw_length (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
    ∀ [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
      (P M N Q L U : GroupScheme (Spec (CommRingCat.of F)))
      (p : P ⟶ G) (l : M ⟶ P) (r : N ⟶ P)
      (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
      (hr : LeviSubgroup.IsGeometricUnipotentRadical r)
      (hmul : IsIso (subgroupMultiplication l r))
      (q : Q ⟶ G) (lQ : L ⟶ Q) (rQ : U ⟶ Q)
      (hq : IsParabolicSubgroup q) (hlQ : IsRationalLeviSubgroup lQ)
      (hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ)
      (hmulQ : IsIso (subgroupMultiplication lQ rQ))
      (AL : CommGroupScheme (Spec (CommRingCat.of F))) (aL : AL.toGrp ⟶ L)
      (haL : IsSplitComponent aL),
      haveI := hl.isConnectedReductive.isAffineHom
      letI : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
      haveI : LocallyCompactSpace (rationalPoints M) := leviPoints_locallyCompactSpace p l hp hl
      haveI : NonarchimedeanGroup (rationalPoints M) := leviPoints_nonarchimedeanGroup p l hp hl
      haveI := hlQ.isConnectedReductive.isAffineHom
      letI : TopologicalSpace (rationalPoints L) := leviPointTopology lQ hlQ
      ∀ (ρ : SmoothRep.{0,0,u} ℂ (rationalPoints M)) (R : Rep.{u} ℂ (rationalPoints L)),
        IsNormalizedExponentTempered hl.isConnectedReductive ρ →
        (∀ (z : rationalPoints G) (D : GeometricLemmaIntersectionDatum p l r hp hr hl hmul
              q lQ rQ hq hrQ hlQ hmulQ z)
            (C' : CommGroupScheme (Spec (CommRingCat.of F))) (a' : C'.toGrp ⟶ D.M')
            (ha' : IsSplitComponent a'),
          ∀ f : (D.unitaryPieceRep ha' ρ).ρ.IntertwiningMap R.ρ, f ≠ 0 →
            z ∈ pointImage q ∧ HomSpace.length (D.unitaryPieceRep ha' ρ).ρ R.ρ ≤
              HomSpace.length R.ρ R.ρ) →
        HomSpace.length (leviUnitaryJacquetModule q lQ rQ hq hlQ hrQ hmulQ haL
          ((leviInductionFunctor p l r hp hr hl hmul).obj ρ)).representation R.ρ ≤
          HomSpace.length R.ρ R.ρ := by
  have := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ P M N Q L U p l r hp hl hr hmul q lQ rQ hq hlQ hrQ hmulQ AL aL haL
  have := hl.isConnectedReductive.isAffineHom
  let := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace p l hp hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  have := hlQ.isConnectedReductive.isAffineHom
  let := leviPointTopology lQ hlQ
  intro ρ R ht hb
  obtain ⟨n,c,z,hz,D,hD⟩ := temperedGeometricLemma F G hG P M N Q L U p l r hp hl hr hmul
    q lQ rQ hq hlQ hrQ hmulQ AL aL haL ρ ht
  choose C' a' ha' using fun i => (splitComponentStatement F (D i).M' (D i).hl'.isConnectedReductive).1
  obtain ⟨s,e,h⟩ := hD C' a' ha'
  exact single_grade (R := R) s e (fun i => (D i).unitaryPieceRep (ha' i) ρ)
    h (pointImage p) (pointImage q) c z hz (fun i => hb (z i) (D i) (C' i) (a' i) (ha' i))

end Raw

private theorem piece_aux (hs : Discrete σ) (hL : Confines X P σ L) (hA : A.OverPoint 1)
    (z : rationalPoints X.G) (D : Intersection P L z)
    {C' : CommGroupScheme (Spec (CommRingCat.of F))} {a' : C'.toGrp ⟶ D.M'} (ha' : IsSplitComponent a')
    (V : Rep.{u} ℂ (rationalPoints Y.G)) (he : V = D.unitaryPieceRep ha' σ) :
    ∀ f : V.ρ.IntertwiningMap (A.rep σ).obj.ρ, f ≠ 0 →
      z ∈ pointImage L.L.incl ∧ HomSpace.length V.ρ (A.rep σ).obj.ρ ≤
        HomSpace.length (A.rep σ).obj.ρ (A.rep σ).obj.ρ := by
  subst V
  intro f hf
  obtain ⟨hm,hl⟩ := piece_bound D ha' σ A hs hL hA f hf
  obtain ⟨x,hx⟩ := hm
  exact ⟨⟨rationalPoints.map L.L.levi x,hx⟩,hl⟩

private theorem piece_for_raw (hs : Discrete σ) (hL : Confines X P σ L) (hA : A.OverPoint 1) :
    haveI := P.hl.isConnectedReductive.isAffineHom
    letI : TopologicalSpace (rationalPoints P.M) := leviPointTopology P.l P.hl
    haveI : LocallyCompactSpace (rationalPoints P.M) := leviPoints_locallyCompactSpace P.p P.l P.hp P.hl
    haveI : NonarchimedeanGroup (rationalPoints P.M) := leviPoints_nonarchimedeanGroup P.p P.l P.hp P.hl
    haveI := L.L.rational.isConnectedReductive.isAffineHom
    letI : TopologicalSpace (rationalPoints Y.G) := leviPointTopology L.L.levi L.L.rational
    ∀ (z : rationalPoints X.G) (D : GeometricLemmaIntersectionDatum P.p P.l P.r P.hp P.hr P.hl P.hmul
          L.L.incl L.L.levi L.L.radical L.L.parabolic L.L.unipotent L.L.rational L.L.decomposition z)
        (C' : CommGroupScheme (Spec (CommRingCat.of F))) (a' : C'.toGrp ⟶ D.M')
        (ha' : IsSplitComponent a'),
      ∀ f : (D.unitaryPieceRep ha' σ).ρ.IntertwiningMap (A.rep σ).obj.ρ, f ≠ 0 →
        z ∈ pointImage L.L.incl ∧ HomSpace.length (D.unitaryPieceRep ha' σ).ρ (A.rep σ).obj.ρ ≤
          HomSpace.length (A.rep σ).obj.ρ (A.rep σ).obj.ρ := by
  intro z D C' a' ha'
  exact A.piece_aux σ hs hL hA z D ha' _ rfl

private theorem restriction_aux (hs : Discrete σ) (hL : Confines X P σ L) (hA : A.OverPoint 1) :
    HomSpace.length (leviUnitaryJacquetModule L.L.incl L.L.levi L.L.radical L.L.parabolic L.L.rational
      L.L.unipotent L.L.decomposition ha
      ((leviInductionFunctor P.p P.l P.r P.hp P.hr P.hl P.hmul).obj σ)).representation (A.rep σ).obj.ρ ≤
      HomSpace.length (A.rep σ).obj.ρ (A.rep σ).obj.ρ :=
  raw_length X.G X.D.reductive P.P P.M P.U _ Y.G _ P.p P.l P.r P.hp P.hl P.hr P.hmul
    L.L.incl L.L.levi L.L.radical L.L.parabolic L.L.rational L.L.unipotent L.L.decomposition C a ha
    σ (A.rep σ).obj (discrete_tempered X P σ hs) (A.piece_for_raw σ hs hL hA)

theorem restriction_length (hs : Discrete σ) (hL : Confines X P σ L) (hA : A.OverPoint 1) :
    HomSpace.length (restriction L ha ((induction X P).obj σ)).representation (A.rep σ).representation ≤
      HomSpace.length (A.rep σ).representation (A.rep σ).representation :=
  A.restriction_aux σ ha hs hL hA

theorem hom_length (π : SmoothRep.{0,0,u} ℂ (rationalPoints X.G))
    (R : SmoothRep.{0,0,u} ℂ (rationalPoints Y.G))
    (hπ : IsNormalizedExponentTempered X.D.reductive π)
    (hR : IsNormalizedExponentTempered Y.D.reductive R) :
    HomSpace.length π.representation ((induce L).obj R).representation ≤
      HomSpace.length (restriction L ha π).representation R.representation := by
  obtain ⟨e,-⟩ := leviFrobeniusReciprocity F X.G X.D.reductive _ Y.G _ L.L.incl L.L.levi
    L.L.radical L.L.parabolic L.L.rational L.L.unipotent L.L.decomposition π R
  have hspan := (hπ.unitaryJacquetPart_isCompl L.L.incl L.L.levi L.L.radical L.L.parabolic
    L.L.rational L.L.unipotent L.L.decomposition ha).sup_eq_top
  have hi := leviUnitaryJacquetRestrictionLinearMap_injective L.L.incl L.L.levi L.L.radical
    L.L.parabolic L.L.rational L.L.unipotent L.L.decomposition ha π R hR hspan
  exact e.length_eq.le.trans (Module.length_le_of_injective _ hi)

/-- All endomorphisms of the two-stage induction come from its intermediate representation. -/
theorem full (hs : Discrete σ) (hL : Confines X P σ L) (hA : A.OverPoint 1) :
    FullAt (induce L) (A.rep σ) := by
  have hr := A.properties σ hs
  apply fullAt_induce_of_length L (A.rep σ) hr.finite hr.tempered.isAdmissible
  obtain ⟨E⟩ := A.stages σ hs hA
  obtain ⟨C,a,ha⟩ := (splitComponentStatement F Y.G Y.D.reductive).1
  rw [← HomSpace.length_congr_left _ (SmoothRep.equivOfIso E)]
  exact (hom_length (L := L) ha _ _ (induced_discrete X P σ hs).tempered hr.tempered).trans
    (A.restriction_length σ ha hs hL hA)

end Intermediate
end Langlands.Stabilization.Local.WeightedPadic.Generation.Support
