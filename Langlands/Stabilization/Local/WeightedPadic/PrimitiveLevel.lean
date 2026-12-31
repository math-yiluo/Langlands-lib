import Langlands.Stabilization.Local.WeightedPadic.PrimitiveSupport
import Langlands.Representation.Exponents.ArbitraryParabolicQuotientCompactProof
import Langlands.Representation.Induction.CompactQuotientProof
import Langlands.Representation.Plancherel.CentralSubgroupComparisonProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSquareIntegrableDecayProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalDiscreteSeriesOrbitFinitenessProof
import Langlands.Topology.LocallyProfiniteProof

/-! # Counting rigid discrete supports at a fixed level -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic.Generation.Support
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral Plancherel HarishChandraSchwartz
open Aubert.General Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F}
  {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private theorem uniform_level (X : SourceSpace F) (P : ParabolicDatum X.G)
    (H : CompactOpenSubgroup (rationalPoints X.G)) :
    ∃ K : CompactOpenSubgroup (rationalPoints P.M), ∀ (τ : TemperedOmega.{u} X)
      (σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M)),
      Visible H τ → Occurs τ P σ → fixedVectors σ.representation K.toSubgroup ≠ ⊥ := by
  let D := isSemidirectDecomposition_pointImage P.p P.l P.r P.hp.isClosedSubgroup P.hr P.hmul
  let C := isClosed_pointImage_comp P.p P.r P.hp.isClosedSubgroup P.hr.1.isClosedSubgroup
  let L := leviPointsEquiv P.p P.l P.hp P.hl
  let j := (Subgroup.inclusion D.levi_le).comp L.toMulEquiv.toMonoidHom
  have hj : Continuous j := (continuous_subtype_val.comp L.continuous).subtype_mk _
  have : CompactSpace (Induction.LeftQuotient (pointImage P.p)) :=
    arbitraryParabolicQuotientCompact F X.G X.D.reductive P.P P.p P.hp
  obtain ⟨s,hs⟩ := Induction.exists_finset_doubleCoset_cover (pointImage P.p) H.val
  let χ := inductionCharacter _ _ C D.le_normalizer
  let U : Set (pointImage P.p) := (χ.toMonoidHom.ker : Set _) ∩
    ⋂ x : s, (Induction.conjOpenSubgroup (pointImage P.p) H.val x.val : Set _)
  have hu : IsOpen U := χ.isOpen_ker.inter (isOpen_iInter_of_finite fun x =>
    (Induction.conjOpenSubgroup _ _ _).isOpen)
  have h1 : j 1 ∈ U := by
    rw [map_one]
    exact ⟨Subgroup.one_mem _, Set.mem_iInter.mpr fun x => (Induction.conjOpenSubgroup _ _ x.val).one_mem⟩
  obtain ⟨K,hK,hku⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig
    (rationalPoints P.M)).mp Langlands.Topology.isLocallyProfinite_of_mathlib).2 _
    ((hu.preimage hj).mem_nhds h1)
  refine ⟨⟨K,hK⟩,fun τ σ hτ hσ => ?_⟩
  obtain ⟨v,hv,hvK⟩ := hτ
  obtain ⟨i,hi⟩ := hσ
  let ρ := inducingRepresentation D C (SmoothRep.pullback L.symm σ)
  let f : fixedVectors (Induction.smoothInduced (pointImage P.p) ρ) H.toSubgroup :=
    ⟨i v, fun h => (i.isIntertwining _ _ h.val v).symm.trans (congrArg i (hvK h))⟩
  have hf : f ≠ 0 := fun he => hv (hi (by rw [map_zero]; exact congrArg Subtype.val he))
  obtain ⟨x,hx⟩ : ∃ x : s, Induction.fixedEvaluation _ ρ H.val s f x ≠ 0 := by
    by_contra! h
    apply hf
    apply Induction.fixedEvaluation_injective _ ρ H.val s hs
    rw [map_zero]
    exact funext h
  let w := Induction.fixedEvaluation _ ρ H.val s f x
  have hw : w.val ∈ fixedVectors σ.representation K.toSubgroup := by
    intro m
    have hu' : j m.val ∈ U := hku m.property
    have he := w.property ⟨j m.val, Set.mem_iInter.mp hu'.2 x⟩
    change (χ.toMonoidHom (j m.val) : ℂ) •
      σ.representation (L.symm (D.projection (j m.val))) w.val = w.val at he
    have hp : D.projection (j m.val) = L m.val := D.projection_levi _
    rw [MonoidHom.mem_ker.mp hu'.1, Units.val_one, one_smul, hp, L.symm_apply_apply] at he
    exact he
  intro hb
  apply hx
  change fixedVectors σ.representation K.toSubgroup = ⊥ at hb
  rw [hb] at hw
  exact Subtype.ext hw

section Center
variable (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffine M.X.left]
  [LocallyOfFiniteType M.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} (a : T.toGrp ⟶ M)

/-- Regard a discrete series defined using the full center as a class on the
quotient by the image of the split component. -/
def splitDiscreteClass (hM : IsConnectedReductive M) (ha : IsSplitComponent a)
    (σ : SmoothRep.{0,0,u} ℂ (rationalPoints M)) (hσ : Discrete σ) :
    let A := (rationalPoints.map a).range
    let hA := ha.isCentralSplitTorus.isCentral.range_le_center
    letI : A.Normal := A.normal_of_le_center hA
    letI : MeasurableSpace (rationalPoints M ⧸ A) := borel _
    ∀ (dg : Measure (rationalPoints M ⧸ A)) [dg.IsHaarMeasure], DiscreteSeriesClass.{0,u} A hA dg := by
  intro A hA
  letI : A.Normal := A.normal_of_le_center hA
  letI : MeasurableSpace (rationalPoints M ⧸ A) := borel _
  letI : BorelSpace (rationalPoints M ⧸ A) := ⟨rfl⟩
  letI : MeasurableSpace (rationalPoints M ⧸ Subgroup.center _) := borel _
  letI : BorelSpace (rationalPoints M ⧸ Subgroup.center _) := ⟨rfl⟩
  haveI : CompactSpace (Subgroup.center (rationalPoints M) ⧸ A.subgroupOf (Subgroup.center _)) := by
    let : IsAffineHom M.X.hom := hM.isAffineHom
    exact compactSpace_center_quotient_splitComponent hM ha
  intro dg _
  have h := hσ.2 Measure.haar
  exact discreteSeriesClass A hA dg ⟨σ,hσ.1,h.1⟩
    ((centralSubgroupCoefficientLpComparison _ A hA (isClosed_range_splitComponent M a ha)
      dg Measure.haar σ σ.representation).2.mpr h)

end Center

/-- For a single parabolic and a fixed level, finitely many twist classes
arise from rigid discrete inducing data. -/
theorem finite_parabolic (X : SourceSpace F) (P : ParabolicDatum X.G)
    (d : Weighted.HeightImage X.α ≃+ Λ) (hΛ : FullLattice Λ)
    (H : CompactOpenSubgroup (rationalPoints X.G)) {I : Type*} (τ : I → TemperedOmega.{u} X)
    (hi : ∀ i, (τ i).π.IsIrreducible) (hv : ∀ i, Visible H (τ i))
    (δ : I → SmoothRep.{0,0,u} ℂ (rationalPoints P.M)) (hd : ∀ i, Discrete (δ i))
    (ho : ∀ i, Occurs (τ i) P (δ i)) (hr : ∀ i, Rigid X P (δ i)) :
    (Set.range fun i => twistClass d (τ i)).Finite := by
  obtain ⟨K,hK⟩ := uniform_level.{u} X P H
  have hM := P.hl.isConnectedReductive
  obtain ⟨T,a,ha⟩ := (splitComponentStatement F P.M hM).1
  let A := (rationalPoints.map a).range
  have hA := ha.isCentralSplitTorus.isCentral.range_le_center
  have : A.Normal := A.normal_of_le_center hA
  have : IsClosed (A : Set (rationalPoints P.M)) := isClosed_range_splitComponent P.M a ha
  let : MeasurableSpace (rationalPoints P.M ⧸ A) := borel _
  let : BorelSpace (rationalPoints P.M ⧸ A) := ⟨rfl⟩
  let dg : Measure (rationalPoints P.M ⧸ A) := Measure.haar
  have : dg.IsHaarMeasure := inferInstanceAs (Measure.haar (G := rationalPoints P.M ⧸ A)).IsHaarMeasure
  let c (i : I) := splitDiscreteClass P.M a hM ha (δ i) (hd i) dg
  let f (i : I) := Quotient.mk (MulAction.orbitRel (Parameters P.M) _) (c i)
  have hf : (Set.range f).Finite := by
    apply (rationalDiscreteSeriesOrbitFiniteness.{0,u} F P.M hM T a ha dg K.toSubgroup
      K.val.isOpen K.property).subset
    rintro _ ⟨i,rfl⟩
    exact ⟨c i,hK (τ i) (δ i) (hv i) (ho i),rfl⟩
  apply finite_by_fibers f _ hf
  intro i
  let J := {j // f j = f i}
  refine finite_orbit X P d hΛ (I := J) (fun j => τ j.val) (fun j => hi j.val) (δ i) (hd i)
    (fun j => δ j.val) (fun j => (hd j.val).1) (fun j => ho j.val) (fun j => hr j.val) ?_
  intro j
  obtain ⟨ξ,hξ⟩ := Quotient.exact j.property
  have he := congrArg Subtype.val hξ.symm
  obtain ⟨e⟩ := Quotient.exact he
  exact ⟨ξ,⟨SmoothRep.equivOfIso ((irreducibleAdmissibleProperty (k := ℂ)
    (G := rationalPoints P.M)).ι.mapIso e)⟩⟩

end Langlands.Stabilization.Local.WeightedPadic.Generation.Support
