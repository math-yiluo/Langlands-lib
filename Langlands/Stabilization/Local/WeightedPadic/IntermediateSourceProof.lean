import Langlands.Stabilization.Local.WeightedPadic.IntermediateSource
import Langlands.Stabilization.Local.WeightedPadic.SourceChartNormalizationProof
import Langlands.Endoscopy.SimultaneousTransfer.LeviSeparationReduction
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProper
import Langlands.Endoscopy.SimultaneousTransfer.WeightedIntegrable
import Langlands.Endoscopy.Classification.AubertMeasures
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof
import Langlands.Representation.Plancherel.RationalTwistStabilizer
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SchwartzCharacterSymmetry

/-! # Choosing measures on a twisted Levi inserted in a tower -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.Classification.PrincipalCuts
open Langlands.AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open private SourceChartNormalization.normalize SourceChartNormalization.Compatible
  SourceChartNormalization.PreservesAt from
  Langlands.Stabilization.Local.WeightedPadic.SourceChartNormalizationProof

universe u
namespace IntermediateSource
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine H.X.left]
  {α : G ≅ G} {β : H ≅ H}

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem represents (L : LeviCoordinates α β) (p : L.regular)
    (m : RegularModel β p.val.val) :
    (endomorphismFixedSubgroup (adjointAt α (L.ambient p).val).hom).IsRepresentedBy
      (m.i ≫ L.levi ≫ L.incl) := by
  let j := L.levi ≫ L.incl
  have : Mono j.hom.hom := L.leviClosed.mono_overHom
  have : Mono m.i.hom.hom := m.represents.1
  refine ⟨by rw [Grp.comp_hom_hom]; exact mono_comp m.i.hom.hom j.hom.hom, ?_⟩
  ext V x
  have iff (y : V ⟶ H.X) :
      y ≫ j.hom.hom ∈ (endomorphismFixedSubgroup (adjointAt α (L.ambient p).val).hom).carrier V ↔
      y ∈ (endomorphismFixedSubgroup (adjointAt β p.val.val).hom).carrier V := by
    rw [mem_endomorphismFixedSubgroup, mem_endomorphismFixedSubgroup,
      Category.assoc, ← Grp.comp_hom_hom]
    change y ≫ ((L.levi ≫ L.incl) ≫ (adjointAt α (L.chart.j p.val.val)).hom).hom.hom = _ ↔ _
    rw [← L.leviSquare, Grp.comp_hom_hom, ← Category.assoc]
    exact (cancel_mono j.hom.hom)
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [Grp.comp_hom_hom, ← Category.assoc]
    apply (iff _).mpr
    rw [← m.represents.2]
    exact SubgroupFunctor.mem_range.mpr ⟨a, rfl⟩
  · intro hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp (L.fixed_le_levi p.val.val p.property V hx)
    have hy := (iff y).mp hx
    rw [← m.represents.2] at hy
    obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp hy
    exact SubgroupFunctor.mem_range.mpr ⟨a, by rw [Grp.comp_hom_hom, Category.assoc]⟩

private theorem mapEquiv {A B : Type u} [Group A] [Group B] [TopologicalSpace A]
    [TopologicalSpace B] (i : A →ₜ* B) (hi : IsEmbedding i) (S : Subgroup A) (T : Subgroup B)
    (h : S.map i.toMonoidHom = T) : ∃ e : S ≃ₜ* T, ∀ a, (e a).val = i a.val := by
  subst T
  let e := S.equivMapOfInjective i.toMonoidHom hi.injective
  refine ⟨{ e with continuous_toFun := (i.continuous.comp continuous_subtype_val).subtype_mk _
                   continuous_invFun := ?_ }, fun _ => rfl⟩
  apply IsEmbedding.subtypeVal.continuous_iff.mpr
  apply hi.continuous_iff.mpr
  convert continuous_subtype_val (p := fun x => x ∈ S.map i.toMonoidHom) using 1
  funext x
  exact congrArg Subtype.val (e.apply_symm_apply x)

private theorem neutralEquiv (L : LeviCoordinates α β) (p : L.regular)
    (m : RegularModel β p.val.val) (n : RegularModel α (L.ambient p).val) :
    ∃ e : neutralPoints m.i ≃ₜ* neutralPoints n.i, ∀ a, (e a).val = L.chart.i a.val := by
  have he : IsEmbedding L.chart.i := by
    have : IsClosedImmersion (L.levi ≫ L.incl).hom.hom.left := L.leviClosed
    rw [show (L.chart.i : rationalPoints H → rationalPoints G) =
      rationalPoints.map (L.levi ≫ L.incl) from funext L.points]
    exact (isClosedEmbedding_rationalPointMap F (L.levi ≫ L.incl).hom.hom).isEmbedding
  apply mapEquiv L.chart.i he
  rw [← neutralPoints_eq_of_isRepresentedBy (represents L p m) n.represents]
  have hi (m) : L.chart.i.toMonoidHom m = rationalPoints.map (L.levi ≫ L.incl) m := L.points m
  ext x
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    refine ⟨a, ?_⟩
    rw [hi]
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  · rintro ⟨a, rfl⟩
    refine ⟨_, ⟨a, rfl⟩, ?_⟩
    rw [hi]
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

/-- Whether the indicated homomorphism transports one subgroup measure to the other. -/
private def Carries {A B : Type u} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    [MeasurableSpace A] [MeasurableSpace B] (i : A →ₜ* B) {S : Subgroup A} {T : Subgroup B}
    (dh : Measure S) (ν : Measure T) : Prop :=
  ∃ e : S ≃ₜ* T, (∀ a, (e a).val = i a.val) ∧ MeasurePreserving e dh ν

variable {X N : SourceSpace F} (P : SourceLevi X N) (L : LeviCoordinates X.α α)
  (Q : LeviCoordinates α N.α)

private theorem direct (p : Q.regular) (y : Regular α) (hy : y ∈ L.regular)
    (he : Q.ambient p = y) (h : L.Nested Q P.L) : Carries P.L.chart.i
    (N.D.neutral p.val).dh (X.D.neutral (L.ambient ⟨y, hy⟩)).dh := by
  subst y
  have hp : p.val ∈ P.L.regular := by
    change Nonempty (RegularModel X.α (P.L.chart.j p.val.val))
    rw [h.point]
    exact hy
  have eq : L.ambient ⟨_, hy⟩ = P.L.ambient ⟨p.val, hp⟩ := Subtype.ext (h.point _).symm
  let R (x : Regular X.α) := Carries P.L.chart.i (N.D.neutral p.val).dh (X.D.neutral x).dh
  exact (show R (L.ambient ⟨_, hy⟩) from eq.symm ▸ (show R _ from P.measures.common ⟨p.val, hp⟩))

private theorem points (h : L.Nested Q P.L) (n : rationalPoints N.G) :
    P.L.chart.i n = L.chart.i (Q.chart.i n) := by
  rw [P.L.points, h.inclusion, L.points, Q.points]
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- Priority goes to the ambient measure. The direct restriction resolves the overlap. -/
private theorem chooseAt (h : L.Nested Q P.L) (y : Regular α) (m : RegularModel α y.val) :
    ∃ dh : Measure (neutralPoints m.i), dh.IsHaarMeasure ∧
      (∀ hy : y ∈ L.regular, Carries L.chart.i dh (X.D.neutral (L.ambient ⟨_, hy⟩)).dh) ∧
      ∀ p : Q.regular, Q.ambient p = y → Carries Q.chart.i (N.D.neutral p.val).dh dh := by
  classical
  by_cases hy : y ∈ L.regular
  · let z := L.ambient ⟨y, hy⟩
    obtain ⟨e, he⟩ := neutralEquiv L ⟨y, hy⟩ m (X.D.model z)
    let ν := (X.D.neutral z).dh
    refine ⟨ν.map e.symm, e.symm.isHaarMeasure_map ν, fun _ => ⟨e, he, ?_⟩, ?_⟩
    · refine ⟨e.continuous.measurable, ?_⟩
      rw [Measure.map_map (show Measurable e from e.continuous.measurable)
          (show Measurable e.symm from e.symm.continuous.measurable),
        show e ∘ e.symm = id from funext e.apply_symm_apply, Measure.map_id]
    · intro p hp
      obtain ⟨f, hf, hμ⟩ := direct P L Q p y hy hp h
      have hν : MeasurePreserving e.symm ν (ν.map e.symm) := ⟨e.symm.continuous.measurable, rfl⟩
      refine ⟨f.trans e.symm, ?_, hν.comp hμ⟩
      intro a
      apply L.chart.inj
      change L.chart.i (e.symm (f a)).val = _
      rw [← he, e.apply_symm_apply, hf, points P L Q h]
  by_cases hp : ∃ p : Q.regular, Q.ambient p = y
  · obtain ⟨p, rfl⟩ := hp
    obtain ⟨f, hf⟩ := neutralEquiv Q p (N.D.model p.val) m
    refine ⟨(N.D.neutral p.val).dh.map f, f.isHaarMeasure_map _, fun h' => (hy h').elim, ?_⟩
    intro q hq
    have eq : q = p := Subtype.ext (Subtype.ext (Q.j_injective (congrArg Subtype.val hq)))
    subst q
    exact ⟨f, hf, f.continuous.measurable, rfl⟩
  · let : LocallyCompactSpace (neutralPoints m.i) := (OrbitalMeasures.neutral_closed y m).locallyCompactSpace
    exact ⟨Measure.haar, inferInstance, fun h' => (hy h').elim, fun p h' => (hp ⟨p, h'⟩).elim⟩

open Aubert.General in
omit [IsAffineHom G.X.hom] in
private theorem rightHaar (hG : IsConnectedReductive G) :
    (Measure.haar (G := rationalPoints G)).IsMulRightInvariant := by
  let := hG.smooth
  let : NonarchimedeanGroup (rationalPoints G) := Plancherel.rationalPoints_nonarchimedeanGroup G
  exact HarishChandraSchwartz.isMulRightInvariant_of_modularCharacter_eq_one _
    (RationalPointFamily.rationalReductiveUnimodularity F G hG standardCocharacter)

end IntermediateSource

open IntermediateSource in
/-- Insert a measured intermediate source without changing either endpoint. -/
theorem intermediateSource : IntermediateSourceStatement.{u} := by
  intro F _ _ _ _ _ X N P G _ _ _ β L Q h
  let model (y : Regular β) := y.property.some
  choose dh hdh hL hQ using fun y => chooseAt P L Q h y (model y)
  have := rightHaar Q.reductive
  let A := OrbitalMeasures.ofHaar Measure.haar model dh
  let D : Source β := {
    reductive := Q.reductive
    finiteOrder := L.leviOrder
    ω := X.D.ω.comp L.chart.i.toMonoidHom
    continuous := X.D.continuous.comp L.chart.i.continuous
    dg := Measure.haar
    model := model
    le := fun y => neutral_le y (model y)
    neutral := A.neutral
    full := A.full
    components := A.components }
  have d := D.convergence semisimpleOrbitProper weightedIntegrable
  let Y : SourceSpace F := { G := G, α := β, D := D, d := d }
  refine ⟨D, d, SourceChartNormalization.normalize X Y L ⟨rfl, ?_⟩,
    SourceChartNormalization.normalize Y N Q ⟨?_, ?_⟩⟩
  · intro p
    exact hL p.val p.property
  · rw [P.measures.character]
    exact MonoidHom.ext fun n => congrArg X.D.ω (points P L Q h n)
  · intro p
    exact hQ (Q.ambient p) p rfl

end Langlands.Stabilization.Local.WeightedPadic
