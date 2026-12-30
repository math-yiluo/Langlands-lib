import Langlands.Endoscopy.Weighted.MeasuredRoots

/-! # The projected orbital integral in unit evaluation and parabolic descent -/

noncomputable section
open Classical Module Filter Topology MeasureTheory Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer
namespace Langlands.Endoscopy.Weighted
open GMFamily GMFamily.RootRestriction BasisRestriction Unramified LogGerm LeviRootRow

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace UnitVolume.haar

universe t v w s m y z
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {I : Type} [Fintype I] {S : Finset (I → ℤ)}
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι] [SemilatticeSup ι] [OrderBot ι]
  {V : LeviSpaces ι E} {L H : ι} {T : LeviRootRow V H}
  {A A' : Tests.{t,v}}

namespace LeviRootRow.HeightOrbit
variable {G X : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {B : TwistedSpace G X} {U : TwistedUnit B}
  {dg : Measure G} [dg.IsHaarMeasure] {Z : Subgroup G} {M : OrbitMeasure dg Z}
  (O : T.HeightOrbit L F I U M) (R : segment L H)

def intermediate : ↥(leviSpaces T.R (V.flat L)) :=
  ⟨V.flat R.val, (mem_leviSpaces_iff T.root O.start _).mpr
    ⟨V.antitone (mem_segment.mp R.prop).1,
      ((mem_leviSpaces_iff T.root T.levi _).mp (T.mem.mpr (mem_segment.mp R.prop).2)).2⟩⟩

/-- The ordinary projected weight as a function on the common quotient. -/
def quotientWeight : LeftQuotient Z → ℂ :=
  descend Z (fun g => twistedWeight T.R (V.flat R.val) (O.projected (O.intermediate R) g))
    (O.invariant (O.intermediate R))

variable (W : Measure G → (X → ℂ) →ₗ[ℂ] Form A)

/-- The ambient measure and twisted compact open are those of the height orbit. -/
def ambientForm : Ordinary A where
  G := G
  X := X
  space := B
  measure := ⟨U.K, U.isOpen, U.isCompact, dg, inferInstance, O.mass⟩
  point := U.origin
  normalizes := U.map_ad
  J := W

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (a : Torus F I)

def unitOrbit : UnitOrbit (O.ambientForm W) where
  sc := (inferInstance : SecondCountableTopology G)
  t2 := (inferInstance : T2Space G)
  lc := (inferInstance : LocallyCompactSpace G)
  p := O.p a
  Z := Z
  fixes := O.hp a
  m := M
  ω := O.ω
  unramified := O.unramified
  scale := (twistedDiscriminantFactor F (O.σ a) : ℂ)

omit [Fintype I] in
theorem density_eq :
    (O.unitOrbit W a).density (O.quotientWeight R) =
      twistedIntegrand B (O.p a) Z (O.hp a) O.ω O.hω (U.test B)
        (fun g => twistedWeight T.R (V.flat R.val) (O.projected (O.intermediate R) g))
        (O.invariant (O.intermediate R)) := by
  have hω : Z ≤ O.ω.ker := fun g hg => O.hω ⟨g, hg⟩
  change (fun q => weightedOrbit B (O.p a) (O.hp a) O.ω (U.test B) q * O.quotientWeight R q) = _
  funext q
  induction q using Quotient.inductionOn with
  | h g =>
    simp only [weightedOrbit, dite_eq_left hω, quotientWeight, twistedIntegrand, descend_mk]
    rw [mul_comm (O.ω g : ℂ)]
    rfl

/-- A full equisingular test formula at a translated point, with the
intermediate ordinary form expressed in the original Haar coordinates. -/
structure ProjectedRow (J : Ordinary A) (η : OrbitalGerm.Dist A) where
  test : Measure G → (X → ℂ) →ₗ[ℂ] Form A
  common : J = O.ambientForm test
  represents : (O.unitOrbit test a).Represents (O.quotientWeight R) η

variable {O R a} {J : Ordinary A} {η : OrbitalGerm.Dist A}
  (D : O.ProjectedRow R a J η)

omit [Fintype I] in
include D in
theorem ProjectedRow.ordinaryAt : O.OrdinaryAt (V.flat R.val) a (J.r η) := by
  refine ⟨O.projected (O.intermediate R), O.projects (O.intermediate R),
    O.invariant (O.intermediate R), ?_⟩
  rw [D.common]
  refine (orbitUnit _ _ _ _ _ D.represents).trans ?_
  change (twistedDiscriminantFactor F (O.σ a) : ℂ) *
    (∫ q, (O.unitOrbit D.test a).density (O.quotientWeight R) q ∂M.ν) = _
  rw [O.density_eq]
  rfl

omit [Fintype I] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [dg.IsHaarMeasure] in
/-- The parabolic heights above a lower endpoint give the same full
weight if they project from the initial heights on representatives. -/
theorem full_eq {B' : ι} (Y : FaceHeights V B' H R.val (LeftQuotient Z))
    (roots : Y.Φ = T.R)
    (proj : ∀ q, ∃ g, Quotient.mk _ g = q ∧ HeightsUnder T.R T.R (V.flat R.val) (V.flat L)
      (Y.big q) (O.height g)) :
    Y.full = O.quotientWeight R := by
  funext q
  obtain ⟨g, rfl, hg⟩ := proj q
  have hp := Y.positive (Quotient.mk _ g)
  rw [roots] at hp
  rw [FaceHeights.full, roots]
  exact projectedInvariance E _ _ T.root O.start (O.intermediate R) _ _ _ _
    (O.positive g) (O.positive g) (O.projects _ g).1 hp (O.projects _ g).2
    hg ⟨0, fun _ _ => (zero_add _).symm⟩

namespace ProjectedRow
variable {B' : ι} {K : ι → Ordinary A'} {δ : OrbitalGerm.Dist A'}

/-- The same upper test formula, supplemented by the lower face data.
Only nonzero relative determinants require lower orbital formulas. -/
def Faces (B' : ι) (K : ι → Ordinary A') (δ : OrbitalGerm.Dist A') : Prop :=
  ∃ Y : FaceHeights V B' H R.val (LeftQuotient Z),
    Y.full = O.quotientWeight R ∧ ∀ i, V.dFrom B' H R.val i ≠ 0 →
      Integrable ((O.unitOrbit D.test a).density (Y.face i)) M.ν ∧
      ∃ (N : UnitOrbit (K i)) (w : LeftQuotient N.Z → ℂ),
        (O.unitOrbit D.test a).IsFace (Y.face i) N w ∧ N.Represents w δ

theorem pair (h : D.Faces B' K δ) : (η, δ) ∈ orbitRows V B' H R.val J K := by
  obtain ⟨Y, he, hf⟩ := h
  rw [D.common]
  refine ⟨O.unitOrbit D.test a, Y, ?_, hf⟩
  exact (congrArg (fun w : LeftQuotient Z → ℂ =>
    (O.unitOrbit D.test a).Represents w η) he).mpr D.represents

end ProjectedRow
end LeviRootRow.HeightOrbit
end Langlands.Endoscopy.Weighted
