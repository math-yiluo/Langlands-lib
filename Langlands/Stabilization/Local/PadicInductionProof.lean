import Langlands.Stabilization.Local.PadicInduction

/-! # Descending induction for the local geometric comparison -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.PadicInduction

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Weighted
open Endoscopy.Weighted.OrbitalGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F}
  {t : LocalTriplet G} {L : SourceLevi G M} {P : ComparisonDomain}

omit [CharZero F] in
private theorem supports (L : SourceLevi G M) (T : Dist M.tests) :
    (T ∈ regularGeom L → RegularInput M T) ∧ (RegularInput M T → T ∈ sourceGeom M) := by
  constructor
  · rintro ⟨R, hR, hT⟩
    let forget : L.L.regular → rationalPoints M.G := fun i => i.val.val
    refine ⟨forget '' R, hR.image forget, ?_, onSet_mono _ _ ?_ hT⟩
    · rintro _ ⟨i, _, rfl⟩
      obtain ⟨S⟩ := i.val.property
      exact ⟨S.toSemisimpleModel, S.torus⟩
    · rintro x ⟨i, hi, he⟩
      exact ⟨forget i, ⟨i, hi, rfl⟩, he⟩
  · rintro ⟨R, hR, _, hT⟩
    exact ⟨_, ⟨R, hR, fun _ h => h⟩, hT⟩

private theorem restrictRow (laws : SourceStabilityLaws.{0}) (h : ComparisonAssertion P t L) :
    RegularAssertion P t L := by
  intro C hC T hT f
  exact DFunLike.congr_fun (((laws M G).2.2 _ _).1 _ |>.mp (h C hC) T
    ((supports L T).2 hT)) f

private theorem restrictFixed (laws : SourceStabilityLaws.{0})
    (h : Fixed (ComparisonAssertion P) t L) : Fixed (RegularAssertion P) t L := by
  intro N D hD
  exact restrictRow laws (h D hD)

private theorem restrictProper (laws : SourceStabilityLaws.{0})
    (h : Proper (ComparisonAssertion P) G) : Proper (RegularAssertion P) G := by
  intro N D hD s R B
  exact restrictRow laws (h D hD s B)

private theorem restrictStrong (laws : SourceStabilityLaws.{0}) (h : RegularAssertion P t L)
    (C : ComparisonInputs t L) (hC : P C) : EndoscopicWeightedIdentityRegular C := by
  apply (((laws M G).2.2 _ _).1 _).mpr
  intro T hT
  exact LinearMap.ext (h C hC T ((supports L T).1 hT))

private theorem finiteAbove (charts : ChartsAbove L) (I : InvariantInputs L) :
    {S : Set (rationalPoints G.G) | Set.range L.L.chart.j ⊆ S ∧
      ∃ (N : SourceSpace F) (D : SourceLevi G N), Set.range D.L.chart.j = S}.Finite := by
  let images := fun i => Set.range (I.levis i).upper.L.chart.j
  apply (((Set.finite_range images).insert Set.univ).insert (Set.range L.L.chart.j)).subset
  rintro _ ⟨h, N, D, rfl⟩
  rcases h.eq_or_ssubset with e | hD
  · exact Or.inl e.symm
  refine Or.inr ?_
  rcases charts D hD with e | ⟨Y, e⟩
  · exact Or.inl e
  obtain ⟨i, hi, _⟩ := I.complete Y
  exact Or.inr ⟨i, hi.trans e⟩

/-- A maximal failing image works even when different charts have identical images. -/
private theorem descend (passage : SingularPassage P) (prior : Earlier (ComparisonAssertion P) t)
    (charts : ChartsAbove L) (I : InvariantInputs L)
    (U : Set (rationalPoints G.G) → Prop) (above : ∀ S, U S → Set.range L.L.chart.j ⊆ S)
    (up : ∀ S T, U S → S ⊂ T → U T)
    (step : ∀ {N : SourceSpace F} (D : SourceLevi G N), U (Set.range D.L.chart.j) →
      Fixed (ComparisonAssertion P) t D → ∀ C : ComparisonInputs t D,
        P C → EndoscopicWeightedIdentityRegular C)
    {N : SourceSpace F} (D : SourceLevi G N) (hD : U (Set.range D.L.chart.j)) :
    ComparisonAssertion P t D := by
  classical
  let bad : Set (Set (rationalPoints G.G)) := {S | U S ∧ ∃ (B : SourceSpace F)
    (A : SourceLevi G B), Set.range A.L.chart.j = S ∧ ¬ ComparisonAssertion P t A}
  have hf : bad.Finite := by
    apply (finiteAbove charts I).subset
    rintro S ⟨h, B, A, e, _⟩
    exact ⟨above S h, B, A, e⟩
  by_contra fail
  obtain ⟨S, ⟨hs, B, A, e, ha⟩, hmax⟩ :=
    hf.exists_maximal ⟨_, hD, N, D, rfl, fail⟩
  subst S
  have larger : Fixed (ComparisonAssertion P) t A := by
    intro Y E hE
    by_contra he
    exact hE.2 (hmax (show Set.range E.L.chart.j ∈ bad from
      ⟨up _ _ hs hE, Y, E, rfl, he⟩) hE.1)
  apply ha
  intro C hC
  exact passage C hC ⟨prior, larger⟩ (step A hs larger C hC)

theorem padicInduction : Statement := by
  constructor
  · intro fibres P laws dev F _ _ _ _ _ G M t L C hC ih
    obtain ⟨exp, D, develop⟩ := dev C hC ih
    intro reg
    exact ((fibres (F := F)).2 t L laws |>.2.1 C D).2 P ih exp reg develop
  intro laws P F _ _ _ _ _ G M t L
  refine ⟨supports L, restrictProper laws, restrictFixed laws, ?_⟩
  intro passage prior charts I
  constructor
  · intro regular N D hD
    exact descend passage prior charts I (fun S => Set.range L.L.chart.j ⊂ S)
      (fun _ h => h.1) (fun _ _ h e => h.trans e)
      (fun A hA _ => restrictStrong laws (regular A hA)) D hD
  · intro proper steps N D hD
    exact descend passage prior charts I (fun S => Set.range L.L.chart.j ⊆ S)
      (fun _ h => h) (fun _ _ h e => h.trans e.1)
      (fun A hA larger => steps A hA (restrictProper laws proper)
        (restrictFixed laws larger)) D hD

end Langlands.Stabilization.Local.PadicInduction
