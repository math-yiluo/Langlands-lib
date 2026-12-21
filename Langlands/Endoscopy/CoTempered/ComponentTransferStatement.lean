import Langlands.Endoscopy.CoTempered.ComponentExponents

/-! # Exponent implications on a full group with an open index-two subgroup -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Aubert.General.RepresentedParabolic

universe u v

section Data
variable {F E G : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [TopologicalSpace E] [Algebra F E]
  [Group G] [TopologicalSpace G] {H : Subgroup G} {C : ClassicalParabolics E G}

/-- The rational charts concern the intersections with the open subgroup. -/
structure ClassicalParabolics.ComponentSystem.Charts (S : C.ComponentSystem H)
    (D : CoTempered.RationalRealization F H) where
  cut : ∀ (P : Subgroup G) (hP : Maximal (fun Q => Q ∈ C.parabolic ∧ Q ≠ ⊤) P),
    (S.component P hP).inside.CutData D

/-- Every full maximal proper parabolic has a full maximal proper partner
realizing the associated standard type and GL coordinates on the subgroup. -/
def ClassicalParabolics.ComponentSystem.Charts.Opposition {S : C.ComponentSystem H}
    {D : CoTempered.RationalRealization F H} (R : S.Charts D) : Prop :=
  ∀ (P : Subgroup G) (hP : Maximal (fun Q => Q ∈ C.parabolic ∧ Q ≠ ⊤) P),
    ∃ (Q : Subgroup G) (hQ : Maximal (fun Z => Z ∈ C.parabolic ∧ Z ≠ ⊤) Q)
      (B : (S.component Q hQ).inside.CutData D), (R.cut P hP).Opposed B

/-- The temperedness input on restriction, tested on every simple subquotient. -/
def RationalRealization.TemperedRestriction (D : RationalRealization F H)
    (π : SmoothRep.{0,u,v} ℂ G) : Prop :=
  letI : T2Space F := BruhatTits.localField_t2Space F
  ∀ X : SmoothRep.{0,u,v} ℂ H, X.IsIrreducible →
    SmoothRep.IsSubquotient X (SmoothRep.restrictSubgroup H π) →
      IsNormalizedExponentTempered D.chart.reductive (D.rep X)

/-- The direction of compatibility with restriction needed for an Aubert pair.
Every irreducible constituent on the source side has its rational Aubert dual
among the constituents on the target side. -/
def RationalRealization.AubertRestriction (D : RationalRealization F H)
    (π π' : SmoothRep.{0,u,max (u+1) v} ℂ G) : Prop :=
  ∀ X : SmoothRep.{0,u,max (u+1) v} ℂ H, X.IsIrreducible →
    SmoothRep.IsSubquotient X (SmoothRep.restrictSubgroup H π) →
      ∃ Y : SmoothRep.{0,u,max (u+1) v} ℂ H, Y.IsIrreducible ∧
        SmoothRep.IsSubquotient Y (SmoothRep.restrictSubgroup H π') ∧ D.IsAubertDual X Y

end Data

/-- The two full-group exponent comparisons from the corresponding connected
restriction inputs. Only the reflection implication requires opposition. -/
def ComponentTransferStatement : Prop :=
  ∀ {F E G : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [tE : TopologicalSpace E] [Algebra F E]
    [FiniteDimensional F E] [IsModuleTopology F E] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {H : Subgroup G} {C : ClassicalParabolics E G} (S : C.ComponentSystem H)
    (D : RationalRealization F H) (R : S.Charts D) (T : LocalFieldData E), T.topology = tE →
    (∀ π : SmoothRep.{0,u,max (u+1) v} ℂ G, π.IsIrreducible → D.TemperedRestriction π →
      C.CasselmanNonnegative T π) ∧
    (R.Opposition → ∀ π π' : SmoothRep.{0,u,max (u+1) v} ℂ G,
      π.IsIrreducible → π.IsAdmissible → π'.IsIrreducible → π'.IsAdmissible →
      D.AubertRestriction π π' → C.AubertExponentReflection T π π')

end Langlands.Endoscopy.CoTempered
