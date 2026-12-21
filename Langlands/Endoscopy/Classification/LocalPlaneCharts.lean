import Langlands.Endoscopy.Classification.LocalPlaneCuts

/-! # Constructing the GL comparison from ordinary standard charts -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.Classification.PadicPlane
open Parameter Packet Index PacketTable.AubertFamily Langlands.Weil.Local
open Aubert.ActualCutComplex BaseChange TwistedAubert
open scoped PadicField.CanonicalLocalField
universe u v w i g r o a
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    {B : PacketTable.{u,v,w,i,g,max (u+1) r,o} (W := localWeilGroup F) none}
    {x : Key (W := localWeilGroup F) none}

/-- Two realizations of the pinned ordinary GL group for a swapped pair. -/
structure Charts (D : B.Transfers.{u,v,w,i,g,max (u+1) r,o,a}) (s : B.Swap x) where
  source : GeneralLinear x.G.degree F.Carrier ≃ₜ* (D.gl s.original).glGroup.X
  target : GeneralLinear x.G.degree F.Carrier ≃ₜ* (D.gl x).glGroup.X
  oldTwist : ∀ g, source (Shimura.KottwitzDual.twist x.G.degree F.Carrier g) =
    (D.gl s.original).twist (source g)
  newTwist : ∀ g, target (Shimura.KottwitzDual.twist x.G.degree F.Carrier g) =
    (D.gl x).twist (target g)

namespace Charts
variable {F} {D : B.Transfers.{u,v,w,i,g,max (u+1) r,o,a}} {s : B.Swap x}
    (Q : Charts F D s)

abbrev input :=
  SmoothRep.pullback Q.source ((D.gl s.original).glGroup.model (D.gl s.original).rep)

abbrev output := SmoothRep.pullback Q.target ((D.gl x).glGroup.model (D.gl x).rep)

theorem irreducible : Q.input.IsIrreducible :=
  (isIrreducible_comp_continuousMulEquiv_iff _ Q.source).mpr
    (D.gl s.original).rep.val.exists_eq.choose_spec.choose

private theorem twist (g : GeneralLinear x.G.degree F.Carrier) :
    glTwistContinuous (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) x.G.degree
      (one_mul _) continuous_id g = Shimura.KottwitzDual.twist x.G.degree F.Carrier g :=
  glTwist_one _ _

def complex : GLComplex.{u,max (u+1) r} F.canonicalTopologicalData x.G.degree :=
  GLComplex.pinned.{u,u,max (u+1) r} F.canonicalTopologicalData
    (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) (one_mul _) x.G.degree continuous_id
    Q.input (SmoothRep.hasFiniteLength_of_isIrreducible Q.irreducible)
    (D.gl s.original).extension (by
      intro g v
      change (D.gl s.original).extension
        (((D.gl s.original).glGroup.model (D.gl s.original).rep).representation (Q.source g) v) =
        ((D.gl s.original).glGroup.model (D.gl s.original).rep).representation
          (Q.source (glTwistContinuous (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) x.G.degree
            (one_mul _) continuous_id g)) ((D.gl s.original).extension v)
      rw [twist, Q.oldTwist]
      exact (D.gl s.original).intertwines (Q.source g) v)

theorem complex_pinned (g : GeneralLinear x.G.degree F.Carrier) :
    Q.complex.θ g = Shimura.KottwitzDual.twist x.G.degree F.Carrier g := twist g

def comparison (hn : 0 < x.G.degree) :
    PacketTable.GLComparison.{u,v,w,i,g,max (u+1) r,o,a,u,max (u+1) r}
      D s F.canonicalTopologicalData where
  X := Q.complex
  shape := (Q.complex.exists_support hn Q.irreducible).choose
  supported := (Q.complex.exists_support hn Q.irreducible).choose_spec
  source := Q.source
  target := Q.target
  oldTwist g := by rw [Q.complex_pinned, Q.oldTwist]
  newTwist g := by rw [Q.complex_pinned, Q.newTwist]
  input := Representation.Equiv.refl _
  operator _ := rfl

/-- The normalized source and target in the given charts, with the target
occurring in normalized induction of the source Jacquet module. -/
structure Plane : Prop where
  source : ∀ z, (D.gl s.original).extension z = z
  target : ∀ z, (D.gl x).extension z = z
  distinct : ¬ Nonempty (Q.input ≅ Q.output)
  occurs :
    let C := shape (n := x.G.degree) Finset.univ
    let H := F.canonicalTopologicalData
    SmoothRep.IsSubquotient Q.output ((H.normalizedParabolicInductionFunctor C).obj
      ((H.normalizedJacquetFunctor C).obj Q.input))

theorem standard (hn : 0 < x.G.degree) (h : Q.Plane) : Standard (Q.comparison hn) :=
  ⟨Q.complex_pinned, h.source, h.target, h.distinct, h.occurs⟩

end Charts

set_option maxHeartbeats 1100000 in
theorem charts_application {F : PadicField.{u} p}
    (L : LocalSystem.{u,v,w,i,g,max (u+1) r,o,a} (localWeilGroup F))
    (M : (L.table none).OrdinaryCatalog) (P : Data F M)
    (endpoint : ∀ H, (L.table none).index H = splitEven 0 →
      Nonempty (((L.table none).Y.group H).X ≃* (Fin 0 → F.Carrier) ≃ₗ[F.Carrier] (Fin 0 → F.Carrier)))
    (C : Comparisons (localWeilGroup F)) (hb : (L.row.claims C).Below (oddSO 1))
    (hearly : L.row.Early C (oddSO 1)) (ho : L.OrdinaryPlane M) (he : Endpoint P.operators) :
    let x : Key (W := localWeilGroup F) none := (oddSO 1).key (plane _ true)
    let D := L.transfer none
    let U := family P
    let c : x.G.CoTempered x.ψ := arthur_coTempered _
    let X := U.source x le_rfl c
    ∀ Q : Charts F D X.swap,
      let Z := Q.comparison (show 0 < 2 by decide)
      Q.Plane → InducedPacket P.operators X →
      U.PrincipalTranspose D x le_rfl c Z.cuts →
      U.EndoscopicTranspose D x le_rfl c (ordinary_closed L M) →
      L.row.Character x.G x.ψ ∧ L.PointCharacter x.G x.ψ ∧
      L.ArthurTrace ∧ ((L.table none).packet x).MultiplicityFree ∧
      X.Prescribed U.J ∧ ∀ f, (D.L x).extendedTheta f = -Z.cuts f := by
  intro x D U c X Q Z hQ
  exact cuts_application L M P endpoint C hb hearly ho he Z (Q.standard _ hQ)

end Langlands.Endoscopy.Classification.PadicPlane
