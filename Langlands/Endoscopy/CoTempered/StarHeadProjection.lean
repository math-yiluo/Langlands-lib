import Langlands.Endoscopy.CoTempered.StarHeadRestriction
import Langlands.Endoscopy.CoTempered.StarPairEndpoint

/-! # The positive endpoint of a segment head in a presentation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
open HaarModulus MixedProductTensor
universe t v k i g r o u

/-- On the tested subgroups the residual coordinate is trivial, and the
presentation acts as the GL model in radical and Levi coordinates. The ratio
of the two parabolic half characters is the Jacquet character of the GL cut. -/
def TableLevi.HeadCoordinates {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K} {H H' : B.C.G}
    {E : Type u} [Field E] [TopologicalSpace E] {m n : ℕ}
    [LocallyCompactSpace (GeneralLinear n E)] [NonarchimedeanGroup (GeneralLinear n E)]
    (L : TableLevi B E H H' m) (ρ : SmoothRep.{0,u,r} ℂ (GeneralLinear m E))
    {M N : Type g} [Group M] [TopologicalSpace M] [Group N] [TopologicalSpace N]
    (A : ParabolicModel (B.Y.group H).X (M × N))
    {Y : Type r} [AddCommGroup Y] [Module ℂ Y] (θ : Representation ℂ M Y)
    (S : SmoothRep.{0,u,r} ℂ (GeneralLinear n E))
    (C : ∀ (_U D : Subgroup (GeneralLinear n E)), Rep.{r} ℂ D → Prop) : Prop :=
  letI := LocalGroup.isNonarchimedean (B.Y.group H)
  let κ := closedInverseHalfCharacter L.U L.closed L.M L.decomp.levi_le_normalizer
  let j := fun z : GeneralLinear m E => L.equiv.symm (z,1)
  ∃ (hu : L.U ≤ A.P) (hm : ∀ z, (j z).val ∈ A.P)
    (U D : Subgroup (GeneralLinear n E)) (hc : IsClosed (U : Set (GeneralLinear n E)))
    (hn : D ≤ Subgroup.normalizer (U : Set (GeneralLinear n E)))
    (i : L.U → U) (a : GeneralLinear m E → D) (e : Y ≃ₗ[ℂ] S)
    (l : ℕ) (R : SmoothRep.{0,u,r} ℂ (GeneralLinear l E))
    (f : D →* GeneralLinear m E × GeneralLinear l E),
    Nontrivial R ∧ C U D (Rep.of ((external ρ.representation R.representation).comp f)) ∧
    (∀ z, f (a z) = (z,1)) ∧
    (∀ w : L.U, (A.project ⟨w,hu w.property⟩).2 = 1) ∧
    (∀ z, (A.project ⟨j z,hm z⟩).2 = 1) ∧
    (∀ w : L.U, A.half.toMonoidHom ⟨w,hu w.property⟩ = 1) ∧
    (∀ z, κ (j z) * A.half.toMonoidHom ⟨j z,hm z⟩ = closedInverseHalfCharacter U hc D hn (a z)) ∧
    (∀ (w : L.U) y, e (θ (A.project ⟨w,hu w.property⟩).1 y) = S.representation (i w) (e y)) ∧
    (∀ z y, e (θ (A.project ⟨j z,hm z⟩).1 y) = S.representation (a z) (e y))

/-- A GL head with compatible coordinates supplies the nonzero projection
used on the packet at multiplicity two. -/
def StarHeadProjectionStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max u r,o} K} {H H' : B.C.G}
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData),
    letI := T.topology
    ∀ {m n : ℕ} (L : TableLevi B F.Carrier H H' m)
      (ρ : SmoothRep.{0,u,max u r} ℂ (GeneralLinear m F.Carrier))
      {M N : Type g} [Group M] [TopologicalSpace M] [Group N] [TopologicalSpace N]
      (A : ParabolicModel (B.Y.group H).X (M × N))
      {Y : Type (max u r)} [AddCommGroup Y] [Module ℂ Y] (θ : Representation ℂ M Y)
      (S : SmoothRep.{0,u,max u r} ℂ (GeneralLinear n F.Carrier))
      (X : StarLinearSegment.Head.{u,r} T S m),
    letI := T.generalLinearLocallyCompactSpace n
    letI := T.generalLinearNonarchimedean n
    Nontrivial ρ → L.HeadCoordinates ρ A θ S X.Action → L.LinearProjection ρ A θ

end Langlands.Endoscopy.CoTempered
