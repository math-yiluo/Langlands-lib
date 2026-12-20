import Langlands.Endoscopy.CoTempered.AubertPairs
import Langlands.Endoscopy.CoTempered.LocalHalvingProof
import Langlands.Endoscopy.CoTempered.LocalAubertComparisonProof

/-! # From matched Aubert inclusions to comparison on packet summands -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open CategoryTheory Langlands.Endoscopy.Classification Langlands.Endoscopy.Packet

universe g r h u v w i o a

/-- Transport intertwiners by restriction, duality and the two identifications.
The square for each inclusion also controls its composite with the operator. -/
theorem AubertModel.Matched.transport {G : Type g} [Group G]
    {V : Type r} [AddCommGroup V] [Module ℂ V] {U : Type r} [AddCommGroup U] [Module ℂ U]
    {ρ : Representation ℂ G V} {A : ρ.IntertwiningMap ρ}
    {σ : Representation ℂ G U} {R : σ.IntertwiningMap σ}
    {M : AubertModel.{g,r,h} ρ A σ R} {P : TwoSummands ρ} {Q : TwoSummands σ}
    (m : M.Matched P Q) : Nonempty (AubertTransport Q P R M.B) := by
  let res (j : Bool) (f : (Q.part j).toRepresentation.IntertwiningMap σ) :=
    restrictHom M.Q M.restrict (m.temperedSmooth j) (m.temperedMem j)
      M.temperedSmooth M.temperedMem f
  let inc (j : Bool) := restrictHom M.Q M.restrict (m.smooth j) (m.mem j)
    M.smooth M.mem (P.incl j)
  let T (j : Bool) : (Q.part j).toRepresentation.IntertwiningMap σ →ₗ[ℂ]
      ((P.part j).toSubmodule →ₗ[ℂ] V) :=
    { toFun := fun f => (SmoothRep.hom (dualMap M.D (m.iso j) M.ι (res j f)).hom).toLinearMap
      map_add' := by
        intro f f'
        have h : res j (f + f') = res j f + res j f' := rfl
        unfold dualMap
        rw [h, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
        rfl
      map_smul' := by
        intro z f
        have h : res j (z • f) = z • res j f := rfl
        unfold dualMap
        rw [h, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
        rfl }
  have sq (j : Bool) : dualMap M.D (m.iso j) M.ι (res j (Q.incl j)) = inc j := by
    unfold dualMap res
    rw [m.natural, Iso.inv_hom_id_assoc]
  refine ⟨⟨T, fun j => ?_, fun j => ?_⟩⟩
  · exact congrArg (fun f => (SmoothRep.hom f.hom).toLinearMap) (sq j)
  · have hc : res j (R.comp (Q.incl j)) = res j (Q.incl j) ≫ M.temperedOperator := rfl
    have h : dualMap M.D (m.iso j) M.ι (res j (R.comp (Q.incl j))) =
        inc j ≫ dualMap M.D M.ι M.ι M.temperedOperator := by
      rw [hc, dualMap_comp M.D (m.iso j) M.ι M.ι, sq]
    apply LinearMap.ext
    intro v
    exact (congrArg (fun f => SmoothRep.hom f.hom v) h).trans (M.transports v.val).symm

private theorem actsBy_of_range {V : Type*} {U : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] (A : Module.End ℂ V) (z : ℂ) {L : Submodule ℂ V}
    {f : U →ₗ[ℂ] V} (hf : L = LinearMap.range f) (ha : ∀ x, A (f x) = z • f x) :
    ActsBy L A z := by
  rw [hf]
  rintro _ ⟨x, rfl⟩
  exact ha x

set_option maxHeartbeats 900000 in
/-- Matched inclusions give transport, and the tempered reflection relation and
operator comparison give the comparison for the prescribed splitting. -/
theorem aubertPairs : AubertPairsStatement.{g,r,h,u,v,w,i,o,a} := by
  constructor
  · exact fun _ _ _ m => m.transport
  intro W _ _ K B D R x p N S _ pairs c b b' hne
  obtain ⟨P, h₀, h₁, s, e, q, d, Q, ht, M, ⟨m⟩, casesM⟩ := pairs c b b' hne
  obtain ⟨hq, hp, hi, Nt, St, k, hr, ha, hk, hQ⟩ := ht
  let t := (B.packet q.residual).toSupport d
  let z (j : Bool) := B.sign s.original (Nt.matchOcc ⟨d,k j⟩) (q.component q.flipAll)
  let Rt := pullOperator e (R.selfMap q q.flipAll t)
  have rel : TemperedRelation Q Rt z := by
    refine ⟨?_, oppositeReflectionSigns R q Nt hq hp hi hr d hk⟩
    intro j
    exact actsBy_of_range Rt.toLinearMap (z j) (hQ j)
      (ha q.flipAll ⟨d,k j⟩ ((St t).inc (k j)))
  obtain ⟨T⟩ := m.transport
  exact ⟨P, h₀, h₁, ⟨{
    U := _
    σ := (R.ind q t).comp e.toMonoidHom
    Q := Q
    R := Rt
    B := M.B
    transport := T
    scalar := z
    tempered := rel
    compare := localAubertComparison R p p.flipAll c _ Rt M casesM }⟩⟩

end Langlands.Endoscopy.CoTempered
