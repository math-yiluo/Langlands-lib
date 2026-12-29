import Langlands.Endoscopy.TwistedAubert.GeometricTrace
import Langlands.Representation.Filtration.IsoTransport

/-! # Changing coordinates in a matching of stable factors -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open CategoryTheory
universe u v
variable {G : Type u} [Group G] {R S R' S' : Rep.{v} ℂ G}
  {T : Module.End ℂ R} {U : Module.End ℂ S} {T' : Module.End ℂ R'} {U' : Module.End ℂ S'}

namespace StableSeries
variable (F : StableSeries R T) (e : R'.ρ.Equiv R.ρ) (h : ∀ x, e (T' x) = T (e x))

/-- Pull the filtration back by an equivalence intertwining the two operators. -/
def pullback (h : ∀ x, e (T' x) = T (e x)) : StableSeries R' T' where
  length := F.length
  series := F.series.isoTransport ((Functor.const (Discrete PUnit.{1})).mapIso (Rep.mkIso e.symm))
  stable := by
    intro i v hv
    change e (T' v) ∈ F.series.subrepresentation i
    rw [h]
    exact F.stable i _ hv

/-- The equivalence on a successive quotient, in the same direction as the chart. -/
def pullbackEquiv (i : Fin F.length) : ((F.pullback e h).piece i).ρ.Equiv (F.piece i).ρ :=
  Representation.equivOfIso (((F.series.isoTransportGradedIso
    ((Functor.const (Discrete PUnit.{1})).mapIso (Rep.mkIso e.symm)) i).app
      (Discrete.mk PUnit.unit)).symm)

theorem pullbackEquiv_op (i : Fin F.length) :
    (F.pullbackEquiv e h i).toLinearEquiv.conj ((F.pullback e h).op i) = F.op i := by
  let A := F.pullback e h
  let a := (F.pullbackEquiv e h i).toLinearEquiv
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := a.surjective x
  change a (A.op i (a.symm (a y))) = F.op i (a y)
  rw [a.symm_apply_apply]
  obtain ⟨v,rfl⟩ := A.series.gradedProjection_surjective i y
  apply congrArg (F.series.gradedProjection i).hom
  apply Subtype.ext
  exact h v

end StableSeries

theorem CommonFactors.of_charts (c : CommonFactors R T S U)
    (e : R'.ρ.Equiv R.ρ) (f : S'.ρ.Equiv S.ρ)
    (he : ∀ x, e (T' x) = T (e x)) (hf : ∀ x, f (U' x) = U (f x)) :
    CommonFactors R' T' S' U' := by
  obtain ⟨F,H,⟨M⟩⟩ := c
  refine ⟨F.pullback e he, H.pullback f hf, ⟨⟨M.index,fun i =>
    ((F.pullbackEquiv e he i).trans (M.iso i)).trans
      (H.pullbackEquiv f hf (M.index i)).symm, ?_⟩⟩⟩
  intro i
  change Fin F.length at i
  change (H.pullbackEquiv f hf (M.index i)).toLinearEquiv.symm.conj
    ((M.iso i).toLinearEquiv.conj ((F.pullbackEquiv e he i).toLinearEquiv.conj
      ((F.pullback e he).op i))) = _
  rw [F.pullbackEquiv_op, M.compatible, ← H.pullbackEquiv_op f hf, LinearEquiv.conj_symm_conj]
  rfl

theorem CommonFactors.of_conjugate (e : R'.ρ.Equiv R.ρ) (f : S'.ρ.Equiv S.ρ)
    (c : CommonFactors R (e.toLinearEquiv.conj T') S (f.toLinearEquiv.conj U')) :
    CommonFactors R' T' S' U' := by
  apply c.of_charts e f
  · intro x
    change e.toLinearEquiv _ = e.toLinearEquiv (T' (e.toLinearEquiv.symm (e.toLinearEquiv x)))
    rw [LinearEquiv.symm_apply_apply]
  · intro x
    change f.toLinearEquiv _ = f.toLinearEquiv (U' (f.toLinearEquiv.symm (f.toLinearEquiv x)))
    rw [LinearEquiv.symm_apply_apply]

theorem CommonFactors.symm (c : CommonFactors R T S U) : CommonFactors S U R T := by
  obtain ⟨F,H,⟨M⟩⟩ := c
  have h : ∀ j, ∃ a : (H.piece j).ρ.Equiv (F.piece (M.index.symm j)).ρ,
      a.toLinearEquiv.conj (H.op j) = F.op (M.index.symm j) := by
    intro j
    obtain ⟨i,rfl⟩ := M.index.surjective j
    rw [M.index.symm_apply_apply]
    refine ⟨(M.iso i).symm, ?_⟩
    change (M.iso i).toLinearEquiv.symm.conj _ = _
    rw [← M.compatible, LinearEquiv.conj_symm_conj]
  choose a ha using h
  exact ⟨H,F,⟨⟨M.index.symm,a,ha⟩⟩⟩

end Langlands.Endoscopy.TwistedAubert
