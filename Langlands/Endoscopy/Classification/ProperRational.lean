import Langlands.Endoscopy.Classification.ProperGeneration
import Langlands.Endoscopy.CoTempered.OrderedGeometryPair
import Langlands.Representation.Jacquet.OpenContraction
import Langlands.Representation.Aubert.General.RationalOppositeIwahoriBasisProof

/-! # Rational parabolic positions for generation -/

noncomputable section
namespace Langlands.Endoscopy.Classification.ParabolicModel
open _root_.Topology CoTempered Aubert.General Aubert.General.RationalPointFamily GroupScheme
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe g
variable {H L : Type g} [Group H] [TopologicalSpace H] [Group L] [TopologicalSpace L]
    {G : Type g} [Group G] [TopologicalSpace G] {A : ParabolicModel H L}

/-- One of the two radicals of an opposite rational pair lies in the
projection kernel, and its Levi maps into the inducing subgroup. The
rational realization may concern just an open subgroup. -/
def RationalPosition (A : ParabolicModel H L) : Prop :=
  ∃ (F : Type g) (_ : Field F) (_ : ValuativeRel F) (_ : TopologicalSpace F)
    (_ : IsNonarchimedeanLocalField F) (G : Type g) (_ : Group G) (_ : TopologicalSpace G)
    (E : RationalRealization F G) (P : E.OppositeParabolicData) (e : G →* H),
    IsOpenEmbedding e ∧ (∀ m ∈ P.M, e m ∈ A.P) ∧
    ((∀ n ∈ P.U, ∃ p : A.P, A.project p = 1 ∧ p.val = e n) ∨
     (∀ n ∈ P.oppositeU, ∃ p : A.P, A.project p = 1 ∧ p.val = e n))

namespace RationalPosition

private theorem image {N M X : Subgroup G} {a : G} (e : G →* H) (he : IsOpenEmbedding e)
    (hn : M ≤ Subgroup.normalizer N) (hc : Jacquet.HasOppositeIwahoriContractionBasis N M X a)
    (hm : ∀ m ∈ M, e m ∈ A.P)
    (hu : ∀ n ∈ N, ∃ p : A.P, A.project p = 1 ∧ p.val = e n) :
    A.Contracting (N.map e) (M.map e) (X.map e) := by
  refine Contracting.of_opposite (g := e a) ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨n,h,rfl⟩
    obtain ⟨p,_,hp⟩ := hu n h
    exact hp ▸ p.property
  · rintro _ ⟨m,h,rfl⟩
    exact hm m h
  · exact (Subgroup.map_mono hn).trans (Subgroup.le_normalizer_map e)
  · rintro p ⟨n,h,hn⟩
    obtain ⟨q,hq,heq⟩ := hu n h
    exact (show q = p from Subtype.ext (heq.trans hn)) ▸ hq
  · apply Jacquet.HasOppositeIwahoriContractionBasis.map_of_radicals e he
      (N.map_le_range e) (X.map_le_range e)
    rwa [N.comap_map_eq_self_of_injective he.injective, M.comap_map_eq_self_of_injective he.injective,
      X.comap_map_eq_self_of_injective he.injective]

variable {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {E : RationalRealization F G}

theorem opposite (P : E.OppositeParabolicData) :
    ∃ a, Jacquet.HasOppositeIwahoriContractionBasis P.U P.M P.oppositeU a := by
  obtain ⟨a,_,ha⟩ := rationalOppositeIwahoriBasisStatement F E.chart.G E.chart.reductive
    E.chart.T E.chart.i E.chart.maximal E.chart.ν E.chart.generic standardCocharacter P.K
    (canonicalStandardUnipotent_isClosed E.chart.reductive E.chart.i E.chart.ν
      E.chart.maximal E.chart.generic P.K) P.ζ P.standard
  let e := E.equiv.toMonoidHom
  have hs (S : Subgroup G) : S ≤ e.range := fun y _ => E.equiv.surjective y
  refine ⟨e a, Jacquet.HasOppositeIwahoriContractionBasis.map_of_radicals e
    E.equiv.toHomeomorph.isOpenEmbedding (hs P.U) (hs P.oppositeU) ?_⟩
  have hu : P.U.comap e = unipotent E.chart.i E.chart.ν P.K := Subgroup.ext fun x =>
    (P.pointU x).symm
  have hm : P.M.comap e = levi E.chart.i E.chart.ν P.K := Subgroup.ext fun x =>
    (P.pointM x).symm
  have ho : P.oppositeU.comap e = oppositeUnipotent E.chart.i P.ζ := Subgroup.ext fun x =>
    (P.pointOppositeU x).symm
  rwa [hu,hm,ho]

theorem contracting (h : A.RationalPosition) : ∃ N M X, A.Contracting N M X := by
  obtain ⟨F,_,_,_,_,G,_,_,E,P,e,he,hm,hu⟩ := h
  obtain ⟨a,ha⟩ := opposite P
  rcases hu with hu|hu
  · exact ⟨_,_,_,image e he P.decomp.levi_le_normalizer ha hm hu⟩
  · have hb : Jacquet.HasOppositeIwahoriContractionBasis P.oppositeU P.M P.U a⁻¹ := by
      intro O ho h1
      obtain ⟨K,hK,hle,hg,hg'⟩ := ha O ho h1
      exact ⟨K,hK,hle,hg',by rwa [inv_inv]⟩
    exact ⟨_,_,_,image e he P.oppositeDecomp.levi_le_normalizer hb hm hu⟩

/-- The two-sided membership tests on an ordered chart supply the required
inclusions, with the chart's translation absorbed in the embedding. -/
theorem of_matches [IsTopologicalGroup H] (P : E.OppositeParabolicData) (e : G ≃ₜ* H) (z : H)
    (h : OrderedGeometryPair.Matches A e z P.M P.U ∨
      OrderedGeometryPair.Matches A e z P.M P.oppositeU) : A.RationalPosition := by
  let c : H ≃ₜ* H :=
    { toMulEquiv := MulAut.conj z
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
      continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  refine ⟨F,_,_,_,_,G,_,_,E,P,(e.trans c).toMonoidHom,
    (e.trans c).toHomeomorph.isOpenEmbedding,?_,?_⟩
  · intro m hm
    obtain ⟨l,hl⟩ := h.elim (fun h => (h.1 m).mp hm) (fun h => (h.1 m).mp hm)
    change z * e m * z⁻¹ ∈ A.P
    rw [← hl]
    exact (A.lift l).property
  · exact h.imp (fun h n hn => (h.2 n).mp hn) (fun h n hn => (h.2 n).mp hn)

end RationalPosition
end Langlands.Endoscopy.Classification.ParabolicModel
