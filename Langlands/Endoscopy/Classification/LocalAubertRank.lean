import Langlands.Endoscopy.Classification.LocalAubertInvolution
import Langlands.Endoscopy.Classification.LocalAubertDerivative
import Langlands.Representation.Aubert.General.RationalCuspidalSupportAssociationProof
import Langlands.Representation.Category.RestrictionSubquotients
import Langlands.GroupScheme.Rational.SplitTorusRationalRank

/-! # Geometric support ranks for packet induction and derivatives -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical TensorProduct
namespace Langlands.Endoscopy.Classification
open GroupScheme Aubert.General Aubert.General.RationalPointFamily SmoothRep Packet
universe u v w i g r o a l m
variable {k : Type a} [Field k]

namespace LocalGroup.RationalChart
variable (D : RationalChart k)

/-- The represented standard Levi at the indicated subset of simple roots. -/
abbrev standardLevi (I : Finset D.Roots) :=
  Standard.leviScheme D.i D.ν (rootSet D.i D.ν I)

theorem standardLevi_reductive (I : Finset D.Roots) : IsConnectedReductive (D.standardLevi I) :=
  (standardLeviSplitComponentStatement k D.G D.reductive D.T D.i D.maximal D.ν
    D.generic _ (rootSet_subset D.i D.ν I)).1

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {L : LocalGroup.{g}} (e : D.X ≃ₜ* L.X)
    (hc : ∀ x, x ∈ L.identity) (π : L.Irr.{g,max (a+1) r})

theorem pointSeries_card {I J : Finset D.Roots}
    (hI : D.PointSeries e I π) (hJ : D.PointSeries e J π) : I.card = J.card := by
  obtain ⟨hπ, σ, hs, cs, es⟩ := hI
  obtain ⟨_, τ, ht, ct, et⟩ := hJ
  obtain ⟨hN, hZ⟩ := rationalWeylComparison k D.G D.reductive D.T D.i D.maximal
  obtain ⟨n, _, hn, _⟩ := rationalCuspidalSupportAssociation.{a,r} k D.G D.reductive D.T
    D.i D.maximal D.ν D.generic standardCocharacter standardLeviIntersection
    (relativeRootSystem k D.G D.reductive D.T D.i D.maximal) hN hZ
    (canonicalStandardUnipotent_isClosed D.reductive D.i D.ν D.maximal D.generic)
    (canonicalStandardLevi_isClosed D.i D.ν) (SmoothRep.pullback e (L.model π)) hπ
    I J σ τ hs cs ht ct es et
  exact rootAssociation_card_eq D.i D.ν hN hZ hn

theorem atGroup_rank_of_series {I : Finset D.Roots} (hI : D.PointSeries e I π) :
    (D.atGroup e hc).rank π = rationalCharacterRank (D.standardLevi I) := by
  have h := D.pointSeries_card e π (D.pointSeries_support e hc π) hI
  rw [D.atGroup_rank, standardLevi, ← D.exponent_eq, ← D.exponent_eq]
  unfold ConnectedSystem.exponent
  rw [h]

theorem atGroup_rank_univ (h : D.PointSeries e Finset.univ π) :
    (D.atGroup e hc).rank π = D.centerRank := by
  rw [D.atGroup_rank_of_series e hc π h, standardLevi, ← D.exponent_eq]
  simp [ConnectedSystem.exponent]

end LocalGroup.RationalChart

/-- A smaller supporting Levi splits off from a larger one. The basis in the
kernel of restriction can be supplied by the characters of the removed factors. -/
structure LeviRestriction (M N : GroupScheme (Spec (CommRingCat.of k))) (d : ℕ) where
  inclusion : N ⟶ M
  projection : M ⟶ N
  retract : inclusion ≫ projection = 𝟙 N
  basis : Module.Basis (Fin d) ℚ (LinearMap.ker (rationalCharacterRestrictRat inclusion))

namespace LeviRestriction
variable {M N : GroupScheme (Spec (CommRingCat.of k))} {d : ℕ}
    (R : LeviRestriction M N d)

theorem surjective : Function.Surjective (rationalCharacterRestrictRat R.inclusion) := by
  intro x
  refine ⟨rationalCharacterRestrictRat R.projection x, ?_⟩
  refine TensorProduct.inductionOn x ?_ ?_
  · intro q χ
    rw [rationalCharacterRestrictRat_tmul, rationalCharacterRestrictRat_tmul,
      ← AddMonoidHom.comp_apply, ← characterRestrict_comp, R.retract, characterRestrict_id]
    rfl
  · intro _ _ ha hb
    rw [map_add, map_add, ha, hb]

include R in
theorem rank_eq (hM : IsConnectedReductive M) :
    rationalCharacterRank M = d + rationalCharacterRank N := by
  let := hM.finite_rationalCharactersRat
  have h := (rationalCharacterRestrictRat R.inclusion).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr R.surjective, finrank_top, Module.finrank_eq_card_basis R.basis,
    Fintype.card_fin, add_comm] at h
  exact h.symm

end LeviRestriction

namespace PacketTable.Operators
open MeasureTheory
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max (a+1) r,o} K} (T : B.Operators k)

/-- The support rank of the same model used for the duality. -/
def rank (G : B.C.G) (π : B.S.Irr G) : ℕ := (T.models G).rank π

theorem entry_sign {n : ℕ} {U : B.AubertFamily.{u,v,w,i,g,max (a+1) r,o,l} n}
    (hJ : U.J = B.duality T.models) (e : U.Entry) :
    e.sign = (-1 : ℂ) ^ e.supportRank T.rank := by
  unfold AubertFamily.Entry.sign
  rw [hJ]
  rfl

/-- A supporting Levi. In the full orthogonal case the component model must
identify its rank with the rank of an actual constituent of the restriction. -/
inductive Supports (G : B.C.G) (π : B.S.Irr G) :
    GroupScheme (Spec (CommRingCat.of k)) → Prop where
  | connected (h : B.C.kind G ≠ .evenO) (I : Finset (T.chart G h).Roots)
      (series : (T.chart G h).PointSeries (T.equiv G h) I π) :
      Supports G π ((T.chart G h).standardLevi I)
  | full (h : B.C.kind G = .evenO) (D : LocalGroup.RationalChart k)
      (e : D.X ≃ₜ* (B.Y.group G).identity)
      (mG : Measure D.X) [mG.IsHaarMeasure] (τ : (D.group mG).Irr.{a,max (a+1) r})
      (occurs : SmoothRep.IsSubquotient ((D.group mG).model τ)
        (SmoothRep.pullback e (restrictSubgroup (B.Y.group G).identity ((B.Y.group G).model π))))
      (component : (T.full G h).rank π = (D.models mG).rank τ) :
      Supports G π (D.standardLevi ((D.system.{a,r} mG).support τ))

variable {T} {G H : B.C.G} {π : B.S.Irr G} {σ : B.S.Irr H}
    {M N : GroupScheme (Spec (CommRingCat.of k))} {d : ℕ}

theorem Supports.reductive (p : T.Supports G π M) : IsConnectedReductive M := by
  cases p <;> exact LocalGroup.RationalChart.standardLevi_reductive _ _

theorem Supports.rank_eq (p : T.Supports G π M) : T.rank G π = rationalCharacterRank M := by
  unfold rank models
  cases p with
  | connected h I series =>
    rw [dite_eq_right h]
    exact (T.chart G h).atGroup_rank_of_series _ (B.Y.connected G h) π series
  | full h D e mG τ _ component =>
    rw [dite_eq_left h, component]
    exact D.rank_eq mG τ

variable (T)

/-- A geometric comparison of two supporting Levis. -/
def SupportStep (G H : B.C.G) (π : B.S.Irr G) (σ : B.S.Irr H) (d : ℕ) : Prop :=
  ∃ M N, T.Supports G π M ∧ T.Supports H σ N ∧ Nonempty (LeviRestriction M N d)

theorem SupportStep.drop {T : B.Operators k} (s : T.SupportStep G H π σ d) :
    T.rank G π = d + T.rank H σ := by
  obtain ⟨M, N, p, q, ⟨R⟩⟩ := s
  rw [p.rank_eq, q.rank_eq]
  exact R.rank_eq p.reductive

theorem induction_drop (I : B.S.Irr H → B.S.Irr G →₀ ℂ)
    (hs : ∀ π σ, 0 < (I σ π).re → T.SupportStep G H π σ d) :
    ∀ π σ, 0 < (I σ π).re → T.rank G π = d + T.rank H σ :=
  fun _ _ h => (hs _ _ h).drop

theorem derivative_drop {V : Type m} (F : Module.End ℕ (V →₀ ℕ))
    (s : B.S.Irr G ↪ V) (t : B.S.Irr H ↪ V)
    (hs : ∀ π σ, 0 < F (Finsupp.single (s π) 1) (t σ) → T.SupportStep G H π σ 1) :
    ∀ π σ, 0 < F (Finsupp.single (s π) 1) (t σ) → T.rank G π = 1 + T.rank H σ :=
  fun _ _ h => (hs _ _ h).drop

end PacketTable.Operators

end Langlands.Endoscopy.Classification
