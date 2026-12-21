import Langlands.Endoscopy.Classical.TitsApplication

/-! # Restricting the rational field of a classical frame -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits

universe u v l g

/-- For a tower of coefficient fields, realize the cocharacters over the
smaller field and recover the correction on any given product of lifts
with the prescribed pinned representatives. -/
def ClassicalFrameRestrictionStatement : Prop :=
  ∀ (B : Type u) [Field B] (F : Type v) [Field F] [Algebra B F]
    {K : Type l} [Field K] [Algebra F K] [Algebra B K] [IsScalarTower B F K]
    {G : Type g} [Group G] [TopologicalSpace G] {k : Kind} {n : ℕ}
    {U : Frame k n K G} {L : Levi k n} {D : Parabolic G} (h : U.Realizes L D F),
  ∃ h' : U.Realizes L D B,
    (∀ (y : L.splitCenter) (t : Bˣ),
      Frame.eval h' y t = Frame.eval h y (Units.map (algebraMap B F).toMonoidHom t)) ∧
    (∀ y : L.splitCenter, Frame.eval h' y (-1) = Frame.eval h y (-1)) ∧
    ∀ {M N : Levi k n} {D' D'' : Parabolic G}, U.Path L M N D D' D'' F →
    ∀ {a b : Signed n}, U.Allows a → U.Allows b → L.Relative M a → M.Relative N b →
    ∀ {r : Lift D D'} {s : Lift D' D''} {t : Lift D D''},
      U.Pinned L M D D' a r.rep → U.Pinned M N D' D'' b s.rep →
      U.Pinned L N D D'' (b.comp a) t.rep →
    ∀ pr : LiftProduct r s t, ∃ q : Correction h' a b r s t, q.p = pr

end Langlands.Endoscopy.GenericIntertwining
