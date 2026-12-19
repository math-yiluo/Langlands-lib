import Langlands.Endoscopy.SimultaneousTransfer.Comparison
import Langlands.Endoscopy.SimultaneousTransfer.RowRestrictionProof

namespace Langlands.Endoscopy.SimultaneousTransfer

universe u v w

/-- Regular row comparison identifies every restriction to a shared Levi coordinate,
even after a change of identification by a pair automorphism. -/
theorem comparisonFromRows : ComparisonFromRowsStatement.{u,v,w} := by
  intro D L m hcov hrows T hT
  -- Prescribe a linear map at each index before imposing the restriction equations.
  have coord (i : D.Plus) : ∃ f : D.source.Q →ₗ[ℂ] (D.stable i).Q,
      (∀ e (h : D.top e = i) x, (h ▸ T x e : (D.stable i).Q) = f x) ∧
      ∀ p (h : L.label i = some p) x, f x = L.transfer p i h (D.constant p x) := by
    by_cases hi : L.label i = none
    · obtain ⟨e, rfl⟩ := (L.top_iff i).mp hi
      refine ⟨(LinearMap.proj e).comp T, ?_, ?_⟩
      · intro e' he x
        obtain rfl := D.top.injective he
        rfl
      · intro p hp
        exact absurd (hi.symm.trans hp) (by simp)
    · obtain ⟨p, hlabel⟩ := Option.ne_none_iff_exists'.mp hi
      refine ⟨(L.transfer p i hlabel).comp (D.constant p), ?_, ?_⟩
      · intro e he
        exact (hi ((L.top_iff i).mpr ⟨e, he⟩)).elim
      · intro p' hp x
        obtain rfl := Option.some.inj (hlabel.symm.trans hp)
        rfl
  choose F htop hlevi using coord
  let U : D.source.Q →ₗ[ℂ] D.Extended := LinearMap.pi F
  have top (x : D.source.Q) (e : D.E) : U x (D.top e) = T x e :=
    (htop (D.top e) e rfl x).symm
  -- Every occurrence, with any identification, gives the prescribed transfer.
  have pair (e : D.E) (r : D.Relevant e) : ∀ a ∈ D.aut (D.pair e r), ∀ x,
      a (D.restrict e r (T x e)) = U x (D.pair e r) := by
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp (L.proper e r)
    obtain ⟨n, hn, hr⟩ := hrows.relevant p _ hp
    intro a ha x
    have h := rowRestriction.1 _ _ _ _ _ _ _ _ (hr e r rfl a ha) _ _ (hT e) hn
    exact (LinearMap.congr_fun h x).trans (hlevi _ p hp x).symm
  have relevant (x : D.source.Q) (e : D.E) (r : D.Relevant e) :
      D.restrict e r (T x e) = U x (D.pair e r) :=
    pair e r 1 (D.aut _).one_mem x
  refine ⟨U, ⟨fun x => funext (top x), fun x p i h => hlevi i p h x,
    ?_, relevant, ?_⟩, ?_⟩
  · intro x i
    rcases hcov i with ⟨e, rfl⟩ | ⟨e, r, rfl⟩
    · rw [top]
      intro a ha
      have h := rowRestriction.1 _ _ _ _ _ _ _ _ (hrows.top e a ha) _ _ (hT e) (hT e)
      exact LinearMap.congr_fun h x
    · intro a ha
      exact (congrArg a (relevant x e r).symm).trans (pair e r a ha x)
  · intro x e r
    have h := rowRestriction.2 _ _ _ _ _ (hrows.irrelevant e r) _ (hT e)
    exact LinearMap.congr_fun h x
  · rintro i e r rfl
    exact pair e r

end Langlands.Endoscopy.SimultaneousTransfer
