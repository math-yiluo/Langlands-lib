import Langlands.Stabilization.Local.WeightedPadic.HeightCoordinates
import Langlands.Stabilization.Local.OrbitalExtensionProof

/-! # Affine reindexing of orbital classes -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.WeightedPadic
open HarmonicAnalysis HarishChandraSchwartz Endoscopy.SimultaneousTransfer HeightChart

universe u v w r t s

section

variable {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
  {B : Type v} [AddCommGroup B] {L : Type w} [AddCommGroup L]
  (D : HeightChart M B) (e : B ≃+ L) (a : L)

omit [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M] in
private theorem reindex_singleton (y : B) (f : M → ℂ) :
    (heightCoordinates D e a).cut (point (a + e y)) f = D.cut (point y) f := by
  funext g
  have hh : (heightCoordinates D e a).height g = a + e (D.height g) := by
    simp [heightCoordinates, height, add_assoc]
  simp [hh, point]

private theorem restoreTest_bijective : Function.Bijective (restoreTest e D a) := by
  constructor
  · intro f g h
    exact Subtype.ext (congrArg (fun z : D.ac => z.val) h)
  · intro f
    refine ⟨⟨f.val, f.property.1, ?_⟩, rfl⟩
    intro x
    let y := e.symm (x - a)
    have hx : a + e y = x := by simp [y]
    rw [← hx, reindex_singleton]
    exact f.property.2 y

end

/-- Affine coordinate changes preserve the two orbital quotients, their height
components and the uniform level of representatives. -/
theorem heightCoordinatesStatement : HeightCoordinatesStatement.{u,v,w,r,t,s} := by
  intro M _ _ _ _ _ _ B _ L _ D ι e O a P R
  have hb := restoreTest_bijective D e a
  have hc (q : P.almost.Q) (y : B) : O.component y (R q) = P.component (a + e y) q := by
    obtain ⟨f, rfl⟩ := P.almost.kernel.mkQ_surjective q
    have he : D.slice y (restoreTest e D a f) = (heightCoordinates D e a).slice (a + e y) f :=
      Subtype.ext (reindex_singleton D e a y f.val).symm
    exact congrArg O.compact.classOf he
  have hv (q : P.almost.Q) (j : ι) : O.almost.eval j (R q) = P.almost.eval j q := by
    have he := congrArg (O.compact.eval j) (hc q (O.ht j))
    change O.compact.eval j (O.component (O.ht j) (R q)) =
      P.compact.eval j (P.component (P.ht j) q) at he
    rw [O.eval_component, P.eval_component] at he
    simpa [point] using he
  refine ⟨hb, ⟨?_, ?_⟩, hv, hc, ?_, ?_⟩
  · intro q q' h
    apply (orbitalQuotient P.almost).2
    intro j
    rw [← hv, ← hv, h]
  · intro q
    obtain ⟨f, rfl⟩ := O.almost.kernel.mkQ_surjective q
    obtain ⟨g, hg⟩ := hb.2 f
    exact ⟨P.almost.classOf g, congrArg O.almost.classOf hg⟩
  · intro q
    obtain ⟨f, rfl⟩ := O.compact.kernel.mkQ_surjective q
    rfl
  · intro G _ _ _ _ _ _ A _ C Φ T
    refine ⟨fun f y => hc (Φ (C.includeTest f)) y, ?_⟩
    intro K U h f hf
    obtain ⟨g, hg, he⟩ := h (C.includeTest f) hf
    exact ⟨restoreTest e D a g, hg, congrArg R he⟩

end Langlands.Stabilization.Local.WeightedPadic
