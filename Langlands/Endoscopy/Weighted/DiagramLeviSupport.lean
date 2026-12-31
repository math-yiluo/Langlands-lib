import Langlands.Endoscopy.Weighted.DiagramLeviRoots

/-! # Signed support at a single Levi root -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Weighted
open Nonstandard Multiplicative

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K L : Type} [Field F] [NormedField K] [Algebra F K] [Field L]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}

/-- A signed orbit witnessing the given root in the twisted centralizer. -/
def DiagramAmbient.SignedRoot (C : DiagramAmbient P H G) (ε : D'.X →+ Additive Lˣ)
    (j : G.I) : Prop :=
  ∃ β ψ, IsDiagramNorm T β ψ ∧ ((ε ψ).toMul : L) = diagramRootSign C L β ∧
    diagramRestriction C β = G.datum.root' j

variable {ε : D'.X →+ Additive Lˣ} {s : D.Y →+ Additive ℂˣ} {j : G.I}

theorem HasDiagramCentralizerRoots.signed (hc : HasDiagramCentralizerRoots C ε) (j : G.I) :
    C.SignedRoot ε j := by
  have hj : G.datum.root' j ∈ Set.range G.datum.root' := ⟨j, rfl⟩
  rw [hc] at hj
  obtain ⟨β, ⟨ψ, hψ, hv⟩, he⟩ := hj
  exact ⟨β, ψ, hψ, hv, he⟩

namespace DiagramAmbient.SignedRoot
variable (R : DiagramRootChart C K S) (h : DiagramFolding C)
  (hj : C.SignedRoot ε j) (hn : (s (C.g (G.datum.coroot j))).toMul = 1)

private theorem doubled {χ : D'.X} (hr : C.OnRay χ j) : C.OnRay (2 • χ) j := by
  obtain ⟨m, hm, hmy⟩ := hr
  refine ⟨2 * m, by omega, fun y => ?_⟩
  rw [map_nsmul, LinearMap.smul_apply, two_smul, ← two_mul, hmy, mul_assoc]

include R h hj hn in
theorem neutral_ray :
    ∃ o : DiagramRootOrbit C, ∃ χ, o.First ε s χ ∧ C.OnRay χ j := by
  classical
  obtain ⟨β, ψ, hψ, hv, he⟩ := hj
  by_cases hh : DiagramHasHalfRoot C β
  · rw [diagramRootSign, ite_eq_left hh] at hv
    obtain ⟨α, hα⟩ := hh
    have hd (y) : G.datum.root' j y = 2 * diagramRestriction C α y := by rw [← he]; exact hα y
    have hi := DiagramRootChart.half_indivisible j α hd
    obtain ⟨χ, hχ⟩ := R.norms α
    let o : DiagramRootOrbit C := ⟨α, hi, χ, hχ, R.period _ hi⟩
    rw [h.double o j hd] at hn
    rw [← o.norm_double hα hψ] at hv
    refine ⟨o, 2 • o.χ, Or.inr ⟨⟨β, hα⟩, hn, rfl, Or.inr hv⟩, o.length,
      by exact_mod_cast o.length_pos, fun y => ?_⟩
    rw [map_nsmul, LinearMap.smul_apply, two_smul, ← two_mul, o.norm.on_fixed C, hd]
    rw [mul_left_comm]
    rfl
  · rw [diagramRootSign, ite_eq_right hh] at hv
    let o : DiagramRootOrbit C := ⟨β, hh, ψ, hψ, R.period _ hh⟩
    have hr : C.OnRay o.χ j := by
      refine ⟨o.length, by exact_mod_cast o.length_pos, fun y => ?_⟩
      rw [← he, o.norm.on_fixed C]
      rfl
    rw [h.single o j (fun y => by rw [← he]), map_nsmul, toMul_nsmul] at hn
    change o.dualNorm s ^ _ = 1 at hn
    by_cases hm : o.Multipliable
    · have hs : o.dualNorm s ^ 2 = 1 := by simpa only [ite_eq_left hm] using hn
      rw [← Units.val_inj, Units.val_pow_eq_pow_val, Units.val_one, sq_eq_one_iff] at hs
      rcases hs with hs | hs
      · exact ⟨o, _, Or.inr ⟨hm, Units.ext hs, rfl, Or.inl hv⟩, doubled hr⟩
      · exact ⟨o, _, Or.inl ⟨hv, rfl, Or.inr ⟨hm, Units.ext hs⟩⟩, hr⟩
    · exact ⟨o, _, Or.inl ⟨hv, rfl, Or.inl ⟨hm, by simpa [hm] using hn⟩⟩, hr⟩

include R h hj hn in
theorem barred (hf : HasDiagramFirstRoots C ε s) : j ∈ Set.range C.barredIndex := by
  obtain ⟨o, χ, ho, hr⟩ := neutral_ray R h hj hn
  have hχ : χ ∈ Set.range D'.datum.root := by rw [hf]; exact ⟨o, ho⟩
  obtain ⟨k, rfl⟩ := hχ
  obtain ⟨i, rfl⟩ := C.firstIndex.surjective k
  exact ⟨i, C.ray_unique (C.first_onRay i) hr⟩

end DiagramAmbient.SignedRoot

variable {R : DiagramRootChart C K S}

/-- Only the indicated Levi root must have a signed witness. The
coefficient field of that witness can differ from the chart field. -/
theorem DiagramLeviRoots.matched_of_signed (c : DiagramLeviRoots R) (h : DiagramFolding C)
    (hf : HasDiagramFirstRoots C ε s) (k : E.I) (hj : C.SignedRoot ε (c.idx k))
    (hn : T.dualPoint s (ofAdd (E.datum.coroot k)) = 1) : ∃ j, C.MatchesRoot k j := by
  rw [C.dualPoint_apply, c.coroot] at hn
  obtain ⟨i, hi⟩ := hj.barred R h hn hf
  have he := c.idx.injective ((c.mate_index h i).trans hi)
  exact ⟨_, he ▸ c.mate_matches h (C.secondIndex (P.matchRoot i))⟩

end Langlands.Endoscopy.Weighted
