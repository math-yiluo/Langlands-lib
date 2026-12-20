import Langlands.Endoscopy.Weighted.DiagramLieOrbit
import Langlands.Endoscopy.Weighted.DiagramDualPoint
import Langlands.Endoscopy.Weighted.DiagramRootProduct

/-! # Folded coroots and the support of the linear factors -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Multiplicative CentralProjection

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

def DiagramRootOrbit.normCoroot (o : DiagramRootOrbit C) : D.Y :=
  diagramNorm (D := D) T.θ o.length (D.datum.coroot o.α)

open scoped Classical in
/-- Orbit lengths on a fibre and the coroot formulas for the connected
centralizer, using indivisible representatives in all three cases. -/
structure DiagramFolding (C : DiagramAmbient P H G) : Prop where
  period : ∀ (o : DiagramRootOrbit C) β,
    (∀ y, diagramRestriction C β y = diagramRestriction C o.α y) →
    Function.minimalPeriod T.θ.indexEquiv β = o.length
  single : ∀ (o : DiagramRootOrbit C) j,
    (∀ y, G.datum.root' j y = diagramRestriction C o.α y) →
    C.g (G.datum.coroot j) = (if o.Multipliable then 2 else 1 : ℕ) • o.normCoroot
  double : ∀ (o : DiagramRootOrbit C) j,
    (∀ y, G.datum.root' j y = 2 * diagramRestriction C o.α y) →
    C.g (G.datum.coroot j) = o.normCoroot

namespace DiagramFolding
variable (h : DiagramFolding C) (ε : rationalPoints S.toGrp)
  (hc : HasDiagramCentralizerRoots C (R.point ε))

include hc in
private theorem witness (j : G.I) :
    ∃ β ψ, IsDiagramNorm T β ψ ∧ ((R.point ε ψ).toMul : K) = diagramRootSign C K β ∧
      diagramRestriction C β = G.datum.root' j := by
  have hj : G.datum.root' j ∈ Set.range G.datum.root' := ⟨j, rfl⟩
  rw [hc] at hj
  obtain ⟨β, ⟨ψ, hψ, hv⟩, he⟩ := hj
  exact ⟨β, ψ, hψ, hv, he⟩

include h hc in
theorem coroot_mem (j : G.I) : C.g (G.datum.coroot j) ∈ corootLattice D := by
  obtain ⟨β, ψ, hψ, _, he⟩ := witness ε hc j
  by_cases hh : DiagramHasHalfRoot C β
  · obtain ⟨α, hα⟩ := hh
    have hd (y) : G.datum.root' j y = 2 * diagramRestriction C α y := by rw [← he]; exact hα y
    have hi := DiagramRootChart.half_indivisible j α hd
    obtain ⟨χ, hχ⟩ := R.norms α
    let o : DiagramRootOrbit C := ⟨α, hi, χ, hχ, R.period α hi⟩
    rw [h.double o j hd]
    simpa only [one_smul, DiagramRootOrbit.normCoroot] using
      DiagramAmbient.norm_coroot_mem (D := D) T.θ o.length 1 o.α
  · let o : DiagramRootOrbit C := ⟨β, hh, ψ, hψ, R.period β hh⟩
    rw [h.single o j (fun y => by rw [← he])]
    exact DiagramAmbient.norm_coroot_mem T.θ o.length _ β

include h hc in
theorem value_single (i : R.Index) (j : G.I)
    (hs : ∀ y, G.datum.root' j y = diagramRestriction C (R.orbit i).α y) :
    R.value ε i = 1 := by
  obtain ⟨β, ψ, hψ, hv, he⟩ := witness ε hc j
  have hb (y) : diagramRestriction C β y = diagramRestriction C (R.orbit i).α y := by rw [he, hs]
  have hh : ¬ DiagramHasHalfRoot C β := by
    rintro ⟨α, hα⟩
    exact (R.orbit i).indivisible ⟨α, fun y => (hb y).symm.trans (hα y)⟩
  have hn := (hψ.eq_iff C (R.orbit i).norm).mpr (fun y => by rw [h.period _ _ hb, hb]; rfl)
  apply Subtype.ext
  rw [R.value_eq, ← hn, hv]
  simp [diagramRootSign, hh]

include hc in
theorem value_double (i : R.Index) (j : G.I)
    (hd : ∀ y, G.datum.root' j y = 2 * diagramRestriction C (R.orbit i).α y) :
    R.value ε i = -1 ∧ (R.orbit i).Multipliable := by
  obtain ⟨β, ψ, hψ, hv, he⟩ := witness ε hc j
  have hb (y) : diagramRestriction C β y = 2 * diagramRestriction C (R.orbit i).α y := by rw [he, hd]
  have hh : DiagramHasHalfRoot C β := ⟨_, hb⟩
  refine ⟨Subtype.ext ?_, β, hb⟩
  rw [R.value_eq, (R.orbit i).norm_double hb hψ, hv]
  simp [diagramRootSign, hh]

private theorem sq_ne (x : ℂˣ) : x ^ 2 ≠ 1 ↔ x ≠ 1 ∧ x ≠ -1 := by
  have hs : x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
    simp only [← Units.val_inj, Units.val_pow_eq_pow_val, Units.val_one, Units.val_neg,
      sq_eq_one_iff]
  rw [Ne, hs, not_or]

variable [CharZero K] (q : DiagramTransferRoots R)

include h hc in
/-- Test a linear term on the actual coroot of the connected centralizer. -/
theorem active_iff {i : R.Index} {j : G.I} (hij : R.Represents i j) :
    (q.factor i).active (R.value ε i) ↔ (q.s (C.g (G.datum.coroot j))).toMul ≠ 1 := by
  classical
  have hn : (-1 : R.rootField i) ≠ 1 := by norm_num
  rw [(R.orbit i).active_iff q.s (q.factor i) rfl]
  rcases hij with hs | hd
  · rw [h.value_single ε hc i j hs, h.single (R.orbit i) j hs, map_nsmul, toMul_nsmul]
    change _ ↔ (R.orbit i).dualNorm q.s ^ _ ≠ 1
    by_cases hm : (R.orbit i).Multipliable <;> simp [hm, hn.symm, sq_ne]
  · obtain ⟨hv, hm⟩ := value_double ε hc i j hd
    rw [hv, h.double (R.orbit i) j hd]
    change _ ↔ (R.orbit i).dualNorm q.s ≠ 1
    simp [hm]

include h hc in
theorem active_iff_dualPoint {i : R.Index} {j : G.I} (hij : R.Represents i j)
    (k : E.I) (hk : C.e (E.datum.coroot k) = G.datum.coroot j) :
    (q.factor i).active (R.value ε i) ↔ T.dualPoint q.s (ofAdd (E.datum.coroot k)) ≠ 1 := by
  rw [C.dualPoint_apply, hk, h.active_iff ε hc q hij]

include h hc in
theorem unique {i : R.Index} {j k : G.I} (hj : R.Represents i j) (hk : R.Represents i k) :
    j = k := by
  have hn : (-1 : R.rootField i) ≠ 1 := by norm_num
  apply G.datum.root.injective
  apply (LinearMap.IsPerfPair.bijective_left G.datum.toLinearMap).injective
  change G.datum.root' j = G.datum.root' k
  ext y
  rcases hj with hj | hj <;> rcases hk with hk | hk
  · rw [hj, hk]
  · exact (hn ((value_double ε hc i k hk).1.symm.trans (h.value_single ε hc i j hj))).elim
  · exact (hn ((value_double ε hc i j hj).1.symm.trans (h.value_single ε hc i k hk))).elim
  · rw [hj, hk]

include h hc in
/-- Every active factor has exactly one centralizer root in the chosen direction. -/
theorem active_iff_existsUnique (i : R.Index) :
    (q.factor i).active (R.value ε i) ↔
      ∃! j, R.Represents i j ∧ (q.s (C.g (G.datum.coroot j))).toMul ≠ 1 := by
  constructor
  · intro ha
    have hex : ∃ j, R.Represents i j := by
      rcases (R.orbit i).active_root hc R.norms q.s (R.rootField i).val.toRingHom
          (z := R.value ε i) (R.value_eq ε i) (q.factor i) rfl ha with
          ⟨_, j, hj⟩ | ⟨_, j, hj⟩
      · exact ⟨j, Or.inl fun y => by rw [hj]⟩
      · exact ⟨j, Or.inr fun y => by rw [hj, LinearMap.smul_apply, two_smul, two_mul]⟩
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, ⟨hj, (h.active_iff ε hc q hj).mp ha⟩, fun _ hk => h.unique ε hc hk.1 hj⟩
  · rintro ⟨j, ⟨hj, hn⟩, _⟩
    exact (h.active_iff ε hc q hj).mpr hn

end DiagramFolding
end Langlands.Endoscopy.Weighted
