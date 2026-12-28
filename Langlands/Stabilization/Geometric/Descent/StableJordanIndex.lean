import Langlands.Stabilization.Geometric.Descent.SingleStable
import Langlands.Stabilization.Geometric.Descent.UnipotentCoordinates

/-! # Stable Jordan indices and finite coefficient support -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)}

/-- All the stable unipotent coefficients lie in a single residual coordinate vector. -/
theorem finite_unipotent_coefficients {Z : GlobalCentralTorus H} {ζ : Z.Character}
    {U : GeometricTests ζ S} {D : DistributionBasis ζ S U}
    (C : CoefficientFamilies.{u,v,w,r} D) (hq : H.toMultipleGroup.IsQuasiSplit) :
    (Function.support fun b : ↥D.Δunip => C.bEll hq b.val).Finite := by
  by_cases h : Nonempty ↥D.Δunip
  · obtain ⟨a⟩ := h
    let p := a.val.1
    have hp := (D.mem_ΔEunipSupport_iff_part _).mp a.property.1
    let s := (C.residualCoordinates .elliptic p).support
    have hf := s.finite_toSet.image (fun j => (⟨p, j⟩ : D.ΔE))
    apply (hf.preimage (Subtype.val_injective (p := (· ∈ D.Δunip))).injOn).subset
    rintro ⟨⟨q, j⟩, hj⟩ hn
    have he : q = p := ((D.mem_ΔEunipSupport_iff_part _).mp hj.1).unique hp
    subst q
    exact ⟨j, Finsupp.mem_support_iff.mpr hn, rfl⟩
  · have : IsEmpty ↥D.Δunip := not_nonempty_iff.mp h
    exact Set.toFinite _

namespace StableSliceData

variable {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.ΔE}
    {i : G.Index} {s : (G.component i).points} {l : H.Index} {E : GlobalDescendant q s H l}
    (Y : StableSliceData.{u,v,w,r} A e E)
    (hsc : Q.toMultipleGroup.SimplyConnectedDerived)

/-- Index of the ambient stable distribution obtained by adjoining the semisimple part. -/
def stableIndex (b : ↥Y.D.Δunip) : A.delta e.1 :=
  (Y.R.stableLabelsEquiv Y.compatible Y.surjective Y.basis
    ⟨Y.compatible.localOrbit Y.surjective b, Set.mem_range_self _⟩).val

theorem stableIndex_eval (b : ↥Y.D.Δunip) :
    A.endoscopic ⟨e.1, Y.stableIndex b⟩ = Y.R.stable b :=
  Y.R.stableLabelsEquiv_apply Y.compatible Y.surjective Y.basis b

theorem range_stableIndex : Set.range Y.stableIndex = Y.J.StableLabels A e.1 := by
  let σ := Y.R.stableLabelsEquiv Y.compatible Y.surjective Y.basis
  ext j
  constructor
  · rintro ⟨b, rfl⟩
    exact (σ ⟨Y.compatible.localOrbit Y.surjective b, Set.mem_range_self _⟩).property
  · intro hj
    obtain ⟨⟨o, b, rfl⟩, hb⟩ := σ.surjective ⟨j, hj⟩
    exact ⟨b, congrArg Subtype.val hb⟩

include hsc in
theorem stableIndex_injective : Function.Injective Y.stableIndex := by
  intro a b he
  have h := (Y.R.stable_eq_iff Y.compatible Y.surjective a b).mp (by
    rw [← Y.stableIndex_eval, ← Y.stableIndex_eval, he])
  have hm := Y.semisimple.map (D := Q.component (q.index i)) (q.map i)
  have hc := ((semisimpleCentralizer F _ (Q.component (q.index i)).reductive _
    (((Q.component (q.index i)).semisimple_iff _).mp hm)).2 (hsc _)).connectedSpace
  have hs := subsingleton_localStableComponents (y := q.quotientAt S i s)
    (connected_localCentralizer (q.index i) _ _ (q.quotientAt_eq S i s) hc)
  obtain ⟨g, rfl⟩ := h
  change Y.compatible.action Y.surjective g b = b
  rw [hs.elim g 1, map_one]
  rfl

variable (u : A.delta e.1 → ℂ) (c : ℂ)
    (hon : ∀ b, u (Y.stableIndex b) = c * Y.C.bEll ⟨l, Y.descendant⟩ b.val)
    (hoff : ∀ j, u j ≠ 0 → j ∈ Y.J.StableLabels A e.1)

include hon hoff in
theorem finite_on_slice : (Function.support u).Finite := by
  apply ((finite_unipotent_coefficients Y.C ⟨l, Y.descendant⟩).image Y.stableIndex).subset
  intro j hj
  obtain ⟨b, rfl⟩ := Y.range_stableIndex.symm ▸ hoff j hj
  exact ⟨b, right_ne_zero_of_mul ((hon b) ▸ (show u (Y.stableIndex b) ≠ 0 from hj)), rfl⟩

include hon hoff hsc in
/-- Reindex a weighted sum on the entire extended block, retaining zero rows. -/
theorem sum_on_slice (t : A.delta e.1 → ℂ) :
    (∑ᶠ j, u j * t j) = ∑ᶠ b : ↥Y.D.Δunip,
      c * Y.C.bEll ⟨l, Y.descendant⟩ b.val * t (Y.stableIndex b) := by
  rw [← finsum_emb_domain' (Y.stableIndex_injective hsc)
    (fun b => c * Y.C.bEll ⟨l, Y.descendant⟩ b.val * t (Y.stableIndex b))]
  apply finsum_congr
  intro j
  split_ifs with hj
  · rw [← hon, hj.choose_spec]
  · have hu : u j = 0 := by_contra fun hn => hj (Y.range_stableIndex.symm ▸ hoff j hn)
    rw [hu, zero_mul]

end StableSliceData
end Langlands.Stabilization.Geometric.Descent
