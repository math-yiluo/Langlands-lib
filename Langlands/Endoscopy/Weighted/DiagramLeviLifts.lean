import Langlands.Endoscopy.Weighted.LeviWeightStabilizer
import Langlands.Endoscopy.Weighted.DiagramEllipticRank
import Langlands.Endoscopy.Weighted.EllipticLiftCentersProof
import Langlands.Endoscopy.Weighted.DiagonalTraceRefinement
import Langlands.Endoscopy.Weighted.ToralMonodromyCharacters

/-! # Levi Weyl corrections from a placed dual center -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection ToralMonodromy Multiplicative Langlands.GroupScheme

variable {D D' E A B : BasedDatum.{0,0,0}} {Γ Γ' : Type*} [Group Γ] [Group Γ']
  {σ : Γ →* D.datum.Aut} {σ' : Γ' →* D'.datum.Aut} {M : Set D.I} {M' : Set D'.I}
  {Ω : Type} [Group Ω] {L N : PlacedDual D Ω}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem pow_mem_relIndex {G : Type*} [CommGroup G] (U : Subgroup G)
    {Z : Subgroup G} {x : G} (hx : x ∈ Z) : x ^ U.relIndex Z ∈ U :=
  U.pow_relIndex_mem hx

/-- The Weyl correction can be tested on the neutral component of the fixed dual center. -/
theorem InvariantCut.mem_leviWeyl_of_neutral (h : InvariantCut σ M) {w : D.datum.Aut}
    (hw : w.weightEquiv ∈ leviWeyl D Set.univ)
    (hf : ∀ z ∈ dualNeutral D ((originalSystem D σ).center M), dualAction D w z = z) :
    w.weightEquiv ∈ leviWeyl D M := by
  apply h.mem_leviWeyl_of_fixed hw
  intro x hx
  let Z := (originalSystem D σ).center M
  let U := dualNeutral D Z
  let n := U.relIndex Z
  have hn : n ≠ 0 := (neutral_center_finite σ M).relIndex_ne_zero
  have hz : expWeight x ^ n ∈ U := pow_mem_relIndex U ((expWeight_mem_iff σ M x).mpr hx)
  let S := dualStabilizer (expWeight x ^ n)
  have he : expWeight x ^ n ∈ (originalSystem D S.subtype).center ∅ :=
    ⟨fun g => g.property, fun i hi => (Set.notMem_empty i hi).elim⟩
  exact ((expWeight_pow_mem_iff S.subtype ∅ x hn).mp he).1 ⟨w, hf _ hz⟩

namespace DiagramTorusMaps

/-- A placement of the two Levi centers for the cocharacter quotient of a diagram. -/
structure LeviPlacement (T : DiagramTorusMaps D D' E A B)
    (σ : Γ →* D.datum.Aut) (σ' : Γ' →* D'.datum.Aut)
    (M : Set D.I) (M' : Set D'.I) (L N : PlacedDual D Ω) : Prop where
  sub : N.LiesIn L
  agree : L.AgreesOnCenter N
  based : T.θ ∈ basedAutomorphisms D.datum D.base
  torus : N.torus = dualNeutral D (twistFixed D ⟨T.θ, based⟩)
  source : L.fixed ⊓ twistFixed D ⟨T.θ, based⟩ = (originalSystem D σ).center M
  target : N.fixed = ((originalSystem D' σ').center M').map (dualProjection (D := D') (E := D) T.π)

namespace LeviPlacement
variable {T : DiagramTorusMaps D D' E A B} (C : T.LeviPlacement σ σ' M M' L N)
include C

theorem neutral_le : dualNeutral D ((originalSystem D σ).center M) ≤ N.fixed := by
  rw [← C.source]
  have ht : L.fixed ⊓ twistFixed D ⟨T.θ, C.based⟩ ≤ twistFixed D ⟨T.θ, C.based⟩ := inf_le_right
  have h := le_inf ((dualNeutral_le D _).trans (inf_le_left : L.fixed ⊓
    twistFixed D ⟨T.θ, C.based⟩ ≤ L.fixed)) (dualNeutral_mono ht)
  rw [← C.torus, ← PlacedDual.center_inf_fixed C.sub C.agree] at h
  exact h.trans inf_le_right

theorem index_eq : centerIndex ((originalSystem D σ).center M) N.fixed =
    centerIndex L.center N.fixed := by
  have hi : L.center ⊓ N.fixed = (originalSystem D σ).center M ⊓ N.fixed := by
    apply le_antisymm
    · apply le_inf _ inf_le_right
      rw [PlacedDual.center_inf_fixed C.sub C.agree, C.torus, ← C.source]
      exact inf_le_inf le_rfl (dualNeutral_le _ _)
    · apply le_inf _ inf_le_right
      rw [← C.source]
      exact inf_le_left.trans (inf_le_left.trans (by
        rintro z ⟨x, hx, rfl⟩
        exact ⟨x, hx.1, rfl⟩))
  unfold centerIndex
  rw [← Subgroup.inf_relIndex_right L.center, hi, Subgroup.inf_relIndex_right]

theorem elliptic_of_map {U : Type*} [CommGroup U] {Z Z' : Subgroup U}
    (f : U →* DualTorus D) (inj : Function.Injective f)
    (left : Z.map f = L.center) (right : Z'.map f = N.fixed) (he : centerIndex Z Z' ≠ 0) :
    T.LeviElliptic σ σ' M M' := by
  rw [LeviElliptic, ← C.target, C.index_eq, ← left, ← right, centerIndex,
    Subgroup.relIndex_map_map_of_injective _ _ inj]
  exact he

end LeviPlacement
end DiagramTorusMaps

namespace DiagramCoverTori
open GMFamily LocalDuality
variable {F K : Type} [Field F] [Field K] [Algebra F K] {p a h b q r : DiagramPinned F K}
  {X : DiagramCoverTori D p a h b q r}

theorem StarLifts.of_placement (l : X.StarLifts σ Set.univ) (hc : InvariantCut σ M)
    {S : Set p.datum.I} (C : X.maps.LeviPlacement σ p.starImage M S L N) :
    X.StarLifts σ M := by
  intro τ
  obtain ⟨u, w, hw, he⟩ := l τ
  refine ⟨u, w, hc.mem_leviWeyl_of_neutral hw ?_, he⟩
  intro z hz
  have hu : dualAction D (σ u) z = z := (dualNeutral_le D _ hz).1 u
  suffices hfix : dualAction D (w * σ u) z = z by
    rwa [map_mul, MulAut.mul_apply, hu] at hfix
  have ht := C.neutral_le hz
  rw [C.target] at ht
  obtain ⟨t, ht, rfl⟩ := ht
  let j := (pinningStar p.pin τ).val
  have hj : dualAction p.datum j t = t := ht.1 ⟨_, τ, rfl⟩
  apply MonoidHom.ext
  intro y
  have hy : X.π ((w * σ u).coweightEquiv y.toAdd) = j.coweightEquiv (X.π y.toAdd) := by
    apply j.coweightEquiv.symm.injective
    rw [← show X.π ((w * σ u).coweightEquiv.symm ((w * σ u).coweightEquiv y.toAdd)) =
      j.coweightEquiv.symm (X.π ((w * σ u).coweightEquiv y.toAdd)) from he _,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  change t (ofAdd (X.π ((w * σ u).coweightEquiv y.toAdd))) = t (ofAdd (X.π y.toAdd))
  rw [hy]
  exact DFunLike.congr_fun hj (ofAdd (X.π y.toAdd))

end DiagramCoverTori
end Langlands.Endoscopy.Weighted
