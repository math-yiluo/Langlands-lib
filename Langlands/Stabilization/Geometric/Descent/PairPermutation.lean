import Langlands.Stabilization.Geometric.Descent.IndexedPairs
import Langlands.Stabilization.Geometric.Descent.RationalNormalization

/-! # Rational conjugation permutes the unipotent indices -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q}
    {i : G.Index} {s g : (G.component i).points} {z : rationalPoints q.kernel.Z.toGrp}
    (hc : RationalComponentRatioStatement.{u})

namespace RationalPair

/-- Moving the pair by a central translation and a rational conjugation returning
its first coordinate to `s` exactly conjugates its unipotent coordinate. -/
theorem exists_move_fixed (p : RationalPair G i s)
    (hg : g⁻¹ * s * g = rationalPoints.map (q.kernel.embed i) z * s) :
    ∃ p' : RationalPair G i s, p'.unipotentAt S = MulAut.conj (G.rationalAt S i g) (p.unipotentAt S) := by
  have he : MulAut.conj g (rationalPoints.map (q.kernel.embed i) z * s) = s := by
    rw [← hg, MulAut.conj_apply]
    group
  have hm : ∃ p' : RationalPair G i (MulAut.conj g (rationalPoints.map (q.kernel.embed i) z * s)),
      p'.unipotentAt S = MulAut.conj (G.rationalAt S i g) (p.unipotentAt S) :=
    ⟨p.move q z g, p.move_unipotentAt (S := S) q z g⟩
  rwa [he] at hm

include hc in
theorem ConjugateBy.reverse {p p' : RationalPair G i s} (h : p.ConjugateBy S g p')
    (hg : g⁻¹ * s * g = rationalPoints.map (q.kernel.embed i) z * s) : p'.ConjugateBy S g⁻¹ p := by
  obtain ⟨t, ht, hu⟩ := h
  have he := SameRationalClass.reverse_conj (q := q) hg
  refine ⟨_, ht.inv.transport hc he, ?_⟩
  rw [← hu, ← MulAut.mul_apply, ← map_mul]
  rw [show G.rationalAt S i g⁻¹ * t⁻¹ * (G.rationalAt S i g⁻¹)⁻¹ *
    G.rationalAt S i g⁻¹ * (t * G.rationalAt S i g) = 1 by rw [map_inv]; group]
  simp

end RationalPair

namespace InvariantTerm

variable {χ : q.globalKernel.Character} {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {e : A.Γ} (X : InvariantTerm.{u,v,w,r} A e) {g : (G.component X.i).points}

theorem existsUnique_conjugateBy
    (hg : g⁻¹ * X.s * g = rationalPoints.map (q.kernel.embed X.i) z * X.s)
    (b : ↥(UnipotentIndices X.H S X.l)) :
    ∃! c, (X.pairAt hc b).ConjugateBy S g (X.pairAt hc c) := by
  obtain ⟨p, hp⟩ := (X.pairAt hc b).exists_move_fixed (S := S) (q := q) hg
  have h := X.existsUnique_pairAt hc p
  simpa only [RationalPair.ConjugateBy, map_one, mul_one, hp, ← MulAut.mul_apply,
    ← map_mul] using h

/-- The permutation characterized by rational conjugation followed by local
conjugation in the connected centralizer. -/
def pairPermutation (hg : g⁻¹ * X.s * g = rationalPoints.map (q.kernel.embed X.i) z * X.s) :
    Equiv.Perm ↥(UnipotentIndices X.H S X.l) :=
  let h := X.existsUnique_conjugateBy hc hg
  let k := X.existsUnique_conjugateBy hc (SameRationalClass.reverse_conj (q := q) hg)
  { toFun b := (h b).choose
    invFun c := (k c).choose
    left_inv b := ((k (h b).choose).choose_spec.2 b ((h b).choose_spec.1.reverse hc hg)).symm
    right_inv c := ((h (k c).choose).choose_spec.2 c (by
      simpa only [inv_inv] using
        (k c).choose_spec.1.reverse hc (SameRationalClass.reverse_conj (q := q) hg))).symm }

theorem pairPermutation_iff (hg : g⁻¹ * X.s * g = rationalPoints.map (q.kernel.embed X.i) z * X.s)
    (b c : ↥(UnipotentIndices X.H S X.l)) : X.pairPermutation hc hg b = c ↔
    (X.pairAt hc b).ConjugateBy S g (X.pairAt hc c) := by
  have h := X.existsUnique_conjugateBy hc hg b
  exact ⟨fun he => he ▸ h.choose_spec.1, fun hp => (h.choose_spec.2 c hp).symm⟩

end InvariantTerm
end Langlands.Stabilization.Geometric.Descent
