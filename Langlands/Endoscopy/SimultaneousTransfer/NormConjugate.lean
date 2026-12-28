import Langlands.Endoscopy.SimultaneousTransfer.NormFamily
import Langlands.Endoscopy.SimultaneousTransfer.StableTransport
import Langlands.Endoscopy.SimultaneousTransfer.RowCohomology

/-! # Rational orbit transport along a norm chart -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme GaloisPointComparison StableRepresentatives
open private RegularSlice.conj_iff from Langlands.Endoscopy.SimultaneousTransfer.StableTransport

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J}
local notation "K" => AlgebraicClosure F
local notation "up" => rationalExtend F (AlgebraicClosure F) G
local notation "GK" => baseChanged F (AlgebraicClosure F) G

/-- The same geometric conjugator takes the first pair to the second pair. -/
def jointConjugate (α : G ≅ G) (p q r s : rationalPoints G) : Prop :=
  ∃ x, (twistK α).conj x (up p) = up r ∧ (twistK α).conj x (up q) = up s

namespace jointConjugate
variable {p q r s : rationalPoints G}

theorem swap (h : jointConjugate α p q r s) : jointConjugate α q p s r := by
  obtain ⟨x, hx, hy⟩ := h
  exact ⟨x, hy, hx⟩

theorem right (h : jointConjugate α p q r s) : geometricConjugate α q s := by
  obtain ⟨x, _, hx⟩ := h
  exact (geometricConjugate_iff _ _ _).mpr ⟨x, hx⟩

end jointConjugate

namespace NormData.SameConjugators
variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {N : NormData α θ}
  {δ ε : rationalPoints H} {p q r s r' s' : rationalPoints G}
  (h : N.SameConjugators δ ε p q)
include h

theorem symm : N.SameConjugators ε δ q p := by
  obtain ⟨x, y, t, u, a, b, c, d⟩ := h
  exact ⟨x, y, u, t, c, d, a, b⟩

theorem move (e : jointConjugate α p q r s) : N.SameConjugators δ ε r s := by
  obtain ⟨x, y, t, u, a, b, c, d⟩ := h
  obtain ⟨z, hr, hs⟩ := e
  simp only [rationalExtend_eq_baseChangeBasePoint] at hr hs
  refine ⟨x * z, y, t, u, ?_, b, ?_, d⟩
  · rw [TwistedSpace.conj_mul, a]; exact hr
  · rw [TwistedSpace.conj_mul, c]; exact hs

variable (m : RegularModel α p) (n : RegularModel α q)
include m n

theorem equations (x y : rationalPoints GK) :
    (twistK α).conj x (up p) = (twistK α).conj y (up p) ↔
    (twistK α).conj x (up q) = (twistK α).conj y (up q) := by
  rw [RegularSlice.conj_iff, RegularSlice.conj_iff (twistK α) (up q)]
  change (twistK α).conj _ (up p) = up p ↔ (twistK α).conj _ (up q) = up q
  rw [conj_eq_self_iff, conj_eq_self_iff, ← mem_endomorphismFixedSubgroup,
    ← mem_endomorphismFixedSubgroup, FiniteOrderFixed.endomorphismFixedSubgroup_baseChange,
    FiniteOrderFixed.endomorphismFixedSubgroup_baseChange, h.fixed_source m n]

theorem conjugation_iff (e : jointConjugate α p q r s) (e' : jointConjugate α p q r' s')
    (g : rationalPoints G) :
    (rationalTwist α).conj g r = r' ↔ (rationalTwist α).conj g s = s' := by
  obtain ⟨x, hx, hy⟩ := e
  obtain ⟨x', hx', hy'⟩ := e'
  have he : Function.Injective (up) := ext_injective
  rw [← he.eq_iff, ← he.eq_iff (a := (rationalTwist α).conj g s),
    conj_ext, conj_ext, ← hx, ← hx', ← hy, ← hy', ← TwistedSpace.conj_mul,
    ← TwistedSpace.conj_mul]
  exact h.equations m n _ _

variable [CharZero F]

/-- Rationality of a geometric conjugate is the same at the two parameters. -/
theorem transport (hr : geometricConjugate α p r) : ∃! s, jointConjugate α p q r s := by
  obtain ⟨x, hx⟩ := (geometricConjugate_iff _ _ _).mp hr
  have fix : ∀ σ, rationalConjugate F K G σ ((twistK α).conj x (up q)) =
      (twistK α).conj x (up q) := by
    intro σ
    rw [gal_conj, rationalConjugate_rationalExtend, ← h.equations m n,
      conj_gal_eq α hx σ, hx]
  obtain ⟨s, hs⟩ := TorusTransporter.exists_rationalExtend_of_fixed F K (G := G) _ fix
  refine ⟨s, ⟨x, hx, hs.symm⟩, ?_⟩
  rintro s' ⟨z, hz, hz'⟩
  apply ext_injective
  exact hz'.symm.trans (((h.equations m n z x).mp (hz.trans hx.symm)).trans hs.symm)

end NormData.SameConjugators

namespace NormData.SameConjugators
variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [LocallyOfFiniteType G.X.hom]
  [CharZero F] {N : NormData α θ} {E : Auxiliary θ φ} {d e : N.rows E}
  {p q : Regular α}
  (h : N.SameConjugators (E.project d.val.val) (E.project e.val.val) p.val q.val)
include h

omit [LocallyOfFiniteType G.X.hom] [CharZero F] in
theorem first_mem : p.val ∈ N.locus E d.val := by
  obtain ⟨x, y, t, _, a, b, _, _⟩ := h
  exact ⟨d.property, p.property, t, x, y, a, b⟩

theorem exists_locusEquiv :
    ∃ f : ↥(N.locus E d.val) ≃ ↥(N.locus E e.val),
      ∀ z, jointConjugate α p.val q.val z.val (f z).val := by
  obtain ⟨m⟩ := p.property
  obtain ⟨n⟩ := q.property
  have hp := N.locus_eq_geometric E d (h.first_mem (d := d) (e := e))
  have hq := N.locus_eq_geometric E e (h.symm.first_mem (d := e) (e := d))
  have toGeo {a : rationalPoints G} (ha : a ∈ N.locus E d.val) :
      geometricConjugate α p.val a := by rw [hp] at ha; exact ha
  have fromGeo {b : rationalPoints G} (hb : b ∈ N.locus E e.val) :
      geometricConjugate α q.val b := by rw [hq] at hb; exact hb
  have ht (z : ↥(N.locus E d.val)) :
      ∃ w : ↥(N.locus E e.val), jointConjugate α p.val q.val z.val w.val := by
    obtain ⟨w, hw, _⟩ := h.transport m n (toGeo z.property)
    exact ⟨⟨w, by rw [hq]; exact hw.right⟩, hw⟩
  choose f hf using ht
  have hi : Function.Injective f := by
    intro z z' he
    have e' := (hf z').swap
    rw [← he] at e'
    exact Subtype.ext ((h.symm.transport n m (fromGeo (f z).property)).unique (hf z).swap e')
  have hs : Function.Surjective f := by
    intro w
    obtain ⟨z, hz, _⟩ := h.symm.transport n m (fromGeo w.property)
    have hmem : z ∈ N.locus E d.val := by rw [hp]; exact hz.right
    refine ⟨⟨z, hmem⟩, Subtype.ext ?_⟩
    exact (h.transport m n (toGeo hmem)).unique (hf ⟨z, hmem⟩) hz.swap
  exact ⟨Equiv.ofBijective f ⟨hi, hs⟩, hf⟩

end NormData.SameConjugators
end Langlands.Endoscopy.SimultaneousTransfer
