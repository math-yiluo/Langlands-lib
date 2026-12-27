import Langlands.Stabilization.Geometric.Descent.IndexedTransport

/-! # Multiplicity of a rational Jordan pair under projection -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

private theorem card_stabilizer_eq {D : Type u} [Group D] {B : Type v}
    (ρ : D →* Equiv.Perm B) {b c : B} (g : D) (hg : ρ g b = c) :
    Nat.card (componentStabilizer ρ b) = Nat.card (componentStabilizer ρ c) := by
  let := MulAction.compHom B ρ
  exact Nat.card_congr (MulAction.stabilizerEquivStabilizer (show c = g • b from hg.symm)).toEquiv

namespace InvariantTerm

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    (X : InvariantTerm.{u,v,w,r} A e) {K : ∀ i, Levels (G.component i).G}
    {hb : UnipotentBoundedStatement.{u}} {hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S}
    {M : UnipotentIndices.Ratios X.D X.l hb hS}
    (N : NormalizedRows M.lifts (X.H.indices S X.l))
    (hc : RationalComponentRatioStatement.{u}) (hK : HyperspecialOutside S (K X.i))
    (hs : BoundedOutside S X.s) (ht : ∀ b, X.d.Transportable (N.lift b))
    (b c : ↥(UnipotentIndices X.H S X.l))

/-- Order of the rational component stabilizer of the normalized label downstairs. -/
def multiplicity : ℕ :=
  Nat.card (componentStabilizer (X.d.rationalAction X.compatible) (N.lift b).label)

theorem multiplicity_ne_zero : (X.multiplicity N b : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Nat.card_pos.ne'

include hK hs ht in
theorem stabilizer_product :
    Nat.card ((X.pairAt hc b).stabilizer S) *
      Nat.card ((X.pairAt hc b).unitStabilizer S q.kernel (K X.i)) = X.multiplicity N b := by
  have h := X.pairAt_unipotentAt N hc b
  rw [X.d.rationalPair_stabilizer hc h, X.d.rationalPair_unitStabilizer hc h,
    X.d.pointStabilizer_eq X.compatible _ (ht b) (N.detects b),
    X.d.pointUnitStabilizer_eq X.compatible _ _ (ht b) (N.detects b),
    X.d.unitStabilizer_eq X.compatible hS hK hs hc]
  exact (q.toCentralExtension.componentQuotient X.i).labelStabilizer_card X.s
    (X.d.rationalAction X.compatible) hc _

include hK hs ht in
theorem multiplicity_eq (h : SameRationalClass q S K ⟨X.i, X.s, X.pairAt hc b⟩
    ⟨X.i, X.s, X.pairAt hc c⟩) : X.multiplicity N b = X.multiplicity N c := by
  obtain ⟨z, hz, hpair⟩ := sameRationalClass_iff.mp h
  have he := (X.d.equivalent_iff hc (X.pairAt_unipotentAt N hc b)
    (X.pairAt_unipotentAt N hc c) z).mp hpair
  have hu := (X.d.unitEquivalent_iff X.compatible (K X.i) _ _ (ht b) (N.detects c)).mp ⟨z, hz, he⟩
  obtain ⟨g, hg⟩ := (X.d.sameUnitOrbit_iff X.compatible hS hK hs hc _ _).mp hu
  exact card_stabilizer_eq _ g hg

include hK hs in
theorem sameRationalClass_of_conjugateAt (g : (G.component X.i).points)
    (l : localLifts q (q.quotientAt S X.i X.s)) (hl : l.val = G.rationalAt S X.i g)
    (hbc : X.d.ConjugateAt l.val (N.lift b) (N.lift c)) :
    SameRationalClass q S K ⟨X.i, X.s, X.pairAt hc b⟩ ⟨X.i, X.s, X.pairAt hc c⟩ := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
  obtain ⟨z, hg⟩ := q.conjugate_of_localLift ⟨_, hS w⟩ l hl
  rw [hl, ← X.d.conjugateBy_iff hc (X.pairAt_unipotentAt N hc b)
    (X.pairAt_unipotentAt N hc c)] at hbc
  refine sameRationalClass_iff.mpr ⟨z, ?_, g, hg, hbc⟩
  apply (q.toCentralExtension.componentQuotient X.i).classStabilizer_le_centralUnits X.s hS hK hs
  rw [mem_classStabilizer, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  exact ⟨g⁻¹, by rwa [inv_inv]⟩

include hK hs ht in
theorem rawMass_eq (a : ℂ) (t : ℂˣ) :
    (X.pairAt hc b).rawMass S q.kernel (K X.i) a t =
      (X.multiplicity N b : ℂ)⁻¹ * invariantWeight (G.component X.i).reductive S (K X.i) X.s *
        a * (t : ℂ) := by
  rw [RationalPair.rawMass, ← X.stabilizer_product N hc hK hs ht b, Nat.cast_mul, mul_inv_rev]
  ring

end InvariantTerm
end Langlands.Stabilization.Geometric.Descent
