import Langlands.Endoscopy.Weighted.FacetOriginFrobeniusCoords
import Langlands.Endoscopy.Weighted.FacetTestPair
import Langlands.Endoscopy.Weighted.FacetTransporter

/-! # Matching torus points through the tame graded field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open LocalGalois.Separable
open scoped CategoryTheory.MonObj

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}

local notation "K" => SeparableClosure F
local notation "K'" => SeparableClosure L

/-- Nonzero scalars lying in the tame fields with equal leading terms. -/
def MatchedUnit (P : TameGrading B) (Q : TameGrading B') (x : Kˣ) (y : K'ˣ) : Prop :=
  ∃ (a : B.tameField) (b : B'.tameField), x.val = a.val ∧ y.val = b.val ∧
    SameGradedTerm P.graded Q.graded a b

namespace MatchedUnit

variable {x z : (SeparableClosure F)ˣ} {y w : (SeparableClosure L)ˣ}

private theorem leading {a : B.tameField} {b : B'.tameField} (ha : a ≠ 0)
    (h : SameGradedTerm P.graded Q.graded a b) :
    ∃ (s : ℚ) (ma : a ∈ P.graded.piece s) (mb : b ∈ Q.graded.piece s),
      P.graded.val a = s ∧ P.graded.reduce s ⟨a, ma⟩ ≠ 0 ∧
        P.graded.reduce s ⟨a, ma⟩ = Q.graded.reduce s ⟨b, mb⟩ := by
  have hv : P.graded.val a ≠ ⊤ := fun e => ha ((AddValuation.top_iff _).mp e)
  obtain ⟨s, hs⟩ : ∃ s : ℚ, P.graded.val a = s := ⟨_, (WithTop.coe_untop _ hv).symm⟩
  have ma := (P.graded.mem_piece s a).mpr hs.ge
  have mb := (Q.graded.mem_piece s b).mpr (h.1.symm.trans hs).ge
  exact ⟨s, ma, mb, hs, fun e =>
    lt_irrefl _ (lt_of_lt_of_eq ((P.graded.ker_reduce s ⟨a, ma⟩).mp e) hs), h.2 s ma mb⟩

theorem one (P : TameGrading B) (Q : TameGrading B') : MatchedUnit P Q 1 1 :=
  ⟨1, 1, rfl, rfl, SameGradedTerm.of_nonzero one_ne_zero (reduce_one_at_zero P)
    (reduce_one_at_zero Q)⟩

theorem mul (h : MatchedUnit P Q x y) (h' : MatchedUnit P Q z w) :
    MatchedUnit P Q (x * z) (y * w) := by
  obtain ⟨a, b, hx, hy, hab⟩ := h
  obtain ⟨c, d, hz, hw, hcd⟩ := h'
  obtain ⟨s, ma, mb, -, na, ea⟩ := leading (P := P) (Q := Q) (a := a)
    (fun e => Units.ne_zero _ (hx.trans (congrArg Subtype.val e))) hab
  obtain ⟨t, mc, md, -, nc, ec⟩ := leading (P := P) (Q := Q) (a := c)
    (fun e => Units.ne_zero _ (hz.trans (congrArg Subtype.val e))) hcd
  refine ⟨a * c, b * d, by rw [Units.val_mul, hx, hz]; rfl,
    by rw [Units.val_mul, hy, hw]; rfl, ?_⟩
  exact SameGradedTerm.of_nonzero (mul_ne_zero na nc) (P.reduce_mul ma mc)
    ((Q.reduce_mul mb md).trans (congrArg₂ (· * ·) ea.symm ec.symm))

private theorem reduce_inverse (P : TameGrading B) {a : B.tameField} {s : ℚ}
    (ma : a ∈ P.graded.piece s) (ha : P.graded.val a = s) :
    ∃ mi : a⁻¹ ∈ P.graded.piece (-s),
      P.graded.reduce (-s) ⟨a⁻¹, mi⟩ = (P.graded.reduce s ⟨a, ma⟩)⁻¹ := by
  have na : a ≠ 0 := fun e => WithTop.coe_ne_top (ha.symm.trans
    ((AddValuation.top_iff _).mpr e))
  have mi : a⁻¹ ∈ P.graded.piece (-s) := by
    rw [P.graded.mem_piece, AddValuation.map_inv, ha, WithTop.LinearOrderedAddCommGroup.coe_neg]
  refine ⟨mi, eq_inv_of_mul_eq_one_left ?_⟩
  rw [← P.reduce_mul mi ma]
  exact (P.graded.reduce_congr (neg_add_cancel s) (P.graded.mul_mem_piece mi ma)
    ((P.graded.mem_piece _ _).mpr (by simp)) (inv_mul_cancel₀ na)).trans
    (reduce_one_at_zero P)

theorem inv (h : MatchedUnit P Q x y) : MatchedUnit P Q x⁻¹ y⁻¹ := by
  obtain ⟨a, b, hx, hy, hab⟩ := h
  obtain ⟨s, ma, mb, ha, na, ea⟩ := leading (P := P) (Q := Q) (a := a)
    (fun e => Units.ne_zero _ (hx.trans (congrArg Subtype.val e))) hab
  obtain ⟨mi, ei⟩ := reduce_inverse P ma ha
  obtain ⟨mj, ej⟩ := reduce_inverse Q mb (hab.1.symm.trans ha)
  exact ⟨a⁻¹, b⁻¹, by rw [Units.val_inv_eq_inv_val, hx]; rfl,
    by rw [Units.val_inv_eq_inv_val, hy]; rfl,
    SameGradedTerm.of_nonzero (inv_ne_zero na) ei (ej.trans (congrArg Inv.inv ea.symm))⟩

theorem pow (h : MatchedUnit P Q x y) (n : ℕ) : MatchedUnit P Q (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using one P Q
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem zpow (h : MatchedUnit P Q x y) (n : ℤ) : MatchedUnit P Q (x ^ n) (y ^ n) := by
  cases n with
  | ofNat n => simpa using h.pow n
  | negSucc n => simpa [zpow_negSucc] using (h.pow (n + 1)).inv

theorem galois (h : MatchedUnit P Q x y) {τ : TameOperator k}
    {σ : Gal(K/F)} {σ' : Gal(K'/L)} (hσ : τ.RealizedBy B σ) (hσ' : τ.RealizedBy B' σ') :
    MatchedUnit P Q (Units.map σ.toAlgHom.toMonoidHom x)
      (Units.map σ'.toAlgHom.toMonoidHom y) := by
  obtain ⟨a, b, hx, hy, hab⟩ := h
  obtain ⟨ρ, hr, er⟩ := hσ
  obtain ⟨ρ', hr', er'⟩ := hσ'
  refine ⟨ρ a, ρ' b, (congrArg σ hx).trans (er a), (congrArg σ' hy).trans (er' b),
    by rw [P.val_invariant, Q.val_invariant, hab.1], fun s ma mb => ?_⟩
  have ha : a ∈ P.graded.piece s := by rwa [P.graded.mem_piece, P.val_invariant,
    ← P.graded.mem_piece] at ma
  have hb : b ∈ Q.graded.piece s := by rwa [Q.graded.mem_piece, Q.val_invariant,
    ← Q.graded.mem_piece] at mb
  change P.graded.reduce s (P.onPiece ρ s ⟨a, ha⟩) = Q.graded.reduce s (Q.onPiece ρ' s ⟨b, hb⟩)
  rw [P.reduce_onPiece tameEquivariance τ ρ hr, Q.reduce_onPiece tameEquivariance τ ρ' hr',
    hab.2 s ha hb]

/-- An integral matched pair has a common residue, including when it vanishes. -/
theorem reduces (h : MatchedUnit P Q x y) (hx : x.val ∈ sepClosureIntegers F) :
    ∃ z, B.ReducesTo x.val z ∧ B'.ReducesTo y.val z := by
  obtain ⟨a, b, ex, ey, hab⟩ := h
  rw [ex, mem_sepClosureIntegers_iff_addValuation, ← P.val_eq] at hx
  have ma : a ∈ P.graded.piece 0 := by
    rw [P.graded.mem_piece]
    revert hx
    cases P.graded.val a with
    | top => simp
    | coe q => simp
  have mb : b ∈ Q.graded.piece 0 := (Q.graded.mem_piece 0 b).mpr
    (((P.graded.mem_piece _ _).mp ma).trans_eq hab.1)
  have hp := CharP.char_is_prime k (ringChar k)
  have ht : ¬ ringChar k ∣ (0 : ℚ).den := by simp [hp.ne_one]
  refine ⟨P.graded.reduce 0 ⟨a, ma⟩, ?_, ?_⟩
  · rw [ex]
    simpa [TameFrame.power] using OriginCoords.reduces_normalized P ht ⟨a, ma⟩
  · rw [ey, hab.2 0 ma mb]
    simpa [TameFrame.power] using OriginCoords.reduces_normalized Q ht ⟨b, mb⟩

end MatchedUnit

namespace Chart

/-- Every character of the common lattice takes matched values. -/
def MatchedTorus (C : Chart R P) (E : Chart R Q)
    (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (h' : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp K') : Prop :=
  ∀ χ : D.X, MatchedUnit P Q (Lie.characterValue (C.L.weight χ) h)
    (Lie.characterValue (E.L.weight χ) h')

variable {C : Chart R P} {E : Chart R Q}
  {t s : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F)}
  {t' s' : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp (SeparableClosure L)}

theorem MatchedTorus.mul (h : C.MatchedTorus E t t') (g : C.MatchedTorus E s s') :
    C.MatchedTorus E (t * s) (t' * s') := by
  intro χ
  rw [Lie.characterValue, Lie.characterValue, MonObj.mul_comp, MonObj.mul_comp, map_mul, map_mul]
  exact (h χ).mul (g χ)

theorem MatchedTorus.inv (h : C.MatchedTorus E t t') : C.MatchedTorus E t⁻¹ t'⁻¹ := by
  intro χ
  rw [Lie.characterValue, Lie.characterValue, GrpObj.inv_comp, GrpObj.inv_comp, map_inv, map_inv]
  exact (h χ).inv

end Chart
end Langlands.Endoscopy.Weighted.Facet
