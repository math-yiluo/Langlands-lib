import Langlands.Endoscopy.Real.ProductRealRotationInvariant
import Langlands.Endoscopy.Real.RealEllipticOrdinary

/-! # The sign pairing on real conjugacy classes of elliptic rotations -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle
open EvenOrthogonal (Half full)

variable {s : Shape} {m : ℕ} {d : ℝˣ} {z r : PairSigns m} {e : Chart d z}
  {hn : s.NO = 2 * (m + 1)} {E : ComplexChart e} {a : Torus s} {δ γ : full m d} {b c : Points m}

/-- The class of an arbitrary conjugator cocycle. -/
def IsRotationInvariant.ordinaryClass (h : IsRotationInvariant hn E a δ b) : Ordinary.H1 m :=
  Ordinary.classOf m ⟨b,Ordinary.mem_cycles.mpr h.cycle⟩

theorem IsRotationInvariant.class_eq (h : IsRotationInvariant hn E a δ b)
    (ha : StrongRotation (coords a)) (hr : RotationMark hn E a δ r) :
    h.ordinaryClass = Ordinary.signEquiv m (r / z) := by
  rw [ordinaryClass,eq_comm,Ordinary.signEquiv_eq]
  exact (hr.invariant_iff ha).mp h

theorem IsRotationInvariant.class_eq_iff (h : IsRotationInvariant hn E a δ b)
    (h' : IsRotationInvariant hn E a γ c) (ha : StrongRotation (coords a)) :
    h.ordinaryClass = h'.ordinaryClass ↔ SOConjugate δ γ := by
  rw [h.conjugate_iff h' ha,ordinaryClass,ordinaryClass,Ordinary.classOf_eq]

/-- Diagonal fixed signs in the dual torus. -/
def diagonalSigns (m : ℕ) : ℤˣ →* PairSigns m where
  toFun u _ := u
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev RotationDual (m : ℕ) := PairSigns m ⧸ (diagonalSigns m).range

def toRotationDual (m : ℕ) : PairSigns m →* RotationDual m := QuotientGroup.mk' _

/-- Equal signatures give the same value on every scalar sign. -/
theorem signLabel_diagonal (hr : positivePlanes r = positivePlanes z) (u : ℤˣ) :
    signLabel m r (diagonalSigns m u) = signLabel m z (diagonalSigns m u) := by
  let e : {i // r i = 1} ≃ {i // z i = 1} := Fintype.equivOfCardEq hr
  change (∏ i, if r i = 1 then 1 else ellipticSigns m (diagonalSigns m u) i) =
    ∏ i, if z i = 1 then 1 else ellipticSigns m (diagonalSigns m u) i
  apply Fintype.prod_equiv e.extendSubtype
  intro i
  by_cases hi : r i = 1
  · rw [ite_eq_left hi,ite_eq_left (e.extendSubtype_mem i hi)]
  · rw [ite_eq_right hi,ite_eq_right (e.extendSubtype_not_mem i hi)]
    rfl

/-- The character of the dual signs modulo scalars defined by the relative signs. -/
def rotationLabel (r : RotationSigns z) : RotationDual m →* ℂˣ :=
  QuotientGroup.lift _ (signLabel m (r.val / z)) (by
    rintro _ ⟨u,rfl⟩
    rw [MonoidHom.mem_ker,map_div,MonoidHom.div_apply,signLabel_diagonal r.property,div_self'])

theorem rotationLabel_apply (r : RotationSigns z) (t : PairSigns m) :
    rotationLabel r (toRotationDual m t) = signLabel m (r.val / z) t := rfl

theorem rotationLabel_injective (z : PairSigns m) :
    Function.Injective (rotationLabel (z := z)) := by
  intro r q h
  have he : r.val / z = q.val / z := signLabel_injective m (MonoidHom.ext fun t => by
    rw [← rotationLabel_apply,← rotationLabel_apply,h])
  rw [div_eq_mul_inv,div_eq_mul_inv] at he
  exact Subtype.ext (mul_right_cancel he)

theorem IsRotationInvariant.pairing_eq (h : IsRotationInvariant hn E a δ b)
    (ha : StrongRotation (coords a)) (hr : RotationMark hn E a δ r) (t : PairSigns m) :
    Ordinary.pairing m h.ordinaryClass t = rotationLabel ⟨r,hr.signature⟩ (toRotationDual m t) := by
  rw [h.class_eq ha hr,Ordinary.pairing_signEquiv,rotationLabel_apply]

/-- Compare with the sign restriction of the opposite-component pairing. -/
theorem IsRotationInvariant.opposite_eq (h : IsRotationInvariant hn E a δ b)
    (ha : StrongRotation (coords a)) (hr : RotationMark hn E a δ r)
    {P : EllipticPairing.Pairing m} (hP : EllipticPairing.Normalized P) (t : PairSigns m) :
    EllipticPairing.opposite P t (r / z) 0 1 = Ordinary.pairing m h.ordinaryClass t := by
  rw [h.class_eq ha hr,Ordinary.opposite_eq hP]

/-- Pairing the cocycle of a conjugator with a dual sign class, without any choice of mark. -/
def IsRotationInvariant.character (h : IsRotationInvariant hn E a δ b)
    (ha : StrongRotation (coords a)) : RotationDual m →* ℂˣ :=
  QuotientGroup.lift _ (Ordinary.pairing m h.ordinaryClass) (by
    obtain ⟨q,hq⟩ := rotationMark_of_geometric hn E ha h.geometric
    rintro _ ⟨u,rfl⟩
    rw [MonoidHom.mem_ker,h.class_eq ha hq,Ordinary.pairing_signEquiv,map_div,
      MonoidHom.div_apply,signLabel_diagonal hq.signature,div_self'])

theorem IsRotationInvariant.character_apply (h : IsRotationInvariant hn E a δ b)
    (ha : StrongRotation (coords a)) (t : PairSigns m) :
    h.character ha (toRotationDual m t) = Ordinary.pairing m h.ordinaryClass t := rfl

theorem IsRotationInvariant.character_eq (h : IsRotationInvariant hn E a δ b)
    (ha : StrongRotation (coords a)) (hr : RotationMark hn E a δ r) :
    h.character ha = rotationLabel ⟨r,hr.signature⟩ := by
  apply MonoidHom.ext
  intro t
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (diagonalSigns m).range t
  exact h.pairing_eq ha hr u

theorem IsRotationInvariant.character_eq_iff (h : IsRotationInvariant hn E a δ b)
    (h' : IsRotationInvariant hn E a γ c) (ha : StrongRotation (coords a)) :
    h.character ha = h'.character ha ↔ SOConjugate δ γ := by
  obtain ⟨r,hr⟩ := rotationMark_of_geometric hn E ha h.geometric
  obtain ⟨q,hq⟩ := rotationMark_of_geometric hn E ha h'.geometric
  rw [h.character_eq ha hr,h'.character_eq ha hq,(rotationLabel_injective z).eq_iff,
    hr.conjugate_iff ha.1 hq,← Subtype.val_inj]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
