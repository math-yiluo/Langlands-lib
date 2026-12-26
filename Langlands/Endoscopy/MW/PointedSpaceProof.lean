import Langlands.Endoscopy.MW.PointedSpace
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.GroupScheme.HomConjugacy

/-! # Changing the origin in a twisted space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer

universe u

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

namespace OriginChange

variable (θ : G ≅ G) (b : rationalPoints G)

lemma adjoint (p : rationalPoints G) :
    adjointAt (adjointAt θ b) p = adjointAt θ (p * b) := by
  apply Iso.ext
  simp only [adjointAt, Iso.trans_hom, innerIso_mul_hom, Category.assoc]

lemma mapPoint {T : Over (Spec (CommRingCat.of F))} (x : T ⟶ G.X) :
    x ≫ (adjointAt θ b).hom.hom.hom =
      G.constantPoint b T * (x ≫ θ.hom.hom.hom) * (G.constantPoint b T)⁻¹ := by
  rw [adjointAt, Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]

lemma mapRat (x : rationalPoints G) : rationalPoints.mapEquiv (adjointAt θ b) x =
    b * rationalPoints.mapEquiv θ x * b⁻¹ := by
  change x ≫ (adjointAt θ b).hom.hom.hom = _
  rw [mapPoint, constantPoint_self]
  rfl

lemma spaceChart : IsSpaceChart θ (adjointAt θ b) (𝟙 G) b (fun _ => Set.univ) := by
  simp only [IsSpaceChart, translateInclusion, Grp.id_hom_hom, Category.comp_id]
  refine ⟨?_, ?_, ?_⟩
  · intro T p
    refine ⟨fun _ => ⟨p * (G.constantPoint b T)⁻¹, inv_mul_cancel_right _ _, ?_⟩,
      fun _ => Set.mem_univ _⟩
    intro y hy
    rw [← hy, mul_inv_cancel_right]
  · intro T U a x
    rw [MonObj.comp_mul, constantPoint_naturality]
  · intro T g x h
    rw [mapPoint]
    simp only [mul_assoc, inv_mul_cancel, mul_one]

lemma adRat : (rationalTwist θ).ad b = rationalPoints.mapEquiv (adjointAt θ b) := by
  apply MulEquiv.ext
  intro x
  apply ((rationalTwist θ).chart b).injective
  change (rationalTwist θ).chart b (((rationalTwist θ).chart b).symm (b * rationalPoints.mapEquiv θ x)) = _
  rw [Equiv.apply_symm_apply, mapRat]
  exact (inv_mul_cancel_right (b * rationalPoints.mapEquiv θ x) b).symm

lemma finiteOrder (h : FiniteGeometricOuterOrder θ) :
    FiniteGeometricOuterOrder (adjointAt θ b) := by
  let B := GroupScheme.baseChange (toAlgebraicClosure F)
  obtain ⟨n, hn, t, ht⟩ := adjointPower.exists_inner h b
  have eq (m : ℕ) : B.map (adjointPower θ b m).hom =
      ((fun e : B.obj G ≅ B.obj G => e ≪≫ B.mapIso (adjointAt θ b))^[m] (Iso.refl _)).hom := by
    induction m with
    | zero => exact B.map_id _
    | succ m ih =>
      unfold adjointPower at *
      rw [Function.iterate_succ_apply', Iso.trans_hom, Functor.map_comp, ih,
        Function.iterate_succ_apply', Iso.trans_hom, Functor.mapIso_hom]
  refine ⟨n, hn, t, Iso.ext ?_⟩
  rw [← eq n]
  exact congrArg Iso.hom ht

lemma order_iff : FiniteGeometricOuterOrder (adjointAt θ b) ↔ FiniteGeometricOuterOrder θ := by
  refine ⟨fun h => ?_, finiteOrder θ b⟩
  have k := finiteOrder _ b⁻¹ h
  rw [adjoint, inv_mul_cancel, show adjointAt θ 1 = θ from
    Iso.ext (by rw [adjointAt, Iso.trans_hom, innerIso_one_hom, Category.comp_id])] at k
  exact k

lemma fixed {T : Over (Spec (CommRingCat.of F))} {z : T ⟶ G.X}
    (hz : z ∈ Subgroup.center (T ⟶ G.X)) :
    z ≫ (adjointAt θ b).hom.hom.hom = z ↔ z ≫ θ.hom.hom.hom = z := by
  rw [mapPoint, mul_inv_eq_iff_eq_mul, ← Subgroup.mem_center_iff.mp hz, mul_right_inj]

lemma fixedCentral (z : rationalPoints G) : FixedCentral (adjointAt θ b) z ↔ FixedCentral θ z := by
  refine and_congr_right fun hc => fixed θ b ?_
  simpa only [constantPoint_self] using hc (Over.mk (𝟙 _))

lemma obstruction (ω : rationalPoints G →* ℂˣ) (h : ∃ z, FixedCentral θ z ∧ ω z ≠ 1)
    (f : rationalPoints G → ℂ)
    (hf : ∀ g x, f ((rationalTwist θ).conj g x) = (ω g : ℂ) * f x) : f = 0 := by
  obtain ⟨z, ⟨hc, hz⟩, hn⟩ := h
  have hz' : z ∈ Subgroup.center (rationalPoints G) := by
    simpa only [constantPoint_self] using hc (Over.mk (𝟙 _))
  funext x
  have eq : (rationalTwist θ).conj z x = x := by
    change z⁻¹ * x * rationalPoints.mapEquiv θ z = x
    rw [hz, mul_assoc, Subgroup.mem_center_iff.mp hz', inv_mul_cancel_left]
  have he := hf z x
  rw [eq] at he
  change f x = 0
  by_contra hne
  exact hn (Units.ext (mul_right_cancel₀ hne (he.symm.trans (one_mul _).symm)))

lemma action {T : Over (Spec (CommRingCat.of F))} (g x : T ⟶ G.X) :
    twistedAction (adjointAt θ b) g x * G.constantPoint b T =
      twistedAction θ g (x * G.constantPoint b T) := by
  rw [twistedAction, mapPoint, twistedAction]
  simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

lemma neutral (x g : GeometricPoints G) :
    InNeutral (adjointAt θ b) x g ↔ InNeutral θ (x * G.constantPoint b _) g := by
  unfold InNeutral
  refine exists_congr fun T => exists_congr fun a => exists_congr fun s =>
    exists_congr fun t => exists_congr fun h => ?_
  simp only [MonObj.comp_mul, constantPoint_naturality, ← action, mul_left_inj]

lemma stableGroup (x : GeometricPoints G) :
    stableCentralizer (adjointAt θ b) x = stableCentralizer θ (x * G.constantPoint b _) := by
  unfold stableCentralizer
  congr 1
  ext g : 1
  exact or_congr (neutral θ b x g) (and_congr_right fun hg => fixed θ b hg)

lemma stable (p q : rationalPoints G) : StableInChart (adjointAt θ b) p q ↔
    StableInChart θ (p * b) (q * b) := by
  unfold StableInChart
  simp only [constantPoint_mul, ← action, mul_left_inj, stableGroup]

lemma conjugation (p q : rationalPoints G) :
    (rationalTwist θ).conj p q = twistedAction θ p⁻¹ q := by
  change p⁻¹ * q * rationalPoints.mapEquiv θ p =
    p⁻¹ * q * (rationalPoints.mapEquiv θ p⁻¹)⁻¹
  rw [map_inv, inv_inv]

lemma conjugation_iff (g p q : rationalPoints G) :
    (rationalTwist (adjointAt θ b)).conj g p = q ↔
      (rationalTwist θ).conj g (p * b) = q * b := by
  have h := action θ b g⁻¹ p
  rw [constantPoint_self] at h
  rw [conjugation, conjugation, ← h, mul_left_inj]

def regularModel {α β : G ≅ G} {p q : rationalPoints G}
    (e : adjointAt α p = adjointAt β q) (m : RegularModel α p) : RegularModel β q where
  Z := m.Z
  i := m.i
  represents := by rw [← e]; exact m.represents
  semisimple := by unfold TwistedSemisimple; rw [← e]; exact m.semisimple
  commutative := m.commutative
  torus := m.torus

end OriginChange

open OriginChange

theorem pointedSpace : PointedSpaceStatement.{u} := by
  intro F _ G θ b
  refine ⟨spaceChart θ b, adRat θ b, order_iff θ b, fixedCentral θ b, ?_, obstruction θ, ?_⟩
  · intro p q
    have e := adjoint θ b p
    refine ⟨conjugation θ p q, e, ?_, ⟨Nonempty.map (regularModel e), Nonempty.map (regularModel e.symm)⟩, ?_, ?_, stable θ b p q⟩
    · unfold TwistedSemisimple
      rw [e]
    · apply Subgroup.ext
      intro g
      exact conjugation_iff θ b g p p
    · exact exists_congr fun g => and_congr_right fun _ => conjugation_iff θ b g p q
  · intro p q
    change p⁻¹ * q * (p ≫ (Iso.refl G).hom.hom.hom) = _
    rw [Iso.refl_hom, Grp.id_hom_hom, Category.comp_id]

end Langlands.Endoscopy.MW
