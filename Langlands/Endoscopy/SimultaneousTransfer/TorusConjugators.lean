import Langlands.Endoscopy.SimultaneousTransfer.CentralizerTorus

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.RegularModel
open Langlands.GroupScheme GaloisPointComparison LocalDuality StableRepresentatives

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {p q : rationalPoints G} {m : RegularModel α p}

local notation "K" => AlgebraicClosure F
local notation "Γ" => (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
local notation "bc" => GroupScheme.baseChange (baseMap F (AlgebraicClosure F))
local notation "up" => rationalExtend F K G
local notation "gal" => rationalConjugate F K
local notation "C" => baseChangeCoeffEquiv F K
local notation "I" => rationalPoints.map (CategoryTheory.Functor.map (bc) m.i)
local notation "Zc" => TwistedConjugacy.Cocycle Γ (m.Z.affinePoints (CommAlgCat.of F K))

theorem RepresentsClass.iff_neutral [CharZero F] [IsAffineHom G.X.hom]
    {a : m.ClassKernel} (h : m.RepresentsClass q a) :
    a.val = (1 : TorusH1 F K m.full) ↔ ∃ g, (rationalTwist α).conj g p = q := by
  have h1 : ∃ b : m.ClassKernel, m.RepresentsClass p b ∧ b.val = (1 : TorusH1 F K m.full) := by
    have hneutral : (schemeH1Map F K m.i (1 : TorusH1 F K m.full)).val =
        TwistedConjugacy.neutral _ _ :=
      congrArg (Quotient.mk _) (Subtype.ext (funext fun _ =>
        map_one (affinePointsTarget m.Z m.i (CommAlgCat.of F K))))
    refine ⟨⟨(1 : TorusH1 F K m.full), hneutral⟩,
      ⟨1, ⟨fun _ => 1, by intros; simp⟩, twistedSpace_conj_one _ _, rfl, fun σ => ?_⟩, rfl⟩
    change I ((C m.Z).symm 1) = _
    rw [map_one, map_one, inv_one, map_one, one_mul]
  obtain ⟨b, hb, h1⟩ := h1
  constructor
  · intro ha
    have he : a = b := Subtype.ext (ha.trans h1.symm)
    exact hb.conjugate (he ▸ h)
  · rintro ⟨g, hg⟩
    have ht := hb.translate g
    rw [hg] at ht
    exact (congrArg Subtype.val (h.unique ht)).trans h1

namespace EnclosingTorus
variable (E : m.EnclosingTorus)

local notation "TK" => rationalPoints (baseChanged F K E.T.toGrp)
local notation "J" => rationalPoints.map (CategoryTheory.Functor.map (bc) (CommGroupScheme.groupHom E.j))
local notation "L" => rationalPoints.map (CategoryTheory.Functor.map (bc) E.t)

/-- Points obtained by conjugating the base point over the algebraic closure
by elements of this particular torus. -/
def orbit : Set (rationalPoints G) :=
  {q | ∃ t : TK, (twistK α).conj (L t) (up p) = up q}

private theorem incl (z : rationalPoints (baseChanged F K m.Z)) : L (J z) = I z := by
  rw [← E.fac, Functor.map_comp]
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

private theorem coboundary (t : TK) (c : Zc) :
    (∀ σ, I ((C m.Z).symm (c.val σ)) = L t * gal G σ (L t)⁻¹) ↔
      ∀ σ, m.Z.affinePointsTarget (CommGroupScheme.groupHom E.j) (CommAlgCat.of F K) (c.val σ) =
        C E.T.toGrp t * σ • (C E.T.toGrp t)⁻¹ := by
  have : Mono E.t.hom.hom := E.maximal.2.1.mono_overHom
  apply forall_congr'
  intro σ
  have hgal : gal G σ (L t⁻¹) = L (gal E.T.toGrp σ t⁻¹) :=
    rationalConjugate_naturality F K E.t σ t⁻¹
  rw [← E.incl, ← map_inv (L) t, hgal, ← map_mul (L), (map_injective E.t).eq_iff,
    ← (C E.T.toGrp).injective.eq_iff, baseChangeCoeffEquiv_map,
    show (C m.full.toGrp) ((C m.Z).symm (c.val σ)) = c.val σ from
      (C m.Z).apply_symm_apply _,
    map_mul, baseChangeCoeffEquiv_rationalConjugate, map_inv]
  rfl

/-- A class represented by a point in this orbit becomes trivial in the torus. -/
theorem trivial_of_mem {a : m.ClassKernel} (h : m.RepresentsClass q a) (hq : q ∈ E.orbit) :
    torusH1Map F K E.j a.val = 1 := by
  obtain ⟨t, ht⟩ := hq
  obtain ⟨x, c, hx, hc, he⟩ := h
  have hfix : (twistK α).conj (x * (L t)⁻¹) (up p) = up p := by
    rw [TwistedSpace.conj_mul, hx, ← ht, ← TwistedSpace.conj_mul, mul_inv_cancel,
      twistedSpace_conj_one]
  obtain ⟨s, hs⟩ := mem_range_of_fixed m.represents _ ((conj_eq_self_iff α p _).mp hfix)
  have hx' : L (J s * t) = x := by rw [map_mul, E.incl, hs, inv_mul_cancel_right]
  rw [← hx'] at he
  apply Subtype.ext
  symm
  change TwistedConjugacy.neutral _ _ = mapH1 _ _ a.val.val
  rw [← hc]
  apply Quotient.sound
  refine ⟨(C E.T.toGrp (J s * t))⁻¹, fun σ => ?_⟩
  change m.Z.affinePointsTarget (CommGroupScheme.groupHom E.j) (CommAlgCat.of F K) (c.val σ) =
    (C E.T.toGrp (J s * t))⁻¹⁻¹ * 1 * σ • (C E.T.toGrp (J s * t))⁻¹
  rw [inv_inv, mul_one]
  exact (E.coboundary _ c).mp he σ

/-- Descent of a conjugate formed with a torus coboundary. -/
theorem exists_mem [CharZero F] [IsAffineHom G.X.hom] (a : TorusH1 F K m.full)
    (ha : torusH1Map F K E.j a = 1) :
    ∃ b : m.ClassKernel, b.val = a ∧ ∃ q ∈ E.orbit, m.RepresentsClass q b := by
  obtain ⟨c, _, hc⟩ := a.property
  have h := congrArg Subtype.val ha.symm
  change TwistedConjugacy.neutral _ _ = mapH1 _ _ a.val at h
  rw [← hc] at h
  obtain ⟨u, hu⟩ := Quotient.exact h
  obtain ⟨t, ht⟩ := (C E.T.toGrp).surjective u⁻¹
  let x := L t
  have he : ∀ σ, I ((C m.Z).symm (c.val σ)) = x * gal G σ x⁻¹ := by
    apply (E.coboundary t c).mpr
    intro σ
    rw [ht, inv_inv]
    exact (hu σ).trans (by rw [mul_one])
  have hneutral : (schemeH1Map F K m.i a).val = TwistedConjugacy.neutral _ _ := by
    rw [← E.fac, ← schemeH1Map_comp]
    change (schemeH1Map F K E.t (torusH1Map F K E.j a)).val = _
    rw [ha]
    exact congrArg (Quotient.mk _) (Subtype.ext (funext fun _ =>
      map_one (affinePointsTarget E.T.toGrp E.t (CommAlgCat.of F K))))
  have hfixed (σ : Γ) : gal G σ ((twistK α).conj x (up p)) = (twistK α).conj x (up p) := by
    have hs : (twistK α).conj (x * gal G σ x⁻¹) (up p) = up p := by
      rw [← he, conj_eq_self_iff]
      apply (mem_endomorphismFixedSubgroup _ _).mp
      rw [FiniteOrderFixed.endomorphismFixedSubgroup_baseChange, ← m.represents.2,
        ← SubgroupFunctor.range_baseChangeHom]
      exact SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩
    rw [gal_conj, rationalConjugate_rationalExtend]
    exact (congrArg ((twistK α).conj (gal G σ x)) hs.symm).trans (by
      rw [← TwistedSpace.conj_mul, map_inv, mul_assoc, inv_mul_cancel, mul_one])
  obtain ⟨q, hq⟩ := TorusTransporter.exists_rationalExtend_of_fixed F K (G := G) _ hfixed
  exact ⟨⟨a, hneutral⟩, rfl, q, ⟨t, hq.symm⟩, x, c, hq.symm, hc, he⟩

end EnclosingTorus
end Langlands.Endoscopy.SimultaneousTransfer.RegularModel
