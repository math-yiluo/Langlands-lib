import Langlands.GroupScheme.OrbitGerbe
import Langlands.GroupScheme.TorsorTwistDescent
import Langlands.GroupScheme.TrivialTorsor
import Langlands.GroupScheme.SchemeAction
import Langlands.GroupScheme.SchemeActionOfPointLaws

/-! # Induction of a torsor from the stabilizer of a section -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.FppfTorsor

variable {S : Scheme.{u}} {H G : GroupScheme S} {Z : Over S} [ModObj G.X Z]
  (k : H ⟶ G) (y : 𝟙_ (Over S) ⟶ Z)

/-- The universal property of the quotient object induced by an `H`-torsor. -/
structure OrbitPresentation (Q : FppfTorsor H) where
  A : QuotientObject G Z
  j : Q.X ⟶ A.P.X
  isFrame : IsFrameMap k y Q A j
  extend : ∀ (B : QuotientObject G Z) (i : Q.X ⟶ B.P.X), IsFrameMap k y Q B i →
    ∃! f : A ⟶ B, j ≫ f.e.iso.hom = i

namespace OrbitPresentation

@[instance_reducible] private def rightInverse (G : GroupScheme S) : SchemeAction G G.X :=
  schemeActionOfPointLaws (snd G.X G.X * (fst G.X G.X)⁻¹)
    (by
      intro T x
      rw [MonObj.comp_mul, lift_snd, GrpObj.comp_inv, lift_fst, inv_one, mul_one])
    (by
      intro T g h x
      simp only [MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd, mul_inv_rev,
        mul_assoc])

private theorem rightInverse_act {T : Over S} (h : T ⟶ H.X) (g : T ⟶ G.X) :
    ((rightInverse G).restrict k).act h g = g * (h ≫ k.hom.hom)⁻¹ := by
  rw [SchemeAction.restrict_act]
  change lift _ g ≫ (snd G.X G.X * (fst G.X G.X)⁻¹) = _
  rw [MonObj.comp_mul, lift_snd, GrpObj.comp_inv, lift_fst]

variable [Smooth G.X.hom]

private def orbit : (trivial G).EquivariantMap Z where
  hom := (𝟙 G.X) • (toUnit G.X ≫ y)
  equivariant := by
    intro T g r
    change (g * r) ≫ _ = _
    simp only [ModObj.comp_smul, Category.comp_id, ← Category.assoc, comp_toUnit, mul_smul]

private theorem apply_orbit {T : Over S} (g : T ⟶ G.X) :
    g ≫ (orbit (G := G) y).hom = g • (toUnit T ≫ y) := by
  change g ≫ ((𝟙 G.X) • (toUnit G.X ≫ y)) = _
  rw [ModObj.comp_smul, Category.comp_id, ← Category.assoc, comp_toUnit]

variable {k y} {Q : FppfTorsor H} [ModObj H.X (trivial G).X]
  (D : TwistedTorsor Q (trivial G))
  (hr : ∀ {T : Over S} (h : T ⟶ H.X) (r : T ⟶ (trivial G).X),
    h • r = r * (h ≫ k.hom.hom)⁻¹)

private def entry : Q.X ⟶ D.Q.X := lift (𝟙 Q.X) (1 : Q.X ⟶ G.X) ≫ D.q

private theorem comp_entry {T : Over S} (t : T ⟶ Q.X) :
    t ≫ entry D = lift t (1 : T ⟶ G.X) ≫ D.q := by
  rw [entry, comp_lift_assoc, Category.comp_id, MonObj.comp_one]

private theorem orbit_translate {T : Over S} (t : T ⟶ Q.X) (g : T ⟶ G.X) :
    lift t g ≫ D.q = g • (t ≫ entry D) := by
  rw [comp_entry]
  exact (congrArg (fun v : T ⟶ G.X => lift t v ≫ D.q) (mul_one g).symm).trans
    (D.equivariant g t (1 : T ⟶ G.X))

include hr in
private theorem equivariant_entry {T : Over S} (h : T ⟶ H.X) (t : T ⟶ Q.X) :
    (h • t) ≫ entry D = (h ≫ k.hom.hom) • (t ≫ entry D) := by
  have he := D.invariant h t (h ≫ k.hom.hom)
  rw [hr, mul_inv_cancel] at he
  rw [comp_entry, ← orbit_translate]
  exact he

include hr in
private theorem invariant_orbit (hk : IsOrbitStabilizer k y)
    {T : Over S} (h : T ⟶ H.X) (r : T ⟶ (trivial G).X) :
    (h • r) ≫ (orbit (G := G) y).hom = r ≫ (orbit (G := G) y).hom := by
  have he := (hk.2 (h ≫ k.hom.hom)).mpr ⟨h, rfl⟩
  rw [hr, apply_orbit, apply_orbit, mul_smul, inv_smul_eq_iff.mpr he.symm]

include hr in
private theorem extend_entry (a₀ : D.Q.EquivariantMap Z)
    (ha : IsFrameMap k y Q ⟨D.Q, a₀⟩ (entry D))
    (B : QuotientObject G Z) (i : Q.X ⟶ B.P.X) (hi : IsFrameMap k y Q B i) :
    ∃! f : (⟨D.Q, a₀⟩ : QuotientObject G Z) ⟶ B, entry D ≫ f.e.iso.hom = i := by
  let a : Q.X ⊗ G.X ⟶ B.P.X := snd Q.X G.X • (fst Q.X G.X ≫ i)
  have h {T : Over S} (t : T ⟶ Q.X) (g : T ⟶ G.X) :
      lift t g ≫ a = g • (t ≫ i) := by
    rw [show a = snd Q.X G.X • (fst Q.X G.X ≫ i) from rfl, ModObj.comp_smul,
      lift_snd, lift_fst_assoc]
  obtain ⟨b, hb, _⟩ := D.existsUnique_equivariant a (by
    intro T u t g
    rw [hr, h, h, hi.equivariant, ← mul_smul, inv_mul_cancel_right]) (by
    intro T g t r
    change lift t (g * r) ≫ a = _
    rw [h, h, mul_smul])
  have he : entry D ≫ b.hom = i := by
    rw [entry, Category.assoc, hb, h, Category.id_comp, one_smul]
  have hc : b.hom ≫ B.a.hom = a₀.hom := by
    apply D.isTwist.hom_ext
    intro T t g
    have hf : entry D ≫ a₀.hom = toUnit Q.X ≫ y := ha.frame
    rw [← Category.assoc D.q b.hom, hb, ← Category.assoc, h, B.a.equivariant,
      ← Category.assoc (lift t g) D.q, orbit_translate, a₀.equivariant,
      Category.assoc, Category.assoc, hi.frame, hf]
  refine ⟨⟨b.toHom, hc⟩, he, ?_⟩
  intro f hf
  apply QuotientObject.Hom.ext
  apply Hom.ext
  apply Iso.ext
  change f.e.iso.hom = b.hom
  apply D.isTwist.hom_ext
  intro T t g
  rw [← Category.assoc, ← Category.assoc, orbit_translate, f.e.equivariant, b.equivariant,
    Category.assoc, Category.assoc, hf, he]

omit [ModObj H.X (trivial G).X] in
/-- Extend the structure group, and descend the orbit of the fixed point.
The resulting quotient object represents maps to frames. -/
theorem nonempty_of_twist (twist : TwistedTorsorStatement.{u})
    [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]
    (hk : IsOrbitStabilizer k y) (P : FppfTorsor H) :
    Nonempty (OrbitPresentation k y P) := by
  let : ModObj H.X (trivial G).X := (rightInverse G).restrict k
  have hr' {T : Over S} (h : T ⟶ H.X) (r : T ⟶ (trivial G).X) :
      h • r = r * (h ≫ k.hom.hom)⁻¹ := rightInverse_act k h r
  obtain ⟨E⟩ := twist P (trivial G) (by
    intro T h g r
    rw [hr', hr']
    exact mul_assoc g r _)
  let a := E.descend (orbit (G := G) y) (invariant_orbit hr' hk)
  have hf : IsFrameMap k y P ⟨E.Q, a⟩ (entry E) := by
    refine ⟨?_, equivariant_entry E hr'⟩
    refine (E.lift_descend (orbit (G := G) y) (invariant_orbit hr' hk)
      (𝟙 P.X) (1 : P.X ⟶ G.X)).trans ?_
    rw [apply_orbit, one_smul]
  exact ⟨⟨⟨E.Q, a⟩, entry E, hf, extend_entry E hr' a hf⟩⟩

end OrbitPresentation

end Langlands.GroupScheme.FppfTorsor
