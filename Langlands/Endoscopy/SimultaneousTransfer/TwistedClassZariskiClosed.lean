import Langlands.Endoscopy.SimultaneousTransfer.TwistedClassZariskiGeneral
import Langlands.Endoscopy.SimultaneousTransfer.TwistedClassBorelOrbit
import Langlands.GroupScheme.InnerAutomorphism
import Langlands.GroupScheme.HomConjugacy
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # Zariski closedness of quasi-semisimple twisted conjugacy classes

Proof of `TwistedClassZariskiClosedGeneralStatement` and its finite outer order specialization.
The twisted class of `p` is the `G(k)`-saturation
of the `B(k)`-twisted orbit of `p`, which is a right translate of the image of the closed orbit
`{c e(c)⁻¹}` in the solvable group `B`; the saturation of a closed `B`-stable set is closed by
properness of `G/B`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme Langlands.GroupScheme.BorelPointContainment
  Langlands.Endoscopy.SimultaneousTransfer.TwistedClassClosed

/-- Quasi-semisimple twisted conjugacy classes are Zariski closed. -/
theorem twistedClassZariskiClosedGeneral : TwistedClassZariskiClosedGeneralStatement.{u} := by
  intro k _ _ _ G _ _ _ hG θ p hp
  obtain ⟨B, T, i, j, ⟨hi, hj, f, hfj⟩, e, d, h1, h2⟩ := hp
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have : Smooth B.X.hom := hi.smooth
  have : ConnectedSpace B.X.left := hi.connectedSpace
  have : IsClosedImmersion i.hom.hom.left := hi.isClosedSubgroup
  have : IsAffineHom B.X.hom := (Over.w i.hom.hom) ▸ inferInstance
  have : LocallyOfFiniteType B.X.hom := (Over.w i.hom.hom) ▸ inferInstance
  have hf : IsMaximalTorus f :=
    IsMaximalTorus.of_comp hi.isClosedSubgroup (by rw [hfj]; exact hj)
  -- The automorphism `e` of `B` restricts to `d` on the maximal torus.
  have hfe : f ≫ e.hom = d.hom ≫ f := by
    have h3 : (f ≫ e.hom) ≫ i = (d.hom ≫ f) ≫ i := by
      rw [Category.assoc, ← h1, ← Category.assoc, hfj, h2, ← hfj, Category.assoc]
    apply Grp.hom_ext
    apply Over.OverMorphism.ext
    exact (cancel_mono i.hom.hom.left).mp
      (congrArg (fun q : T.toGrp ⟶ G => q.hom.hom.left) h3)
  obtain ⟨YB, hYB, hmemYB⟩ :=
    exists_isClosed_twistedOrbit_of_solvable hi.isSolvableGroupScheme hf e d.hom hfe
  -- `Int(p) ∘ θ` on rational points, and its compatibility with `i` and `e`.
  have hσ : ∀ x : rationalPoints G, x ≫ (adjointAt θ p).hom.hom.hom =
      p * (x ≫ θ.hom.hom.hom) * p⁻¹ := by
    intro x
    change (x ≫ θ.hom.hom.hom) ≫ (G.innerIso p).hom.hom.hom = _
    rw [comp_innerIso_hom, constantPoint_self]
  have hie : ∀ b : rationalPoints B, b ≫ e.hom.hom.hom ≫ i.hom.hom =
      p * (b ≫ i.hom.hom ≫ θ.hom.hom.hom) * p⁻¹ := by
    intro b
    have h1' : i.hom.hom ≫ (adjointAt θ p).hom.hom.hom = e.hom.hom.hom ≫ i.hom.hom := by
      rw [← Grp.comp_hom_hom, h1, Grp.comp_hom_hom]
    rw [← h1', ← Category.assoc, hσ, Category.assoc]
  have hci : ∀ c : rationalPoints B, (c * (c ≫ e.hom.hom.hom)⁻¹) ≫ i.hom.hom =
      (c ≫ i.hom.hom) * p * (c ≫ i.hom.hom ≫ θ.hom.hom.hom)⁻¹ * p⁻¹ := by
    intro c
    rw [MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, hie]
    group
  -- The closed set `Y` whose rational points are the `B(k)`-twisted orbit of `p`.
  let R : G.X ⟶ G.X := 𝟙 G.X * G.constantPoint p⁻¹ G.X
  have hR : ∀ x : rationalPoints G, x ≫ R = x * p⁻¹ := by
    intro x
    simp only [R, MonObj.comp_mul, Category.comp_id, constantPoint_naturality,
      constantPoint_self]
  let Y : Set G.X.left := R.left ⁻¹' (i.hom.hom.left '' YB)
  have hY : IsClosed Y :=
    (i.hom.hom.left.isClosedEmbedding.isClosedMap _ hYB).preimage R.left.continuous
  have hmemY : ∀ y : rationalPoints G, y.left (IsLocalRing.closedPoint k) ∈ Y ↔
      ∃ c : rationalPoints B, y * p⁻¹ = (c * (c ≫ e.hom.hom.hom)⁻¹) ≫ i.hom.hom := by
    intro y
    show R.left (y.left (IsLocalRing.closedPoint k)) ∈ i.hom.hom.left '' YB ↔ _
    rw [← comp_left_apply, hR]
    constructor
    · intro h
      obtain ⟨w, hw, hwy⟩ := exists_rationalPoint_of_mem_image i.hom.hom hYB _ h
      obtain ⟨c, rfl⟩ := (hmemYB w).1 hw
      exact ⟨c, hwy.symm⟩
    · rintro ⟨c, hc⟩
      exact ⟨_, (hmemYB _).2 ⟨c, rfl⟩, by rw [← comp_left_apply, hc]⟩
  have hstable : ∀ (b : rationalPoints B) (y : rationalPoints G),
      y.left (IsLocalRing.closedPoint k) ∈ Y →
      ((b ≫ i.hom.hom)⁻¹ * y * (b ≫ i.hom.hom ≫ θ.hom.hom.hom)).left
        (IsLocalRing.closedPoint k) ∈ Y := by
    intro b y hy
    obtain ⟨c, hc⟩ := (hmemY y).1 hy
    refine (hmemY _).2 ⟨b⁻¹ * c, ?_⟩
    rw [hci] at hc ⊢
    calc (b ≫ i.hom.hom)⁻¹ * y * (b ≫ i.hom.hom ≫ θ.hom.hom.hom) * p⁻¹
        = (b ≫ i.hom.hom)⁻¹ * (y * p⁻¹) * p * (b ≫ i.hom.hom ≫ θ.hom.hom.hom) * p⁻¹ := by
          group
      _ = _ := by
          rw [hc]
          simp only [MonObj.mul_comp, GrpObj.inv_comp]
          group
  -- Saturate along `G(k)`.
  obtain ⟨Z, hZ, hmemZ⟩ := exists_isClosed_twisted_saturation hi θ.hom hY hstable
  refine ⟨Z, hZ, fun y => (hmemZ y).trans ⟨?_, ?_⟩⟩
  · rintro ⟨g, hg⟩
    obtain ⟨c, hc⟩ := (hmemY _).1 hg
    rw [hci] at hc
    refine ⟨(c ≫ i.hom.hom)⁻¹ * g⁻¹, ?_⟩
    show y = ((c ≫ i.hom.hom)⁻¹ * g⁻¹)⁻¹ * p * (((c ≫ i.hom.hom)⁻¹ * g⁻¹) ≫ θ.hom.hom.hom)
    rw [MonObj.mul_comp, GrpObj.inv_comp, GrpObj.inv_comp, Category.assoc]
    calc y = g * (g⁻¹ * y * (g ≫ θ.hom.hom.hom) * p⁻¹) * p * (g ≫ θ.hom.hom.hom)⁻¹ := by
          group
      _ = _ := by
          rw [hc]
          group
  · rintro ⟨h, rfl⟩
    refine ⟨h⁻¹, (hmemY _).2 ⟨1, ?_⟩⟩
    show (h⁻¹)⁻¹ * (h⁻¹ * p * (h ≫ θ.hom.hom.hom)) * (h⁻¹ ≫ θ.hom.hom.hom) * p⁻¹ =
      (1 * (1 ≫ e.hom.hom.hom)⁻¹) ≫ i.hom.hom
    rw [GrpObj.inv_comp, MonObj.one_comp, inv_one, mul_one, MonObj.one_comp]
    group

/-- The finite outer order specialization. -/
theorem twistedClassZariskiClosed : TwistedClassZariskiClosedStatement.{u} := by
  intro k _ _ _ G _ _ _ hG θ _
  exact twistedClassZariskiClosedGeneral k G hG θ

end Langlands.Endoscopy.SimultaneousTransfer
