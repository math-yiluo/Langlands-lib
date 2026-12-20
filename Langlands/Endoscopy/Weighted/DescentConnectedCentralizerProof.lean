import Langlands.Endoscopy.Weighted.DescentConnectedCentralizer
import Langlands.Endoscopy.Weighted.JordanCentralizerProof
import Langlands.Endoscopy.Weighted.JordanLogarithmProof
import Langlands.Endoscopy.Weighted.RegularToralStabilizerProof
import Langlands.Endoscopy.TwistedSpaceChart
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.Torus.Geometry

/-! # The connected centralizer at a descended representative: proof -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField Langlands.AlgebraicGeometry.PointTopology

open LocalDuality GeometricLie

universe v w t s

namespace DescentConnectedCentralizer

section TwistAlgebra

variable {𝔾 : Type*} {Y : Type*} [Group 𝔾]

/-- The automorphism of a conjugate: `ad (g⁻¹ p g) = Int(g⁻¹) ∘ ad p ∘ Int(g)`. -/
theorem ad_conj_apply (B : TwistedSpace 𝔾 Y) (g y : 𝔾) (p : Y) :
    B.ad (B.conj g p) y = g⁻¹ * B.ad p (g * y * g⁻¹) * g := by
  rw [TwistedSpace.conj, B.commute, B.right_eq_left_ad, B.ad_left, B.ad_left]
  simp only [MulEquiv.trans_apply, MulAut.conj_apply]
  rw [map_mul, map_mul, map_inv]
  group

end TwistAlgebra

section Scheme

variable {k : Type} [Field k]

private theorem point_comp {G₁ G₂ G₃ : GroupScheme (Spec (CommRingCat.of k))} (f : G₁ ⟶ G₂)
    (g : G₂ ⟶ G₃) (x : rationalPoints G₁) :
    rationalPoints.map (f ≫ g) x = rationalPoints.map g (rationalPoints.map f x) := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

/-- If `a` represents the fixed points of `f`, then `a ≫ e⁻¹` represents the fixed points of
the transported endomorphism `e ≫ f ≫ e⁻¹`. -/
theorem isRepresentedBy_fixed_conj {A G : GroupScheme (Spec (CommRingCat.of k))}
    {f : G ⟶ G} {a : A ⟶ G} (ha : (endomorphismFixedSubgroup f).IsRepresentedBy a)
    (e : G ≅ G) :
    (endomorphismFixedSubgroup (e.hom ≫ f ≫ e.inv)).IsRepresentedBy (a ≫ e.inv) := by
  have hm := ha.1
  have hhi : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ := by
    rw [← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom]
  have hih : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 _ := by
    rw [← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom]
  refine ⟨?_, ?_⟩
  · rw [Grp.comp_hom_hom]
    infer_instance
  · apply SubgroupFunctor.ext
    intro T
    apply Subgroup.ext
    intro x
    rw [mem_endomorphismFixedSubgroup, SubgroupFunctor.mem_range]
    simp only [Grp.comp_hom_hom]
    have hfix : x ≫ e.hom.hom.hom ≫ f.hom.hom ≫ e.inv.hom.hom = x ↔
        x ≫ e.hom.hom.hom ∈ (endomorphismFixedSubgroup f).carrier T := by
      rw [mem_endomorphismFixedSubgroup]
      constructor
      · intro h
        calc (x ≫ e.hom.hom.hom) ≫ f.hom.hom
            = (x ≫ e.hom.hom.hom ≫ f.hom.hom ≫ e.inv.hom.hom) ≫ e.hom.hom.hom := by
              simp only [Category.assoc, hih, Category.comp_id]
          _ = x ≫ e.hom.hom.hom := by rw [h]
      · intro h
        calc x ≫ e.hom.hom.hom ≫ f.hom.hom ≫ e.inv.hom.hom
            = ((x ≫ e.hom.hom.hom) ≫ f.hom.hom) ≫ e.inv.hom.hom := by
              simp only [Category.assoc]
          _ = x := by rw [h, Category.assoc, hhi, Category.comp_id]
    rw [hfix, ← ha.2, SubgroupFunctor.mem_range]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      rw [← hy, Category.assoc, Category.assoc, hih, Category.comp_id]
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      rw [← Category.assoc, hy, Category.assoc, hhi, Category.comp_id]

variable {G : GroupScheme (Spec (CommRingCat.of k))}

/-- Conjugation of an automorphism by the inner automorphism of a rational point. -/
def conjAut (β : Aut G) (g : rationalPoints G) : Aut G :=
  Aut.of (G.innerIso g ≪≫ β.asIso ≪≫ (G.innerIso g).symm)

/-- The underlying morphism of `conjAut β g`, as a composite read from left to right. -/
theorem conjAut_hom (β : Aut G) (g : rationalPoints G) :
    (conjAut β g).asIso.hom = (G.innerIso g).hom ≫ β.asIso.hom ≫ (G.innerIso g).inv :=
  rfl

/-- On rational points `conjAut β g` acts by `x ↦ g⁻¹ β(g x g⁻¹) g`. -/
theorem rationalPoints_map_conjAut (β : Aut G) (g x : rationalPoints G) :
    rationalPoints.map (conjAut β g).asIso.hom x =
      g⁻¹ * rationalPoints.map β.asIso.hom (g * x * g⁻¹) * g := by
  rw [conjAut_hom, point_comp, point_comp, rationalPoints_map_innerIso,
    rationalPoints_map_innerIso_inv]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]

end Scheme

end DescentConnectedCentralizer

open DescentConnectedCentralizer

/-- The connected centralizer at the descended representative `g⁻¹ δ g`, transported to the
ambient twisted space. -/
theorem descentConnectedCentralizer : DescentConnectedCentralizerStatement.{v, w, t, s} := by
  intro F K _ _ _ _ _ _ _ _ G hG
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  intro hb X H _ _ _ _ B i j r δ ξ g u hj α β hα hβ A _ _ a ha D hD k hk
  let : IsAffineHom D.X.hom := hD.isAffineHom
  let : Smooth D.X.hom := hD.smooth
  intro p x hx Y hYc hY R _ S E e l hl hel C N
  let := rationalAdjointAction D
  -- the automorphism of the conjugate `g⁻¹ δ g` and its fixed group
  have hβ' (y : rationalPoints G) :
      rationalPoints.map (conjAut β g).asIso.hom y = B.ad (B.conj g δ) y := by
    rw [rationalPoints_map_conjAut, hβ, ad_conj_apply]
  have ha' : (endomorphismFixedSubgroup (conjAut β g).asIso.hom).IsRepresentedBy
      (a ≫ (G.innerIso g).inv) :=
    isRepresentedBy_fixed_conj ha (G.innerIso g)
  -- the Lie centralizer of `Y` is a maximal torus, hence connected
  obtain ⟨⟨T, jT, hTmax, hTrep⟩, -⟩ := regularToralStabilizer p x hx Y hYc
  have : Smooth T.toGrp.X.hom := hTmax.1.smooth
  have : IsAffineHom T.toGrp.X.hom := IsClosedSubgroup.isAffineHom hTmax.2.1
  have : ConnectedSpace T.toGrp.X.left := hTmax.1.connectedSpace
  obtain ⟨-, -, hmain⟩ :=
    jordanCentralizer.{0, v, w} F G hG hb B i j r (B.conj g δ) ξ u hj α (conjAut β g) hα hβ'
      D hD k hk Y hY
  have hrange := (hmain A T.toGrp (a ≫ (G.innerIso g).inv) jT ha' hTrep).2 inferInstance
  -- the stabilizer of `Y` is the centralizer of the conjugate
  obtain ⟨_, _, _, _, _, _, hstab⟩ :=
    (jordanLogarithm.{0, v, w} F G hG hb B i j r (B.conj g δ) ξ u hj α hα).2.2 D k hk
  have hfix (d : rationalPoints D) : d ∈ MulAction.stabilizer (rationalPoints D) Y ↔
      rationalPoints.map k d ∈ B.centralizer (B.conj g δ) :=
    (hstab Y hY).2.2 d
  -- the rational points of the neutral fixed group after conjugation by `g⁻¹`
  let f := rationalPoints.map (identityComponentι A ≫ a)
  have hcomp : rationalPoints.map (identityComponentι A ≫ a ≫ (G.innerIso g).inv) =
      (MulAut.conj g⁻¹).toMonoidHom.comp f := by
    ext y
    rw [← Category.assoc, point_comp, rationalPoints_map_innerIso_inv]
    rfl
  rw [hcomp, MonoidHom.range_comp] at hrange
  have he : (MulAut.conj (e g)⁻¹).toMonoidHom.comp e =
      e.comp (MulAut.conj g⁻¹).toMonoidHom := by
    ext y
    change MulAut.conj (e g)⁻¹ (e y) = e (MulAut.conj g⁻¹ y)
    rw [MulAut.conj_apply, MulAut.conj_apply]
    simp only [map_mul, map_inv]
  change (f.range.map e).map (MulAut.conj (e g)⁻¹).toMonoidHom =
    E.centralizer (l (B.conj g δ)) ⊓ (rationalPoints.map k).range.map e
  rw [Subgroup.map_map, he, ← Subgroup.map_map, hrange]
  ext z
  rw [Subgroup.mem_inf, Subgroup.mem_map, Subgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    refine ⟨?_, ⟨rationalPoints.map k d, ⟨d, rfl⟩, rfl⟩⟩
    change E.conj (e (rationalPoints.map k d)) (l (B.conj g δ)) = l (B.conj g δ)
    rw [hel]
    exact congrArg l ((hfix d).mp hd)
  · rintro ⟨hz, _, ⟨d, rfl⟩, rfl⟩
    refine ⟨rationalPoints.map k d, ⟨d, (hfix d).mpr ?_, rfl⟩, rfl⟩
    change E.conj (e (rationalPoints.map k d)) (l (B.conj g δ)) = l (B.conj g δ) at hz
    rw [hel] at hz
    exact hl hz

end Langlands.Endoscopy.Weighted
