import Langlands.Stabilization.Elliptic.RegularTransfer
import Langlands.GroupScheme.CocharacterTransport

/-! # Galois twists of isomorphisms of tori over the algebraic closure

For `σ ∈ Aut(F̄/F)` and an isomorphism `f` between base changes to `F̄` of two tori over `F`,
`twistIso σ f` is the base change of `f` along `Spec σ`, read through the canonical descent
identifications of both base changes. The twist intertwines the Galois actions on cocharacters
(`galoisRepresentation_comp_twistIso`), and the twist of an admissible isomorphism is again
admissible (`admissibleVia_twistIso`).
-/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits
open _root_.CategoryTheory.CartesianMonoidalCategory
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type} [Field F]
local notation "K" => AlgebraicClosure F

namespace AdmissibleGaloisTwist

/-- An isomorphism of commutative group schemes, as an isomorphism of group schemes. -/
def groupIso {S : Scheme} {T T' : CommGroupScheme S} (f : T ≅ T') : T.toGrp ≅ T'.toGrp where
  hom := CommGroupScheme.groupHom f.hom
  inv := CommGroupScheme.groupHom f.inv
  hom_inv_id := congrArg Additive.toMul f.hom_inv_id
  inv_hom_id := congrArg Additive.toMul f.inv_hom_id

/-- The twist of a homomorphism of base changes along `b` by a descent datum `a` over `b`: its
base change along `a`, read through the canonical identifications of both base changes. -/
def descentTwist {S S' : Scheme} (b : S' ⟶ S) (a : S' ⟶ S') (ha : a ≫ b = b)
    {H H' : GroupScheme S}
    (φ : (GroupScheme.baseChange b).obj H ⟶ (GroupScheme.baseChange b).obj H') :
    (GroupScheme.baseChange b).obj H ⟶ (GroupScheme.baseChange b).obj H' :=
  (descentBaseChangeIso b a ha H).inv ≫ (GroupScheme.baseChange a).map φ ≫
    (descentBaseChangeIso b a ha H').hom

theorem descentTwist_def {S S' : Scheme} (b : S' ⟶ S) (a : S' ⟶ S') (ha : a ≫ b = b)
    {H H' : GroupScheme S}
    (φ : (GroupScheme.baseChange b).obj H ⟶ (GroupScheme.baseChange b).obj H') :
    descentTwist b a ha φ = (descentBaseChangeIso b a ha H).inv ≫
      (GroupScheme.baseChange a).map φ ≫ (descentBaseChangeIso b a ha H').hom := rfl

/-- The descent twist of an isomorphism of base changes, as an isomorphism. -/
def descentTwistIso {S S' : Scheme} (b : S' ⟶ S) (a : S' ⟶ S') (ha : a ≫ b = b)
    {H H' : GroupScheme S}
    (φ : (GroupScheme.baseChange b).obj H ≅ (GroupScheme.baseChange b).obj H') :
    (GroupScheme.baseChange b).obj H ≅ (GroupScheme.baseChange b).obj H' where
  hom := descentTwist b a ha φ.hom
  inv := descentTwist b a ha φ.inv
  hom_inv_id := by
    rw [descentTwist_def, descentTwist_def]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Functor.map_comp_assoc, φ.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Iso.inv_hom_id]
  inv_hom_id := by
    rw [descentTwist_def, descentTwist_def]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Functor.map_comp_assoc, φ.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Iso.inv_hom_id]

/-- The Galois twist of an isomorphism of tori over the algebraic closure, as an isomorphism
of group schemes: its base change along `Spec σ`, read through the canonical descent
identifications of both tori. -/
def twistGroupIso {T T' : CommGroupScheme (Spec (CommRingCat.of F))} (σ : K ≃ₐ[F] K)
    (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T') :
    (GroupScheme.baseChange (algebraBaseMap F K)).obj T.toGrp ≅
      (GroupScheme.baseChange (algebraBaseMap F K)).obj T'.toGrp :=
  descentTwistIso (algebraBaseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ)
    (H := T.toGrp) (H' := T'.toGrp) (groupIso f)

/-- The Galois twist of an isomorphism of tori over the algebraic closure. -/
def twistIso {T T' : CommGroupScheme (Spec (CommRingCat.of F))} (σ : K ≃ₐ[F] K)
    (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T') :
    (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T' where
  hom := Additive.ofMul (twistGroupIso σ f).hom
  inv := Additive.ofMul (twistGroupIso σ f).inv
  hom_inv_id := congrArg Additive.ofMul (twistGroupIso σ f).hom_inv_id
  inv_hom_id := congrArg Additive.ofMul (twistGroupIso σ f).inv_hom_id

theorem groupHom_twistIso_hom {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (σ : K ≃ₐ[F] K)
    (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T') :
    CommGroupScheme.groupHom (twistIso σ f).hom =
      descentTwist (algebraBaseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ)
        (H := T.toGrp) (H' := T'.toGrp) (CommGroupScheme.groupHom f.hom) := rfl

/-- The Galois action on cocharacters intertwines composition with `f` and composition with
its Galois twist. -/
theorem galoisRepresentation_comp_twistIso {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (σ : K ≃ₐ[F] K)
    (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T')
    (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) :
    cocharacterLattice.galoisRepresentation F K T' σ (ν ≫ f.hom) =
      cocharacterLattice.galoisRepresentation F K T σ ν ≫ (twistIso σ f).hom := by
  change Additive.ofMul (transportCocharacter (algebraBaseMap F K) (galoisBaseMap F K σ)
      (galoisBaseMap_over F K σ) T'.toGrp
      (CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom f.hom)) =
    Additive.ofMul (transportCocharacter (algebraBaseMap F K) (galoisBaseMap F K σ)
      (galoisBaseMap_over F K σ) T.toGrp (CommGroupScheme.groupHom ν) ≫
      CommGroupScheme.groupHom (twistIso σ f).hom)
  congr 1
  simp only [transportCocharacter, groupHom_twistIso_hom, descentTwist_def, Functor.map_comp,
    Category.assoc, Iso.hom_inv_id_assoc]

/-- Dual pullback along the Galois twist of `f`, in terms of dual pullback along `f` and the
Galois actions on the two cocharacter lattices. -/
theorem dualPullback_twistIso {H G : GroupScheme (Spec (CommRingCat.of F))}
    (b : Choice F H) (a : Choice F G) (σ : K ≃ₐ[F] K)
    (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
    (z : TorusDualPoints a) :
    dualPullback b a (twistIso σ f).hom z =
      (dualPullback b a f.hom (z.comp (torusAction a σ).toAddMonoidHom.toMultiplicative)).comp
        (torusAction b σ⁻¹).toAddMonoidHom.toMultiplicative := by
  refine MonoidHom.ext fun v => ?_
  change z (Multiplicative.ofAdd (Multiplicative.toAdd v ≫ (twistIso σ f).hom)) =
    z (Multiplicative.ofAdd (cocharacterLattice.galoisRepresentation F K a.torus σ
      (cocharacterLattice.galoisRepresentation F K b.torus σ⁻¹ (Multiplicative.toAdd v) ≫
        f.hom)))
  rw [galoisRepresentation_comp_twistIso, Representation.self_inv_apply]

section Admissible

variable [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
variable {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

/-- The Galois twist of an admissible isomorphism is admissible: the conjugating element is
changed by lifts of the Galois element to the two L-groups. -/
theorem admissibleVia_twistIso (M : DualModel F G L) (A : EllipticTriple F L)
    {b : Choice F A.H} {a : Choice F G}
    {f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus}
    {x : ComplexGL L.n} (h : AdmissibleVia M A b a f x) (σ : K ≃ₐ[F] K) :
    ∃ x', AdmissibleVia M A b a (twistIso σ f) x' := by
  obtain ⟨ga, hga, hja⟩ := (M.isDual a).2.2.2.2.2 σ
  obtain ⟨gb, hgb, hjb⟩ := (A.model.isDual b).2.2.2.2.2 σ
  have hgb' : ((gb : ComplexGL L.n), σ) ∈ L.group := A.D.le hgb
  have hx : (x, (1 : Gal(AlgebraicClosure F/F))) ∈ L.group := h.1
  refine ⟨ga * x * gb⁻¹, ?_, fun z => ?_⟩
  · have hm := L.group.mul_mem (L.group.mul_mem hga hx) (L.group.inv_mem hgb')
    change (ga * x * gb⁻¹, (1 : Gal(AlgebraicClosure F/F))) ∈ L.group
    convert hm using 1
    ext
    · rfl
    · simp
  · let w : TorusDualPoints a := z.comp (torusAction a σ).toAddMonoidHom.toMultiplicative
    have h2 : x * A.model.embed b (dualPullback b a f.hom w) * x⁻¹ = M.embed a w := h.2 w
    have h3 := hja w
    have h4 : w.comp (torusAction a σ⁻¹).toAddMonoidHom.toMultiplicative = z := by
      refine MonoidHom.ext fun v => ?_
      change z (Multiplicative.ofAdd (torusAction a σ (torusAction a σ⁻¹
        (Multiplicative.toAdd v)))) = z v
      rw [Representation.self_inv_apply]
      rfl
    rw [h4] at h3
    show (ga * x * gb⁻¹) * A.model.embed b (dualPullback b a (twistIso σ f).hom z) *
      (ga * x * gb⁻¹)⁻¹ = M.embed a z
    rw [dualPullback_twistIso, ← hjb]
    calc (ga * x * gb⁻¹) * (gb * A.model.embed b (dualPullback b a f.hom w) * gb⁻¹) *
          (ga * x * gb⁻¹)⁻¹ = ga * (x * A.model.embed b (dualPullback b a f.hom w) * x⁻¹) *
            ga⁻¹ := by group
      _ = M.embed a z := by rw [h2, h3]

end Admissible

end AdmissibleGaloisTwist

end Langlands.Stabilization.Elliptic
