import Langlands.Stabilization.Elliptic.RationalTransferSteps
import Langlands.Stabilization.Elliptic.StrongRepresentativeDescent
import Langlands.Stabilization.Elliptic.AdmissibleGaloisTwist

/-! # Rational descent of admissible torus isomorphisms -/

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

namespace AdmissibleDescent

open AdmissibleGaloisTwist

/-- Galois transport of the image of a point under a homomorphism of base changes is the
image of the transported point under the twisted homomorphism. -/
theorem descentBasePoint_comp {S S' : Scheme} (b : S' ⟶ S) (a : S' ⟶ S') (ha : a ≫ b = b)
    {H H' : GroupScheme S} (φ : (GroupScheme.baseChange b).obj H ⟶ (GroupScheme.baseChange b).obj H')
    (y : Over.mk (𝟙 S') ⟶ ((GroupScheme.baseChange b).obj H).X) :
    descentBasePoint b a ha H' (y ≫ φ.hom.hom) =
      descentBasePoint b a ha H y ≫ (descentTwist b a ha φ).hom.hom := by
  rw [descentTwist_def]
  change baseChangeSectionHom a _ (y ≫ φ.hom.hom) ≫
      (descentBaseChangeIso b a ha H').hom.hom.hom =
    (baseChangeSectionHom a _ y ≫ (descentBaseChangeIso b a ha H).hom.hom.hom) ≫ _
  rw [baseChangeSectionHom_naturality, Category.assoc, ← Grp.comp_hom_hom]
  conv_rhs => rw [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id_assoc]

/-- If a homomorphism of base changes takes the base change of a section to the base change of
another section, then so does its twist by a descent datum. -/
theorem descent_fixed_point {S S' : Scheme} (b : S' ⟶ S) (a : S' ⟶ S') (ha : a ≫ b = b)
    {H H' : GroupScheme S}
    (φ : (GroupScheme.baseChange b).obj H ⟶ (GroupScheme.baseChange b).obj H')
    (s : Over.mk (𝟙 S) ⟶ H.X) (s' : Over.mk (𝟙 S) ⟶ H'.X)
    (h : baseChangeSectionHom b H s ≫ φ.hom.hom = baseChangeSectionHom b H' s') :
    baseChangeSectionHom b H s ≫ (descentTwist b a ha φ).hom.hom =
      baseChangeSectionHom b H' s' := by
  have hd := descentBasePoint_comp b a ha φ (baseChangeSectionHom b H s)
  rw [h, StrongDescent.descentBasePoint_baseChangeSectionHom,
    StrongDescent.descentBasePoint_baseChangeSectionHom] at hd
  exact hd.symm

/-- A point equation for a homomorphism of base changes of tori, transported along an equality
with the same homomorphism written between base changes of the underlying group schemes. -/
theorem point_eq_of_groupHom_eq {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (s : rationalPoints T.toGrp) (s' : rationalPoints T'.toGrp)
    (ψ : ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp ⟶
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T').toGrp)
    (ψ' : (GroupScheme.baseChange (algebraBaseMap F K)).obj T.toGrp ⟶
      (GroupScheme.baseChange (algebraBaseMap F K)).obj T'.toGrp)
    (he : ψ = ψ')
    (h : baseChangeSectionHom (algebraBaseMap F K) T.toGrp s ≫ ψ'.hom.hom =
      baseChangeSectionHom (algebraBaseMap F K) T'.toGrp s') :
    baseChangeSectionHom (algebraBaseMap F K) T.toGrp s ≫ ψ.hom.hom =
      baseChangeSectionHom (algebraBaseMap F K) T'.toGrp s' := by
  subst he
  exact h

/-- A rational section stays fixed under Galois transport after composing with the Galois
twist of an isomorphism taking it to another rational section. -/
theorem twistIso_point {T T' : CommGroupScheme (Spec (CommRingCat.of F))} (σ : K ≃ₐ[F] K)
    (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T')
    (s : rationalPoints T.toGrp) (s' : rationalPoints T'.toGrp)
    (h : baseChangeSectionHom (algebraBaseMap F K) T.toGrp s ≫
        (CommGroupScheme.groupHom f.hom).hom.hom =
      baseChangeSectionHom (algebraBaseMap F K) T'.toGrp s') :
    baseChangeSectionHom (algebraBaseMap F K) T.toGrp s ≫
        (CommGroupScheme.groupHom (twistIso σ f).hom).hom.hom =
      baseChangeSectionHom (algebraBaseMap F K) T'.toGrp s' :=
  point_eq_of_groupHom_eq s s' _ _ (groupHom_twistIso_hom σ f)
    (descent_fixed_point (algebraBaseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ)
      (CommGroupScheme.groupHom f.hom) s s' h)

/-- The base change of a represented centralizer of a rational point. -/
theorem isRepresentedBy_baseChange_point {G : GroupScheme (Spec (CommRingCat.of F))}
    (a : Choice F G) (t' : rationalPoints a.torus.toGrp)
    (hcent : (G.pointCentralizer (rationalPoints.map a.inclusion t')).IsRepresentedBy
      a.inclusion) :
    (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).pointCentralizer
      (baseChangeSectionHom (algebraBaseMap F K) G (rationalPoints.map a.inclusion t'))).IsRepresentedBy
        ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) := by
  have hrep := hcent.baseChange (algebraBaseMap F K)
  rw [pointCentralizer_baseChange] at hrep
  change (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).pointCentralizer
    ((baseChangeBasePointsEquiv (algebraBaseMap F K) G).symm
      (toUnit (Over.mk (algebraBaseMap F K)) ≫ rationalPoints.map a.inclusion t'))).IsRepresentedBy
        _ at hrep
  rw [baseChangeBasePointsEquiv_symm_toUnit] at hrep
  exact hrep

/-- A point of the base change commuting with the image of a rational point whose centralizer
is the torus lies in the base change of the torus. -/
theorem exists_torus_point {G : GroupScheme (Spec (CommRingCat.of F))}
    (a : Choice F G) (t' : rationalPoints a.torus.toGrp)
    (hcent : (G.pointCentralizer (rationalPoints.map a.inclusion t')).IsRepresentedBy
      a.inclusion)
    (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hg : g * baseChangeSectionHom (algebraBaseMap F K) G (rationalPoints.map a.inclusion t') =
      baseChangeSectionHom (algebraBaseMap F K) G (rationalPoints.map a.inclusion t') * g) :
    ∃ τ : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj a.torus.toGrp),
      τ ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion).hom.hom = g := by
  have hrep := isRepresentedBy_baseChange_point a t' hcent
  have hmem : g ∈ (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).pointCentralizer
      (baseChangeSectionHom (algebraBaseMap F K) G (rationalPoints.map a.inclusion t'))).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of K)))) := by
    rw [mem_pointCentralizer]
    have ht : toUnit (Over.mk (𝟙 (Spec (CommRingCat.of K)))) ≫
        baseChangeSectionHom (algebraBaseMap F K) G (rationalPoints.map a.inclusion t') =
        baseChangeSectionHom (algebraBaseMap F K) G (rationalPoints.map a.inclusion t') := by
      have hu : toUnit (Over.mk (𝟙 (Spec (CommRingCat.of K)))) = 𝟙 _ := toUnit_unique _ _
      rw [hu]
      exact Category.id_comp _
    rw [ht]
    exact hg
  rw [← hrep.2, SubgroupFunctor.mem_range] at hmem
  exact hmem

theorem isAffineHom_choice_torus {H : GroupScheme (Spec (CommRingCat.of F))} (c : Choice F H) :
    IsAffineHom c.torus.toGrp.X.hom := by
  have : IsAffine c.torus.toGrp.X.left :=
    SplittingAssembly.isAffine_of_isTorus _ c.isMaximal.1
  infer_instance

/-- A point equation for an isomorphism of group schemes gives the inverse point equation. -/
theorem comp_inv_eq_of_comp_hom_eq {S : Scheme} {X Y : GroupScheme S} {P : Over S} (e : X ≅ Y)
    (y : P ⟶ X.X) (y' : P ⟶ Y.X) (h : y ≫ e.hom.hom.hom = y') : y' ≫ e.inv.hom.hom = y := by
  rw [← h, Category.assoc, ← Grp.comp_hom_hom, e.hom_inv_id, Grp.id_hom_hom, Category.comp_id]

/-- Point equations for two homomorphisms of group schemes compose. -/
theorem comp_comp_eq_of_comp_eq {S : Scheme} {X Y Z : GroupScheme S} {P : Over S}
    (ψ : X ⟶ Y) (χ : Y ⟶ Z) (x : P ⟶ X.X) (y : P ⟶ Y.X) (z : P ⟶ Z.X)
    (h1 : x ≫ ψ.hom.hom = y) (h2 : y ≫ χ.hom.hom = z) : x ≫ (ψ ≫ χ).hom.hom = z := by
  rw [Grp.comp_hom_hom, ← Category.assoc, h1, h2]

/-- The point equation of `f` on base changes of rational points, as a composite. -/
theorem comp_groupHom_eq {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T')
    (s : rationalPoints T.toGrp) (s' : rationalPoints T'.toGrp)
    (hft : rationalPoints.map (CommGroupScheme.groupHom f.hom)
        (baseChangeSectionHom (algebraBaseMap F K) T.toGrp s) =
      baseChangeSectionHom (algebraBaseMap F K) T'.toGrp s') :
    baseChangeSectionHom (algebraBaseMap F K) T.toGrp s ≫
        (CommGroupScheme.groupHom f.hom).hom.hom =
      baseChangeSectionHom (algebraBaseMap F K) T'.toGrp s' := hft

/-- The inverse of `f` takes `s'` back to `s`. -/
theorem comp_groupHom_inv_eq {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T')
    (s : rationalPoints T.toGrp) (s' : rationalPoints T'.toGrp)
    (h : baseChangeSectionHom (algebraBaseMap F K) T.toGrp s ≫
        (CommGroupScheme.groupHom f.hom).hom.hom =
      baseChangeSectionHom (algebraBaseMap F K) T'.toGrp s') :
    baseChangeSectionHom (algebraBaseMap F K) T'.toGrp s' ≫
        (CommGroupScheme.groupHom f.inv).hom.hom =
      baseChangeSectionHom (algebraBaseMap F K) T.toGrp s :=
  comp_inv_eq_of_comp_hom_eq (groupIso f) _ _ h

/-- Point equations for homomorphisms of base changes of tori compose. -/
theorem comp_comp_point {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (s : rationalPoints T.toGrp) (s' : rationalPoints T'.toGrp)
    (ψ : ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T').toGrp ⟶
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
    (χ : ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp ⟶
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T').toGrp)
    (h1 : baseChangeSectionHom (algebraBaseMap F K) T'.toGrp s' ≫ ψ.hom.hom =
      baseChangeSectionHom (algebraBaseMap F K) T.toGrp s)
    (h2 : baseChangeSectionHom (algebraBaseMap F K) T.toGrp s ≫ χ.hom.hom =
      baseChangeSectionHom (algebraBaseMap F K) T'.toGrp s') :
    baseChangeSectionHom (algebraBaseMap F K) T'.toGrp s' ≫ (ψ ≫ χ).hom.hom =
      baseChangeSectionHom (algebraBaseMap F K) T'.toGrp s' :=
  comp_comp_eq_of_comp_eq ψ χ _ _ _ h1 h2

/-- The composite of the inverse of `f` with the Galois twist of `f` fixes `s'`. -/
theorem twist_comp_fixes_point {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (σ : K ≃ₐ[F] K)
    (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T')
    (s : rationalPoints T.toGrp) (s' : rationalPoints T'.toGrp)
    (h : baseChangeSectionHom (algebraBaseMap F K) T.toGrp s ≫
        (CommGroupScheme.groupHom f.hom).hom.hom =
      baseChangeSectionHom (algebraBaseMap F K) T'.toGrp s') :
    baseChangeSectionHom (algebraBaseMap F K) T'.toGrp s' ≫
        (CommGroupScheme.groupHom f.inv ≫ CommGroupScheme.groupHom (twistIso σ f).hom).hom.hom =
      baseChangeSectionHom (algebraBaseMap F K) T'.toGrp s' :=
  comp_comp_point s s' (CommGroupScheme.groupHom f.inv)
    (CommGroupScheme.groupHom (twistIso σ f).hom)
    (comp_groupHom_inv_eq f s s' h) (twistIso_point σ f s s' h)

theorem groupHom_symm_trans_hom {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (σ : K ≃ₐ[F] K)
    (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T') :
    CommGroupScheme.groupHom (f.symm ≪≫ twistIso σ f).hom =
      CommGroupScheme.groupHom f.inv ≫ CommGroupScheme.groupHom (twistIso σ f).hom := rfl

/-- A point equation transported along an equality of homomorphisms. -/
theorem comp_hom_eq_of_eq {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (s : rationalPoints T.toGrp)
    {ψ ψ' : ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp ⟶
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp} (he : ψ = ψ')
    (h : baseChangeSectionHom (algebraBaseMap F K) T.toGrp s ≫ ψ'.hom.hom =
      baseChangeSectionHom (algebraBaseMap F K) T.toGrp s) :
    baseChangeSectionHom (algebraBaseMap F K) T.toGrp s ≫ ψ.hom.hom =
      baseChangeSectionHom (algebraBaseMap F K) T.toGrp s := by
  subst he
  exact h

/-- If `f` takes the rational point `s` to the rational point `s'`, then the automorphism
`f⁻¹ ∘ σ(f)` fixes `s'`. -/
theorem twist_fixes_point {T T' : CommGroupScheme (Spec (CommRingCat.of F))} (σ : K ≃ₐ[F] K)
    (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T')
    (s : rationalPoints T.toGrp) (s' : rationalPoints T'.toGrp)
    (hft : rationalPoints.map (CommGroupScheme.groupHom f.hom)
        (baseChangeSectionHom (algebraBaseMap F K) T.toGrp s) =
      baseChangeSectionHom (algebraBaseMap F K) T'.toGrp s') :
    baseChangeSectionHom (algebraBaseMap F K) T'.toGrp s' ≫
        (CommGroupScheme.groupHom (f.symm ≪≫ twistIso σ f).hom).hom.hom =
      baseChangeSectionHom (algebraBaseMap F K) T'.toGrp s' :=
  comp_hom_eq_of_eq s' (groupHom_symm_trans_hom σ f)
    (twist_comp_fixes_point σ f s s' (comp_groupHom_eq f s s' hft))

/-- A conjugation comparison whose torus automorphism fixes the base change of a rational point
`t'` makes the conjugating element fix the image of `t'`. -/
theorem innerIso_fixes_point {G : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G)
    (t' : rationalPoints a.torus.toGrp)
    (e : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
    (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hg : a.IsConjugationComparison K a g e)
    (he : baseChangeSectionHom (algebraBaseMap F K) a.torus.toGrp t' ≫
        (CommGroupScheme.groupHom e.hom).hom.hom =
      baseChangeSectionHom (algebraBaseMap F K) a.torus.toGrp t') :
    baseChangeSectionHom (algebraBaseMap F K) G (rationalPoints.map a.inclusion t') ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso g).hom.hom.hom =
      baseChangeSectionHom (algebraBaseMap F K) G (rationalPoints.map a.inclusion t') := by
  have hy0 : baseChangeSectionHom (algebraBaseMap F K) G (rationalPoints.map a.inclusion t') =
      baseChangeSectionHom (algebraBaseMap F K) a.torus.toGrp t' ≫
        ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion).hom.hom :=
    baseChangeSectionHom_naturality _ _ _
  have hc := congrArg (fun φ => baseChangeSectionHom (algebraBaseMap F K) a.torus.toGrp t' ≫
    φ.hom.hom) hg
  simp only [Grp.comp_hom_hom, ← Category.assoc] at hc
  rw [hy0]
  rw [he] at hc
  exact hc

/-- A point fixed by the inner automorphism of `g` commutes with `g`. -/
theorem commute_of_innerIso_fixes {G : GroupScheme (Spec (CommRingCat.of F))}
    (y g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hy : y ≫ (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso g).hom.hom.hom = y) :
    g * y = y * g := by
  rw [comp_innerIso_hom, constantPoint_self] at hy
  calc g * y = g * y * g⁻¹ * g := by group
    _ = y * g := by rw [hy]

/-- An element commuting with the image of a rational point whose centralizer is the torus acts
trivially on the base change of the torus by conjugation. -/
theorem inclusion_comp_innerIso {G : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G)
    (t' : rationalPoints a.torus.toGrp)
    (hcent : (G.pointCentralizer (rationalPoints.map a.inclusion t')).IsRepresentedBy
      a.inclusion)
    (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hcomm : g * baseChangeSectionHom (algebraBaseMap F K) G (rationalPoints.map a.inclusion t') =
      baseChangeSectionHom (algebraBaseMap F K) G (rationalPoints.map a.inclusion t') * g) :
    (GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso g).hom =
      (GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion := by
  obtain ⟨τ, hτ⟩ := exists_torus_point a t' hcent g hcomm
  rw [← hτ, ← innerIso_hom_comp]
  erw [FiniteOrderStableTorusReduction.innerIso_hom_eq_id_of_comm
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus) τ]
  erw [Category.id_comp]

/-- A torus automorphism realized by conjugation and fixing the base change of a rational point
whose centralizer is the torus is the identity. -/
theorem eq_id_of_fixes_point {G : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G)
    (t' : rationalPoints a.torus.toGrp)
    (hcent : (G.pointCentralizer (rationalPoints.map a.inclusion t')).IsRepresentedBy
      a.inclusion)
    (e : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
    (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hg : a.IsConjugationComparison K a g e)
    (he : baseChangeSectionHom (algebraBaseMap F K) a.torus.toGrp t' ≫
        (CommGroupScheme.groupHom e.hom).hom.hom =
      baseChangeSectionHom (algebraBaseMap F K) a.torus.toGrp t') :
    CommGroupScheme.groupHom e.hom = 𝟙 _ := by
  have hinc := inclusion_comp_innerIso a t' hcent g
    (commute_of_innerIso_fixes _ g (innerIso_fixes_point a t' e g hg he))
  have : Mono ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion).hom.hom :=
    (isRepresentedBy_baseChange_point a t' hcent).1
  refine StrongDescent.cancel_mono_hom
    ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) ?_
  rw [Category.id_comp]
  exact hg.symm.trans hinc

/-- Two isomorphisms of commutative group schemes agree if the composite of the inverse of the
first with the second is the identity. -/
theorem hom_eq_of_groupHom_symm_trans_eq_id {S : Scheme} {T T' : CommGroupScheme S}
    (f g : T ≅ T') (h : CommGroupScheme.groupHom (f.symm ≪≫ g).hom = 𝟙 _) : g.hom = f.hom := by
  have h' : (f.symm ≪≫ g).hom = 𝟙 _ := congrArg Additive.ofMul h
  calc g.hom = f.hom ≫ (f.symm ≪≫ g).hom := by simp
    _ = f.hom := by rw [h', Category.comp_id]

section Main

variable [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
variable {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

/-- An admissible isomorphism taking a rational point to a rational point whose centralizer is
the torus equals its Galois twists. -/
theorem twistIso_hom_eq (M : DualModel F G L) (A : EllipticTriple F L)
    {b : Choice F A.H} (t : rationalPoints b.torus.toGrp) {a : Choice F G}
    (t' : rationalPoints a.torus.toGrp)
    (hcent : (G.pointCentralizer (rationalPoints.map a.inclusion t')).IsRepresentedBy
      a.inclusion)
    {f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus}
    {x : ComplexGL L.n} (hadm : AdmissibleVia M A b a f x)
    (hft : rationalPoints.map (CommGroupScheme.groupHom f.hom)
        (baseChangeSectionHom (algebraBaseMap F K) b.torus.toGrp t) =
      baseChangeSectionHom (algebraBaseMap F K) a.torus.toGrp t')
    (σ : K ≃ₐ[F] K) : (twistIso σ f).hom = f.hom := by
  obtain ⟨x', hx'⟩ := admissibleVia_twistIso M A hadm σ
  obtain ⟨g, hg⟩ := exists_isConjugationComparison M A hadm hx'
  exact hom_eq_of_groupHom_symm_trans_eq_id f (twistIso σ f)
    (eq_id_of_fixes_point a t' hcent _ g hg (twist_fixes_point σ f t t' hft))

/-- The Galois-compatibility condition of the descent of homomorphisms, for an admissible
isomorphism as in `twistIso_hom_eq`. -/
theorem galois_compatible (M : DualModel F G L) (A : EllipticTriple F L)
    {b : Choice F A.H} (t : rationalPoints b.torus.toGrp) {a : Choice F G}
    (t' : rationalPoints a.torus.toGrp)
    (hcent : (G.pointCentralizer (rationalPoints.map a.inclusion t')).IsRepresentedBy
      a.inclusion)
    {f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus}
    {x : ComplexGL L.n} (hadm : AdmissibleVia M A b a f x)
    (hft : rationalPoints.map (CommGroupScheme.groupHom f.hom)
        (baseChangeSectionHom (algebraBaseMap F K) b.torus.toGrp t) =
      baseChangeSectionHom (algebraBaseMap F K) a.torus.toGrp t')
    (σ : K ≃ₐ[F] K) :
    (GroupScheme.baseChange (galoisBaseMap F K σ)).map (CommGroupScheme.groupHom f.hom) ≫
        (descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
          (galoisBaseMap_over F K σ) a.torus.toGrp).hom =
      (descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
        (galoisBaseMap_over F K σ) b.torus.toGrp).hom ≫ CommGroupScheme.groupHom f.hom := by
  have h := congrArg CommGroupScheme.groupHom (twistIso_hom_eq M A t t' hcent hadm hft σ)
  rw [groupHom_twistIso_hom, descentTwist_def] at h
  have h': (descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
        (galoisBaseMap_over F K σ) b.torus.toGrp).hom ≫ CommGroupScheme.groupHom f.hom =
      (GroupScheme.baseChange (galoisBaseMap F K σ)).map (CommGroupScheme.groupHom f.hom) ≫
        (descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
          (galoisBaseMap_over F K σ) a.torus.toGrp).hom := by
    conv_lhs => rw [← h]
    rw [Iso.hom_inv_id_assoc]
  exact h'.symm

/-- **Descent of admissible isomorphisms.** -/
theorem exists_descent (M : DualModel F G L) (A : EllipticTriple F L)
    (b : Choice F A.H) (t : rationalPoints b.torus.toGrp) (a : Choice F G)
    (t' : rationalPoints a.torus.toGrp)
    (hcent : (G.pointCentralizer (rationalPoints.map a.inclusion t')).IsRepresentedBy
      a.inclusion)
    (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
    (x : ComplexGL L.n) (hadm : AdmissibleVia M A b a f x)
    (hft : rationalPoints.map (CommGroupScheme.groupHom f.hom)
        (baseChangeSectionHom (algebraBaseMap F K) b.torus.toGrp t) =
      baseChangeSectionHom (algebraBaseMap F K) a.torus.toGrp t') :
    ∃ f₀ : b.torus ≅ a.torus,
      (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso f₀ = f ∧
      rationalPoints.map (CommGroupScheme.groupHom f₀.hom) t = t' := by
  have := isAffineHom_choice_torus b
  have := isAffineHom_choice_torus a
  have : IsIso (CommGroupScheme.groupHom f.hom) := (groupIso f).isIso_hom
  have hc := galois_compatible M A t t' hcent hadm hft
  let D : b.torus.toGrp ≅ a.torus.toGrp :=
    Descent.GaloisHom.iso (CommGroupScheme.groupHom f.hom) hc
  have hD : (GroupScheme.baseChange (algebraBaseMap F K)).map D.hom =
      CommGroupScheme.groupHom f.hom :=
    Descent.GaloisHom.baseChange_iso_hom (CommGroupScheme.groupHom f.hom) hc
  let f₀ : b.torus ≅ a.torus :=
    { hom := Additive.ofMul D.hom
      inv := Additive.ofMul D.inv
      hom_inv_id := congrArg Additive.ofMul D.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul D.inv_hom_id }
  refine ⟨f₀, Iso.ext (congrArg Additive.ofMul hD), ?_⟩
  have : Mono a.inclusion.hom.hom := hcent.1
  apply StrongDescent.baseChangeSectionHom_injective a.torus.toGrp
  change baseChangeSectionHom (algebraBaseMap F K) a.torus.toGrp (t ≫ D.hom.hom.hom) = _
  rw [baseChangeSectionHom_naturality, hD]
  exact hft

end Main

end AdmissibleDescent

/-- An admissible isomorphism over the algebraic closure from an endoscopic torus to a
rational maximal torus, taking a rational point to a rational point whose centralizer is that
torus, is the base change of an isomorphism over `F`. -/
theorem admissibleDescent : AdmissibleDescentStatement :=
  fun M A b t a t' hcent f x hadm hft =>
    AdmissibleDescent.exists_descent M A b t a t' hcent f x hadm hft

end Langlands.Stabilization.Elliptic
