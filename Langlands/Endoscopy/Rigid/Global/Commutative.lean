import Langlands.Endoscopy.Rigid.Global.SchemeLocalization
import Langlands.Endoscopy.Rigid.TateNakayama

/-! # Commutative global rigid cohomology

The group law and the coefficient and localization maps in the target of
Kaletha, *Global rigid inner forms*, Theorem 3.7.3.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois
open scoped _root_.CategoryTheory.MonObj

universe u w w'

variable {F : Type u} [Field F] [NumberField F] {ιF : PlaceEmbeddings F (AlgebraicClosure F)}
  (E : PExtension ιF)

local notation "K" => AlgebraicClosure F

section Group

variable {G : Type w} [CommGroup G] [MulDistribMulAction Gal(AlgebraicClosure F/F) G] {Z : Subgroup G}

/-- Pointwise product for global rigid cocycles with abelian coefficients. -/
def rigidMul (a b : RigidCocycle E G Z) : RigidCocycle E G Z :=
  ⟨⟨fun e => a.val.val e * b.val.val e, fun e d => by
    change a.val.val (e * d) * b.val.val (e * d) =
      (a.val.val e * b.val.val e) * e • (a.val.val d * b.val.val d)
    rw [a.val.property, b.val.property, smul_mul', mul_mul_mul_comm]⟩,
    a.property.1.mul b.property.1, fun x => Z.mul_mem (a.property.2 x) (b.property.2 x)⟩

/-- Pointwise inverse for global rigid cocycles with abelian coefficients. -/
def rigidInv (a : RigidCocycle E G Z) : RigidCocycle E G Z :=
  ⟨⟨fun e => (a.val.val e)⁻¹, fun e d => by
    change (a.val.val (e * d))⁻¹ = (a.val.val e)⁻¹ * e • (a.val.val d)⁻¹
    rw [a.val.property, smul_inv', mul_inv]⟩,
    a.property.1.inv, fun x => Z.inv_mem (a.property.2 x)⟩

instance RigidH1.instMul : Mul (RigidH1 E G Z) :=
  ⟨Quotient.map₂ (rigidMul E) fun a a' ⟨g, hg⟩ b b' ⟨h, hh⟩ => by
    refine ⟨g * h, fun e => ?_⟩
    change a'.val.val e * b'.val.val e = (g * h)⁻¹ * (a.val.val e * b.val.val e) * e • (g * h)
    rw [hg, hh, smul_mul', mul_inv]
    ac_rfl⟩

instance RigidH1.instInv : Inv (RigidH1 E G Z) :=
  ⟨Quotient.map (rigidInv E) fun a a' ⟨g, hg⟩ => by
    refine ⟨g⁻¹, fun e => ?_⟩
    change (a'.val.val e)⁻¹ = g⁻¹⁻¹ * (a.val.val e)⁻¹ * e • g⁻¹
    rw [hg, smul_inv', mul_inv, mul_inv, inv_inv]⟩

instance RigidH1.instCommGroup : CommGroup (RigidH1 E G Z) where
  mul_assoc := fun x y z => Quotient.inductionOn₃ x y z fun _ _ _ =>
    congrArg (Quotient.mk _) (Subtype.ext (Subtype.ext (funext fun _ => mul_assoc _ _ _)))
  one_mul := fun x => Quotient.inductionOn x fun _ =>
    congrArg (Quotient.mk _) (Subtype.ext (Subtype.ext (funext fun _ => one_mul _)))
  mul_one := fun x => Quotient.inductionOn x fun _ =>
    congrArg (Quotient.mk _) (Subtype.ext (Subtype.ext (funext fun _ => mul_one _)))
  inv_mul_cancel := fun x => Quotient.inductionOn x fun _ =>
    congrArg (Quotient.mk _) (Subtype.ext (Subtype.ext (funext fun _ => inv_mul_cancel _)))
  mul_comm := fun x y => Quotient.inductionOn₂ x y fun _ _ =>
    congrArg (Quotient.mk _) (Subtype.ext (Subtype.ext (funext fun _ => mul_comm _ _)))

theorem RigidH1.mk_mul (a b : RigidCocycle E G Z) :
    RigidH1.mk E (rigidMul E a b) = RigidH1.mk E a * RigidH1.mk E b := rfl

variable {H : Type w'} [CommGroup H] {D : Subgroup H}

/-- Change of abelian coefficients as a group homomorphism. -/
def RigidH1.mapHom [MulDistribMulAction Gal(AlgebraicClosure F/F) H] (f : G →* H)
    (hf : ∀ (σ : Gal(AlgebraicClosure F/F)) g, f (σ • g) = σ • f g) (hfZ : ∀ g ∈ Z, f g ∈ D) :
    RigidH1 E G Z →* RigidH1 E H D where
  toFun := RigidH1.map E f hf hfZ
  map_one' := congrArg (Quotient.mk _) (Subtype.ext (Subtype.ext (funext fun _ => map_one f)))
  map_mul' x y := Quotient.inductionOn₂ x y fun _ _ =>
    congrArg (Quotient.mk _) (Subtype.ext (Subtype.ext (funext fun _ => map_mul f _ _)))

variable {E} {v : Place F} {W : UExtension (Completion v) (AlgebraicClosure (Completion v))}
  [MulDistribMulAction Gal(AlgebraicClosure (Completion v)/Completion v) H]

/-- Localization as a group homomorphism. -/
def localizationHom (L : LocalizingMap v E W) (f : CoefficientMap ιF v Z D) :
    RigidH1 E G Z →* Rigid.RigidH1 W H D where
  toFun := localization L f
  map_one' := congrArg (Quotient.mk _) (Subtype.ext (Subtype.ext (funext fun _ => map_one f.map)))
  map_mul' x y := Quotient.inductionOn₂ x y fun _ _ =>
    congrArg (Quotient.mk _) (Subtype.ext (Subtype.ext (funext fun _ => map_mul f.map _ _)))

end Group

section Schemes

set_option backward.isDefEq.respectTransparency false

variable {Z G Z' G' : GroupScheme (Spec (CommRingCat.of F))}
  (z : Z ⟶ G) (z' : Z' ⟶ G') (f : G ⟶ G') (g : Z ⟶ Z') (h : z ≫ f = g ≫ z')

/-- Change of geometric coefficients along a square of group schemes. -/
def schemeMap : SchemeRigidH1 z E → SchemeRigidH1 z' E :=
  RigidH1.map E (G.affinePointsTarget f (CommAlgCat.of F K)) (affinePointsTarget_smul f)
    (by
      rintro _ ⟨x, rfl⟩
      refine ⟨Z.affinePointsTarget g (CommAlgCat.of F K) x, ?_⟩
      have hh : z.hom.hom ≫ f.hom.hom = g.hom.hom ≫ z'.hom.hom :=
        congrArg (fun φ => φ.hom.hom) h
      change (x ≫ g.hom.hom) ≫ z'.hom.hom = (x ≫ z.hom.hom) ≫ f.hom.hom
      rw [Category.assoc, Category.assoc, hh])

variable {E} {v : Place F} {W : UExtension (Completion v) (AlgebraicClosure (Completion v))}

theorem schemeLocalization_map (L : LocalizingMap v E W) (x : SchemeRigidH1 z E) :
    schemeLocalization z' L (schemeMap E z z' f g h x) =
      Rigid.schemeMap W (atCompletion v z) (atCompletion v z') (atCompletion v f) (atCompletion v g)
        (by simp only [atCompletion, ← Functor.map_comp, h]) (schemeLocalization z L x) := by
  induction x using Quotient.inductionOn with
  | _ a =>
    exact congrArg (Quotient.mk _) (Subtype.ext (Subtype.ext (funext fun w =>
      localizePoint_target ιF v f (a.val.val (L.map w)))))

end Schemes

end Langlands.Endoscopy.Rigid.Global
