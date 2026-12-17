import Langlands.GroupScheme.Loop.PicardAction
import Langlands.GroupScheme.Loop.MapGroup

/-! # The orbit of the trivial framed torsor -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor

variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
  {J G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
  [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

namespace Framed.IntegralAction

private theorem right_act {S : Scheme.{u}} {H K : GroupScheme S} (φ : H ⟶ K)
    {W : Over S} (h : W ⟶ H.X) (g : W ⟶ K.X) :
    SchemeAction.act (Along.rightAction φ) h g = g * (h ≫ φ.hom.hom)⁻¹ :=
  Along.smul_eq φ h g

/-- The integral action on the trivial framed torsor is inverse right
multiplication through the homomorphism of group schemes. -/
def atUnit (θ : J ⟶ G) (A : CommAlgCat.{u} k) :
    IntegralAction θ (ofLoop G (1 : (loop G).obj A)) where
  action := Along.rightAction ((baseChange (discSpec A).hom).map θ)
  commute := by
    intro W h g p
    let φ := (baseChange (discSpec A).hom).map θ
    change W ⟶ (discGroup G A).X at p
    change SchemeAction.act (Along.rightAction φ) h (g * p) =
      g * SchemeAction.act (Along.rightAction φ) h p
    rw [right_act, right_act, mul_assoc]
  frame := by
    intro W h t
    let φ := (baseChange (discSpec A).hom).map θ
    change SchemeAction.act (Along.rightAction φ) h (t ≫ (loopEquiv G A).symm 1) =
      (h ≫ φ.hom.hom)⁻¹ * (t ≫ (loopEquiv G A).symm 1)
    rw [right_act, map_one, MonObj.comp_one, mul_one, one_mul]

theorem twist_atUnit {θ : J ⟶ G} {p : Framed J A} {y : Framed G A}
    (i : Along ((baseChange (discSpec A).hom).map θ) p.P y.P)
    (hi : p.frame ≫ i.hom = y.frame) :
    (atUnit θ A).twist p i.twist = y := by
  change (⟨y.P, lift p.frame ((loopEquiv G A).symm 1) ≫ i.orbit⟩ : Framed G A) = y
  rw [map_one, i.lift_orbit, one_smul, hi]

end Framed.IntegralAction

namespace Picard

variable {θ : J ⟶ G} (ht : TwistedTorsorStatement.{u}) [IsAffineHom J.X.hom]
  [IsAffineHom G.X.hom] [Flat J.X.hom] {X : Set (Grassmannian G A)} (hs : Stable θ X)

/-- The orbit map at the unit is extension of structure group, on every
stable locus containing the unit. -/
theorem act_unit_val (p : Grassmannian J A) (z : X) (hz : z.val = unit G A) :
    (act ht hs p z).val = extendClass ht θ A p := by
  induction p using Quotient.inductionOn with
  | _ p =>
    obtain ⟨y, hy⟩ := Framed.extends_exists ht θ p
    rw [extendClass_eq ht θ hy]
    obtain ⟨i, hi⟩ := hy
    rw [act_val ht hs p (ofLoop G 1) z hz (Framed.IntegralAction.atUnit θ A) i.twist,
      Framed.IntegralAction.twist_atUnit (y := y) i hi]

/-- A point belongs to the orbit with prescribed parameter exactly when
there is a map of the framed torsors along the given homomorphism. -/
theorem act_unit_iff (p : Framed J A) (z : X) (hz : z.val = unit G A) (y : Framed G A) :
    (act ht hs (Quotient.mk _ p) z).val = Quotient.mk _ y ↔ Framed.Extends θ p y := by
  rw [act_unit_val ht hs _ z hz]
  refine ⟨fun h => ?_, extendClass_eq ht θ⟩
  obtain ⟨x, hx⟩ := Framed.extends_exists ht θ p
  rw [extendClass_eq ht θ hx] at h
  obtain ⟨e, he⟩ := (show x.Rel y from Quotient.exact h)
  obtain ⟨i, hi⟩ := hx
  refine ⟨⟨i.hom ≫ e.iso.hom, ?_⟩, ?_⟩
  · intro W g t
    rw [← Category.assoc, i.equivariant, e.equivariant, Category.assoc]
  · change p.frame ≫ i.hom ≫ e.iso.hom = y.frame
    rw [← Category.assoc, hi, he]

end Picard
end Langlands.GroupScheme.Loop
