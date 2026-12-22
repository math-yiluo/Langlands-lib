import Langlands.Stabilization.Geometric.Descent.ComponentTransport
import Langlands.Stabilization.Geometric.Descent.LocalComponents
import Langlands.GroupScheme.RegularMatrixProductSemisimple

/-! # Localizing rational components of a global centralizer -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.GaloisPointComparison

variable {F L : Type u} [Field F] [Field L] [Algebra F L] [CharZero F] [CharZero L]
    {A : GroupScheme (Spec (CommRingCat.of F))} {B : GroupScheme (Spec (CommRingCat.of L))}
    (hA : IsConnectedReductive A) (hB : IsConnectedReductive B) (s : rationalPoints A)
    (e : baseChanged F L A ≅ B)

omit [CharZero F] [CharZero L] in
private theorem centralizer_represents : (B.pointCentralizer
    (rationalPoints.map e.hom (rationalExtend F L A s))).IsRepresentedBy
    (((GroupScheme.baseChange (baseMap F L)).map (fullCentralizer hA s).hom) ≫ e.hom) := by
  have h := (fullCentralizer hA s).represents.baseChange (baseMap F L)
  rw [pointCentralizer_baseChange] at h
  have eq : (baseChangeBasePointsEquiv (baseMap F L) A).symm (toUnit _ ≫ s) =
      rationalExtend F L A s := by
    apply (baseChangeCoeffEquiv F L A).injective
    rw [baseChangeCoeffEquiv_rationalExtend]
    refine ((baseChangeBasePointsEquiv (baseMap F L) A).apply_symm_apply (toUnit _ ≫ s)).trans ?_
    apply Over.OverMorphism.ext
    change baseMap F L ≫ s.left = baseMap F L ≫ (rationalCoeffEquiv F A s).left
    rw [rationalCoeffEquiv_left]
  rw [eq] at h
  exact isRepresentedBy_pointCentralizer_comp_iso h e

/-- Base change of the full centralizer followed by transport of its embedding. -/
def centralizerIso : baseChanged F L (fullCentralizer hA s).group ≅
    (fullCentralizer hB (rationalPoints.map e.hom (rationalExtend F L A s))).group :=
  (centralizer_represents hA s e).isoOfIsRepresentedBy (fullCentralizer hB _).represents

omit [CharZero F] [CharZero L] in
theorem centralizerIso_fac : (centralizerIso hA hB s e).hom ≫
    (fullCentralizer hB (rationalPoints.map e.hom (rationalExtend F L A s))).hom =
      ((GroupScheme.baseChange (baseMap F L)).map (fullCentralizer hA s).hom) ≫ e.hom :=
  (centralizer_represents hA s e).isoOfIsRepresentedBy_hom_comp (fullCentralizer hB _).represents

/-- Localization of a stable component at a single extension field. -/
def extendStableComponents : StableComponents hA s →*
    StableComponents hB (rationalPoints.map e.hom (rationalExtend F L A s)) :=
  (Components.model _).extendPoints (Components.model _) (centralizerIso hA hB s e)

theorem extendStableComponents_injective : Function.Injective (extendStableComponents hA hB s e) :=
  (Components.model _).extendPoints_injective (Components.model _) (centralizerIso hA hB s e)

section Places

variable [NumberField F] (Q : GlobalKGroup F) (S : Finset (Place F))
    (i : Q.Index) (x : (Q.component i).points)

/-- The diagonal map from the rational points of the global component scheme
into the product of rational points of local component schemes. -/
def stableDiagonal : StableComponents (Q.component i).reductive x →*
    LocalStableComponents (Q.rationalAt S i x) :=
  MonoidHom.pi fun v : S => extendStableComponents (Q.component i).reductive
    ((Q.localGroup v.val).component (Q.indices S i v)).reductive x
    ((Q.localization v.val).component i).iso

theorem stableDiagonal_injective (hS : S.Nonempty) :
    Function.Injective (stableDiagonal Q S i x) := by
  obtain ⟨v, hv⟩ := hS
  intro a b hab
  exact extendStableComponents_injective (Q.component i).reductive
    ((Q.localGroup v).component ((Q.localization v).index i)).reductive x
    ((Q.localization v).component i).iso (congrFun hab ⟨v, hv⟩)

/-- The same localization with an explicit identification of the local tuple,
allowing its index to be written in the coordinates of a central extension. -/
def stableDiagonalAt (p : Q.Points S) (hp : p = ⟨Q.indices S i, Q.rationalAt S i x⟩) :
    StableComponents (Q.component i).reductive x →* LocalStableComponents p.2 := by
  subst p
  exact stableDiagonal Q S i x

theorem stableDiagonalAt_injective (p : Q.Points S) (hp : p = ⟨Q.indices S i, Q.rationalAt S i x⟩)
    (hS : S.Nonempty) : Function.Injective (stableDiagonalAt Q S i x p hp) := by
  subst p
  exact stableDiagonal_injective Q S i x hS

end Places
end Langlands.Stabilization.Geometric.Descent
