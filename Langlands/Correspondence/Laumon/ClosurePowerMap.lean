import Langlands.Correspondence.Laumon.EndPowerMap
import Langlands.Correspondence.Laumon.TameCoverFibres
import Langlands.Correspondence.Laumon.GmKummerModel

/-!
# Extending the power map of the end field to the algebraic closure

`closurePowerMap κ N : Ω̄ →+* Ω̄`, `Ω̄ = AlgebraicClosure (endGenericClosure κ)`, extends the power
map `endPowerMap κ N` (`t ↦ t ^ N`) of the end field (`closurePowerMap_algebraMap`), and twisting
the geometric point of an end by it is the power map `x ↦ x ^ N` of `𝔾_m`
(`gmEndPoint_comp_gmPowMap`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

variable (κ : Type u) [Field κ]

/-- The algebraic closure of the separable generic closure is algebraic over the end field. -/
instance isAlgebraic_endField_algebraicClosure :
    Algebra.IsAlgebraic (endField κ) (AlgebraicClosure (endGenericClosure κ)) := by
  have : Algebra.IsAlgebraic (endField κ) (endGenericClosure κ) :=
    (IsSepClosure.separable (k := endField κ) (K := endGenericClosure κ)).isAlgebraic
  exact IsAlgClosure.isAlgebraic (R := endField κ) (K := AlgebraicClosure (endGenericClosure κ))

/-- `Ω̄` with the end field acting through the power map `t ↦ t ^ N`. -/
def TwistedEndClosure (_N : ℕ) : Type u := AlgebraicClosure (endGenericClosure κ)

variable (N : ℕ) [NeZero N]

instance : Field (TwistedEndClosure κ N) :=
  inferInstanceAs (Field (AlgebraicClosure (endGenericClosure κ)))

instance : IsAlgClosed (TwistedEndClosure κ N) :=
  inferInstanceAs (IsAlgClosed (AlgebraicClosure (endGenericClosure κ)))

instance : Algebra (endField κ) (TwistedEndClosure κ N) :=
  ((algebraMap (endField κ) (AlgebraicClosure (endGenericClosure κ))).comp
    (endPowerMap κ N (NeZero.pos N))).toAlgebra

/-- **The power map of the algebraic closure**: a ring endomorphism `ĵ` of
`Ω̄ = AlgebraicClosure (endGenericClosure κ)` extending the power map `t ↦ t ^ N` of the end
field. -/
def closurePowerMap :
    AlgebraicClosure (endGenericClosure κ) →+* AlgebraicClosure (endGenericClosure κ) :=
  (IsAlgClosed.lift (M := TwistedEndClosure κ N) (R := endField κ)
    (S := AlgebraicClosure (endGenericClosure κ))).toRingHom

/-- On the end field, `closurePowerMap κ N` is the power map `endPowerMap κ N` (`t ↦ t ^ N`). -/
theorem closurePowerMap_algebraMap (z : endField κ) :
    closurePowerMap κ N (algebraMap (endField κ) (AlgebraicClosure (endGenericClosure κ)) z) =
      algebraMap (endField κ) (AlgebraicClosure (endGenericClosure κ))
        (endPowerMap κ N (NeZero.pos N) z) :=
  (IsAlgClosed.lift (M := TwistedEndClosure κ N) (R := endField κ)
    (S := AlgebraicClosure (endGenericClosure κ))).commutes z

omit [NeZero N] in
/-- Two points `Spec Ω → Y` with the same ring-map value at a section pull it back to the same
function. -/
theorem appTop_eq_of_pointRingHom_eq {Ω : Type u} [Field Ω] {Y : Scheme.{u}}
    (s₁ s₂ : Spec (.of Ω) ⟶ Y) (b : Γ(Y, ⊤))
    (h : (Scheme.pointRingHom s₁).hom b = (Scheme.pointRingHom s₂).hom b) :
    s₁.appTop b = s₂.appTop b := by
  rw [pointRingHom_eq, pointRingHom_eq, CommRingCat.comp_apply, CommRingCat.comp_apply] at h
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).1 h

omit [NeZero N] in
/-- Pulling back the coordinate along `s ≫ (x ↦ x ^ N)`. -/
theorem appTop_comp_gmPowMap_gmCoordinate {X : Scheme.{u}} (s : X ⟶ gmOpen κ) :
    (s ≫ gmPowMap κ N).appTop (gmCoordinate κ) = (s.appTop (gmCoordinate κ)) ^ N := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, gmPowMap_appTop_gmCoordinate, map_pow]

/-- `ĵ` fixes the constants. -/
theorem closurePowerMap_comp_endPointConstantHom :
    (closurePowerMap κ N).comp (endPointConstantHom κ) = endPointConstantHom κ := by
  ext c
  simp only [RingHom.coe_comp, Function.comp_apply, endPointConstantHom]
  rw [closurePowerMap_algebraMap]
  congr 1
  change endPowerMap κ N _ (algebraMap (RatFunc κ) (endField κ) (algebraMap κ (RatFunc κ) c)) =
    algebraMap (RatFunc κ) (endField κ) (algebraMap κ (RatFunc κ) c)
  exact endPowerMap_constant κ N _ c

/-- **The power map of `𝔾_m` at the geometric point of an end** is the twist of that geometric
point by `ĵ`: `gmEndPoint κ e ≫ (x ↦ x ^ N) = Spec ĵ ≫ gmEndPoint κ e`. -/
theorem gmEndPoint_comp_gmPowMap (e : FourierEnd) :
    gmEndPoint κ e ≫ gmPowMap κ N =
      Spec.map (CommRingCat.ofHom (closurePowerMap κ N)) ≫ gmEndPoint κ e := by
  apply gmOpen_hom_ext
  · have h1 : (gmEndPoint κ e ≫ gmPowMap κ N) ≫ gmStructure κ = gmEndPoint κ e ≫ gmStructure κ := by
      rw [Category.assoc (gmEndPoint κ e), gmPowMap_gmStructure]
    have h2 : (Spec.map (CommRingCat.ofHom (closurePowerMap κ N)) ≫ gmEndPoint κ e) ≫
        gmStructure κ =
        Spec.map (CommRingCat.ofHom (closurePowerMap κ N)) ≫ (gmEndPoint κ e ≫ gmStructure κ) :=
      Category.assoc _ _ _
    rw [h1, h2, gmEndPoint_comp_gmStructure, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      closurePowerMap_comp_endPointConstantHom]
  · have key : (Scheme.pointRingHom (gmEndPoint κ e ≫ gmPowMap κ N)).hom (gmCoordinate κ) =
        (Scheme.pointRingHom (Spec.map (CommRingCat.ofHom (closurePowerMap κ N)) ≫
          gmEndPoint κ e)).hom (gmCoordinate κ) := by
      rw [pointRingHom_specMap_comp, CommRingCat.comp_apply, pointRingHom_gmEndPoint_gmCoordinate]
      change _ = closurePowerMap κ N _
      rw [closurePowerMap_algebraMap, endPowerMap_endLineCoordinate, map_pow,
        ← pointRingHom_gmEndPoint_gmCoordinate, pointRingHom_eq, pointRingHom_eq,
        CommRingCat.comp_apply, CommRingCat.comp_apply, appTop_comp_gmPowMap_gmCoordinate]
      exact RingHom.map_pow _ _ _
    exact appTop_eq_of_pointRingHom_eq _ _ _ key

end Langlands.Henniart.Laumon
