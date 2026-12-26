import Langlands.Endoscopy.Cover.TorusSplitting
import Langlands.Endoscopy.Cover.PreimageLattice
import Langlands.GroupScheme.Torus.WeilRestrictionSeparable
import Langlands.GroupScheme.Torus.WeilRestrictionCommutative

/-! # Normalized correspondences for tori: the data and the conditions -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover LocalDuality
open scoped CategoryTheory.MonObj

universe u v

section Weil

variable {F : Type u} [Field F] {W : Type v} [Group W] [TopologicalSpace W]
  (q : W →ₜ* Gal(AlgebraicClosure F/F))

/-- The Weil group of a subextension: the elements whose image fixes it pointwise. -/
def weilSubgroup (E : IntermediateField F (AlgebraicClosure F)) : Subgroup W :=
  E.fixingSubgroup.comap q.toMonoidHom

/-- Reciprocity data: a homomorphism from the Weil group of every finite subextension
to its multiplicative group. -/
abbrev Reciprocity :=
  ∀ (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E], weilSubgroup q E →* Eˣ

variable {q}

/-- The opposite reciprocity data, by pointwise inversion. -/
def Reciprocity.inv (r : Reciprocity q) : Reciprocity q := fun E _ => (r E)⁻¹

@[simp] theorem Reciprocity.inv_apply (r : Reciprocity q)
    (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E]
    (w : weilSubgroup q E) : r.inv E w = (r E w)⁻¹ := rfl

end Weil

section Induced

variable {F : Type u} [Field F] (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E]

/-- The induced torus `Res_{E/F} 𝔾ₘ`, the Weil restriction of the multiplicative group. -/
abbrev inducedTorus : CommGroupScheme (Spec (CommRingCat.of F)) :=
  WeilGm.commGroupScheme (CommRingCat.of F) E

/-- In characteristic zero `Res_{E/F} 𝔾ₘ` is a torus. -/
theorem inducedTorus_isTorus [CharZero F] : IsTorus (inducedTorus E).toGrp :=
  WeilGm.isTorus_of_finite_separable F E

/-- The rational points of `Res_{E/F} 𝔾ₘ` are the units of `E`: a point is a unit of
`E ⊗_F F`, identified with `E` by the right unit isomorphism. -/
def inducedPointsEquiv : TorusPoints F (inducedTorus E) ≃* Eˣ :=
  (Corepresented.affinePointsEquiv (WeilGm.functor (CommRingCat.of F) E)
    (WeilGm.corepresentableBy (CommRingCat.of F) E) (CommAlgCat.of F F)).trans
  (Units.mapEquiv (Algebra.TensorProduct.rid F F E).toMulEquiv)

/-- The geometric cocharacter of `Res_{E/F} 𝔾ₘ` attached to the identity embedding
`E → F̄`: in the embedding coordinates it is the indicator of that embedding. -/
def identityCocharacter [CharZero F] :
    cocharacterLattice ((CommGroupScheme.baseChange
      (algebraBaseMap F (AlgebraicClosure F))).obj (inducedTorus E)) :=
  (WeilGm.separableEmbeddingCocharacterEquiv F E (AlgebraicClosure F)
    (WeilGm.separable_minpoly_splits F E (AlgebraicClosure F))).symm
    (letI := Classical.decEq (E →ₐ[F] AlgebraicClosure F); Pi.single E.val 1)

end Induced

section Points

variable {F : Type u} [Field F] [TopologicalSpace F]

/-- The continuous homomorphism of rational points induced by a morphism of tori. -/
def pointsHom {T U : CommGroupScheme (Spec (CommRingCat.of F))} (f : T ⟶ U) :
    TorusPoints F T →ₜ* TorusPoints F U := by
  letI : TopologicalSpace (CommAlgCat.of F F) := inferInstanceAs (TopologicalSpace F)
  exact
    { toMonoidHom := GroupScheme.affinePointsTarget T.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F F)
      continuous_toFun := continuous_affinePointsTarget _ _ _ }

end Points

section Correspondence

variable {F : Type u} [Field F] [TopologicalSpace F] {W : Type v} [Group W] [TopologicalSpace W]
  (q : W →ₜ* Gal(AlgebraicClosure F/F))

/-- A correspondence for all tori: for each torus `T`, a homomorphism from continuous
one-cocycles of `W` in the analytic dual torus, written in cocharacter coordinates,
to continuous complex characters of `T(F)`. -/
abbrev Correspondence :=
  ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
    ordinaryCocycles (torusAction F (AlgebraicClosure F) T) q →* (TorusPoints F T →ₜ* ℂˣ)

variable {q}

/-- The opposite correspondence, by pointwise inversion of characters. -/
def Correspondence.inv (L : Correspondence q) : Correspondence q := fun T hT => (L T hT)⁻¹

@[simp] theorem Correspondence.inv_apply (L : Correspondence q)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (z : ordinaryCocycles (torusAction F (AlgebraicClosure F) T) q) (x : TorusPoints F T) :
    L.inv T hT z x = (L T hT z x)⁻¹ := rfl

variable (q)

/-- Every member is an ordinary torus correspondence (surjective, with fibres the
classes modulo coboundaries, and bounded cocycles exactly giving unitary characters),
and the family is natural for every morphism of tori `f : T → U`: the character of
the pullback of a cocycle along `f_* : X_*(T) → X_*(U)` is the character of the cocycle
composed with `f : T(F) → U(F)`. -/
def IsNaturalCorrespondence (L : Correspondence q) : Prop :=
  (∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp),
    IsOrdinaryTorusLLC (torusAction F (AlgebraicClosure F) T) q (L T hT)) ∧
  ∀ (T U : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (hU : IsTorus U.toGrp) (f : T ⟶ U),
    IsNaturalTorusLLC (torusLatticeHom F (AlgebraicClosure F) f) q (L U hU) (L T hT) (pointsHom f)

/-- The induced-torus normalization relative to reciprocity data `r`: for every finite
subextension `E` and every cocycle `z` for `Res_{E/F} 𝔾ₘ`, the character of `z` at the
point `r_E(w) ∈ Eˣ` is the value at `w ∈ W_E` of the restriction of `z` to `W_E`,
evaluated at the cocharacter of the identity embedding. -/
def IsInducedNormalized [CharZero F] (r : Reciprocity q) (L : Correspondence q) : Prop :=
  ∀ (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E]
    (z : ordinaryCocycles (torusAction F (AlgebraicClosure F) (inducedTorus E)) q)
    (w : weilSubgroup q E),
    L (inducedTorus E) (inducedTorus_isTorus E) z ((inducedPointsEquiv E).symm (r E w)) =
      AnalyticDual.character _ (z.val w) (Multiplicative.ofAdd (identityCocharacter E))

/-- A normalized local Langlands correspondence for tori relative to reciprocity data. -/
def IsNormalizedTorusLLC [CharZero F] (r : Reciprocity q) (L : Correspondence q) : Prop :=
  IsNaturalCorrespondence q L ∧ IsInducedNormalized q r L

end Correspondence

end Langlands.Endoscopy.TorusLLC
