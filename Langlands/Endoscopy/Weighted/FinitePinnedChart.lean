import Langlands.Endoscopy.Weighted.PinnedJordan
import Langlands.Endoscopy.Weighted.TwistedLeviModel

/-! # A finite unramified chart from twisted hyperspecial Levi data -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.GaloisPointComparison LocalGalois.Separable CharZeroLocalField

universe u v

variable {F : Type u} [Field F] {G M : GroupScheme (Spec (CommRingCat.of F))}

/-- The chosen generator of the cyclic group of automorphisms. -/
def chartGenerator (θ : Aut G) : Subgroup.zpowers θ := ⟨θ, Subgroup.mem_zpowers θ⟩

/-- The action of the actual cyclic group of scheme automorphisms on extension points. -/
def chartAction (E : Type u) [Field E] [Algebra F E] (θ : Aut G) :
    Subgroup.zpowers θ →* MulAut (rationalPoints (baseChanged F E G)) where
  toFun a := rationalPoints.mapEquiv ((GroupScheme.baseChange (baseMap F E)).mapIso a.val.asIso)
  map_one' := by
    apply MulEquiv.ext
    intro x
    change x ≫ ((GroupScheme.baseChange (baseMap F E)).map (𝟙 G)).hom.hom = x
    rw [CategoryTheory.Functor.map_id, Grp.id_hom_hom, Category.comp_id]
  map_mul' a b := by
    apply MulEquiv.ext
    intro x
    let P := GroupScheme.baseChange (baseMap F E)
    change x ≫ (P.map (b.val.asIso.hom ≫ a.val.asIso.hom)).hom.hom =
      (x ≫ (P.map b.val.asIso.hom).hom.hom) ≫ (P.map a.val.asIso.hom).hom.hom
    rw [Functor.map_comp, Grp.comp_hom_hom, Category.assoc]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom]

attribute [local instance] twistedLeviTopology

variable {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}

/-- A finite Galois field of definition of the chosen correction inside the
maximal unramified extension, with the correction point over that field. -/
structure PinnedField (T : TwistedLeviModel B U m) where
  E : IntermediateField F (SeparableClosure F)
  finite : FiniteDimensional F E
  galois : IsGalois F E
  unramified : E ≤ inertiaFixedField F
  t : rationalPoints (baseChanged F E G)
  extendsPoint : G.affinePointMap (CommAlgCat.ofHom (IntermediateField.inclusion unramified))
      (baseChangeCoeffEquiv F E G t) = baseChangeCoeffEquiv F (inertiaFixedField F) G
        (rationalPoints.map T.pinning.pin.inclusion T.pinning.t)

/-- The two additional prime-to-`p` conditions for the chosen correction. -/
def ChartOrderBound (T : TwistedLeviModel B U m) (b : ℕ) : Prop :=
  let t := rationalPoints.map T.pinning.pin.inclusion T.pinning.t
  (residueChar F).Coprime (orderOf T.pinning.θ) ∧ 0 < b ∧ (residueChar F).Coprime b ∧
    ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F,
      (rationalConjugate F (inertiaFixedField F) G σ t * t⁻¹) ^ b = 1

/-- Finite definition and compatibility with the integral and Levi subgroups. -/
def FinitePinnedChartStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m), Nonempty (PinnedField T) ∧
      ∀ P : PinnedField T,
        let θ := T.pinning.θ
        let φ := chartAction P.E θ
        let s := chartGenerator θ
        HasChartSubgroup P.E G (φ s) P.t U.K ∧
        HasChartSubgroup P.E G (φ s) P.t (rationalPoints.map m).range ∧
        ∀ b, ChartOrderBound T b →
          IsPinnedChart P.E G φ B U.origin P.t s (residueChar F) (orderOf θ) b

end Langlands.Endoscopy.Weighted
