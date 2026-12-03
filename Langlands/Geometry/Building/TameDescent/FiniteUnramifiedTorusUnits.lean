import Langlands.Geometry.Building.TameDescent.FiniteUnramifiedUpperBuildingComparison
import Langlands.Geometry.Building.TorusUnitFixedPoint
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.Representation.Plancherel.TorusNormKernel.NormCharacter

/-! # Split torus units in the common upper building -/

set_option autoImplicit false
set_option maxHeartbeats 300000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem baseChangeCompEqIso_naturality {B S T : Scheme.{u}}
    (b : S ⟶ B) (c : T ⟶ S) (d : T ⟶ B) (h : c ≫ b = d)
    {H G : GroupScheme B} (i : H ⟶ G) :
    let e (X : GroupScheme B) := (baseChangeCompIso b c X).symm ≪≫
      eqToIso (congrArg (fun f => (GroupScheme.baseChange f).obj X) h)
    (GroupScheme.baseChange c).map ((GroupScheme.baseChange b).map i) ≫ (e G).hom =
      (e H).hom ≫ (GroupScheme.baseChange d).map i := by
  subst d
  dsimp only
  simp only [eqToIso_refl, Iso.trans_refl, Iso.symm_hom]
  exact ((Functor.mapGrpNatIso (Over.pullbackComp c b)) ≪≫ Functor.mapGrpCompIso).inv.naturality i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem towerBaseChangeIso_naturality
    (k L M : Type u) [Field k] [Field L] [Field M]
    [Algebra k L] [Algebra k M] [Algebra L M] [IsScalarTower k L M]
    {H G : GroupScheme (Spec (CommRingCat.of k))} (i : H ⟶ G) :
    (GroupScheme.baseChange (baseMap L M)).map ((GroupScheme.baseChange (baseMap k L)).map i) ≫
        (towerBaseChangeIso k L M G).hom =
      (towerBaseChangeIso k L M H).hom ≫ (GroupScheme.baseChange (baseMap k M)).map i :=
  baseChangeCompEqIso_naturality _ _ _ (baseMap_tower k L M) i

private theorem rationalExtend_map_of_square
    {L K : Type u} [Field L] [Field K] [Algebra L K]
    {H G : GroupScheme (Spec (CommRingCat.of L))}
    {H' G' : GroupScheme (Spec (CommRingCat.of K))}
    (i : H ⟶ G) (j : H' ⟶ G') (p : baseChanged L K H ⟶ H') (q : baseChanged L K G ⟶ G')
    (hi : (GroupScheme.baseChange (baseMap L K)).map i ≫ q = p ≫ j)
    (s : rationalPoints H) :
    (rationalPoints.map q).comp (rationalExtend L K G) (rationalPoints.map i s) =
      rationalPoints.map j ((rationalPoints.map p).comp (rationalExtend L K H) s) := by
  change rationalPoints.map q (rationalExtend L K G (rationalPoints.map i s)) =
    rationalPoints.map j (rationalPoints.map p (rationalExtend L K H s))
  rw [rationalExtend_map, ← rationalPoints.map_comp_apply, hi, rationalPoints.map_comp_apply]

end Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

section UpperNaturality

variable (F l L K : Type u) [Field F] [Field l] [Field L] [Field K]
  [Algebra F l] [Algebra l L] [Algebra l K] [Algebra F K] [IsScalarTower F l K]
  [Algebra L K] [IsScalarTower l L K]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem upperGroupIso_naturality
    {S G : GroupScheme (Spec (CommRingCat.of F))} (i : S ⟶ G) :
    (GroupScheme.baseChange (baseMap L K)).map ((GroupScheme.baseChange (baseMap l L)).map
        ((GroupScheme.baseChange (baseMap F l)).map i)) ≫ (upperGroupIso F l L K G).hom =
      (upperGroupIso F l L K S).hom ≫ (GroupScheme.baseChange (baseMap F K)).map i := by
  rw [upperGroupIso, upperGroupIso, Iso.trans_hom, Iso.trans_hom,
    ← Category.assoc, towerBaseChangeIso_naturality, Category.assoc,
    towerBaseChangeIso_naturality, ← Category.assoc]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The point map on common upper groups commutes with group homomorphisms. -/
private theorem upperGroupPointMap_naturality
    {S G : GroupScheme (Spec (CommRingCat.of F))} (i : S ⟶ G)
    (s : rationalPoints (baseChanged l L (baseChanged F l S))) :
    upperGroupPointMap F l L K G
        (@rationalPoints.map L _ (baseChanged l L (baseChanged F l G))
          (baseChanged l L (baseChanged F l S)) ((GroupScheme.baseChange (baseMap l L)).map
            ((GroupScheme.baseChange (baseMap F l)).map i)) s) =
      @rationalPoints.map K _ (baseChanged F K G) (baseChanged F K S)
        ((GroupScheme.baseChange (baseMap F K)).map i)
        (upperGroupPointMap F l L K S s) := by
  unfold upperGroupPointMap
  exact rationalExtend_map_of_square (L := L) (K := K)
    (H := baseChanged l L (baseChanged F l S)) (G := baseChanged l L (baseChanged F l G))
    (H' := baseChanged F K S) (G' := baseChanged F K G)
    ((GroupScheme.baseChange (baseMap l L)).map ((GroupScheme.baseChange (baseMap F l)).map i))
    ((GroupScheme.baseChange (baseMap F K)).map i)
    (upperGroupIso F l L K S).hom (upperGroupIso F l L K G).hom
    (upperGroupIso_naturality F l L K i) s

end UpperNaturality

/-- For a bijective map of valued fields, extension sends the character
kernel into the character kernel. The character norm has degree one. -/
private theorem mem_characterKernel_of_fieldIso
    {L K : Type u} [Field L] [Field K] [Algebra L K]
    (h : Function.Bijective (algebraMap L K))
    (v : Valuation L (WithZero (Multiplicative ℤ)))
    (w : Valuation K (WithZero (Multiplicative ℤ)))
    (hv : ∀ x, w (algebraMap L K x) = v x)
    {A : GroupScheme (Spec (CommRingCat.of L))} [IsAffine A.X.left]
    {s : rationalPoints A} (hs : s ∈ characterValuationKernel v A) :
    rationalExtend L K A s ∈ characterValuationKernel w (baseChanged L K A) := by
  have hrank := Module.finrank_of_bijective_algebraMap h
  let : FiniteDimensional L K := Module.finite_of_finrank_eq_succ hrank
  rw [mem_characterValuationKernel] at hs ⊢
  intro χ
  obtain ⟨x, hx⟩ := h.surjective (↑(rationalCharacterEval χ (rationalExtend L K A s)) : K)
  have hn := Plancherel.TorusNormKernel.normCharacter_eval χ s
  rw [← hx, Algebra.norm_algebraMap, hrank, pow_one] at hn
  rw [← hx, hv, ← hn]
  exact hs _

private theorem baseChange_map_mem_characterKernel
    {L K : Type u} [Field L] [Field K] [Algebra L K]
    {A : GroupScheme (Spec (CommRingCat.of L))} [IsAffine A.X.left]
    {A' : GroupScheme (Spec (CommRingCat.of K))}
    (p : baseChanged L K A ⟶ A')
    (v : Valuation L (WithZero (Multiplicative ℤ)))
    (w : Valuation K (WithZero (Multiplicative ℤ)))
    (hf : Function.Bijective (algebraMap L K)) (hv : ∀ z : L, w (algebraMap L K z) = v z)
    {s : rationalPoints A} (hs : s ∈ characterValuationKernel v A) :
    (rationalPoints.map p).comp (rationalExtend L K A) s ∈ characterValuationKernel w A' := by
  change rationalPoints.map p (rationalExtend L K A s) ∈ characterValuationKernel w A'
  exact IntegerValuation.map_mem_characterValuationKernel w p
    (mem_characterKernel_of_fieldIso hf v w hv hs)

private theorem fixed_of_equivariant_injective
    {M N X Y : Type u} [SMul M X] [SMul N Y] {θ : M → N}
    {E : X → Y} (hinj : Function.Injective E) (hE : ∀ g x, E (g • x) = θ g • E x)
    {g : M} {h : N} {y : X} (heq : θ g = h) (hfix : h • E y = E y) :
    g • y = y :=
  hinj ((hE g y).trans ((congrArg (· • E y) heq).trans hfix))

section UnitFixation

variable (F l L K : Type u) [Field F] [Field l] [Field L] [Field K]
  [Algebra F l] [Algebra l L] [Algebra l K] [Algebra F K] [IsScalarTower F l K]
  [Algebra L K] [IsScalarTower l L K]

private theorem upperGroupPointMap_mem_characterKernel
    {S : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine (baseChanged l L (baseChanged F l S)).X.left]
    (v : Valuation L (WithZero (Multiplicative ℤ)))
    (w : Valuation K (WithZero (Multiplicative ℤ)))
    (hf : Function.Bijective (algebraMap L K)) (hv : ∀ z : L, w (algebraMap L K z) = v z)
    {s : rationalPoints (baseChanged l L (baseChanged F l S))}
    (hs : s ∈ characterValuationKernel v (baseChanged l L (baseChanged F l S))) :
    upperGroupPointMap F l L K S s ∈ characterValuationKernel w (baseChanged F K S) := by
  unfold upperGroupPointMap
  exact baseChange_map_mem_characterKernel (upperGroupIso F l L K S).hom v w hf hv hs

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 450000 in
private theorem reflect_upper_torusUnit_fix
    {S G : GroupScheme (Spec (CommRingCat.of F))} (i : S ⟶ G)
    [IsAffine (baseChanged l L (baseChanged F l S)).X.left]
    (v : Valuation L (WithZero (Multiplicative ℤ)))
    (w : Valuation K (WithZero (Multiplicative ℤ)))
    (hf : Function.Bijective (algebraMap L K)) (hv : ∀ z : L, w (algebraMap L K z) = v z)
    {X Y : Type u} [MulAction (rationalPoints (baseChanged l L (baseChanged F l G))) X]
    [MulAction (rationalPoints (baseChanged F K G)) Y]
    (E : X ≃ Y)
    (hE : ∀ g x, E (g • x) = upperGroupPointMap F l L K G g • E x)
    {y : X} (hy : IsFixedByScalarTorusUnits F K w i (E y)) :
    IsFixedByScalarTorusUnits l L v ((GroupScheme.baseChange (baseMap F l)).map i) y := by
  intro s hs
  change (@rationalPoints.map L _ (baseChanged l L (baseChanged F l G))
    (baseChanged l L (baseChanged F l S)) ((GroupScheme.baseChange (baseMap l L)).map
      ((GroupScheme.baseChange (baseMap F l)).map i)) s) • y = y
  exact fixed_of_equivariant_injective E.injective hE (upperGroupPointMap_naturality F l L K i s)
    (hy _ (upperGroupPointMap_mem_characterKernel F l L K v w hf hv hs))

end UnitFixation

namespace KPBuildingDatum

section UpperComparison

variable {F l : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [Algebra F l]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {D : KPBuildingDatum G} {D' : KPBuildingDatum (baseChanged F l G)}
  {P : D.UnramifiedFixedBuildingData} {Q : D'.UnramifiedFixedBuildingData}
  [finiteAlgebra : Algebra l (inertiaFixedField F)] [IsScalarTower F l (inertiaFixedField F)]
  [upperAlgebra : Algebra (inertiaFixedField l) (inertiaFixedField F)]
  [upperTower : @IsScalarTower l (inertiaFixedField l) (inertiaFixedField F)
    inferInstance upperAlgebra.toSMul finiteAlgebra.toSMul]

local notation "K" => inertiaFixedField F
local notation "L" => inertiaFixedField l

include upperTower

/-- The upper identification reflects fixation by the units of the base
split torus, now regarded as a split torus of the finite-field group. -/
theorem UpperBuildingComparison.units_fix_of_equiv (C : UpperBuildingComparison P Q)
    (e : L ≃ₐ[l] K) (he : ∀ z : L, algebraMap L K z = e z)
    (h : IsRamificationIndex F l 1)
    {y : Q.upper.ReducedBuilding} (hy : IsFixedByUnramifiedTorusUnits F D.base.i (C.equiv y)) :
    IsFixedByUnramifiedTorusUnits l
      ((GroupScheme.baseChange (baseMap F l)).map D.base.i) y := by
  let S := D.base.S.toGrp
  have hf : Function.Bijective (algebraMap L K) := by
    rw [show (algebraMap L K : L → K) = e from funext he]
    exact e.bijective
  have hv (z : L) : MaximalUnramified.valuation F (algebraMap L K z) =
      MaximalUnramified.valuation l z := by
    rw [he, h.inertiaFixedFieldEquiv_valuation e]
  have hS : IsSplitTorus (baseChanged l L (baseChanged F l S)) :=
    (D.base.isMaximalSplitTorus.1.1.baseChange (baseMap F l)).baseChange (baseMap l L)
  let : IsAffineHom (baseChanged l L (baseChanged F l S)).X.hom := hS.isAffineHom
  let : IsAffine (baseChanged l L (baseChanged F l S)).X.left :=
    isAffine_of_isAffineHom (baseChanged l L (baseChanged F l S)).X.hom
  obtain ⟨c, t, a, ht, hC⟩ := C.chart
  exact reflect_upper_torusUnit_fix F l L K D.base.i
    (MaximalUnramified.valuation l) (MaximalUnramified.valuation F) hf hv C.equiv hC.smul_apply hy

end UpperComparison

end KPBuildingDatum
end Langlands.Geometry.Building
