import Langlands.Geometry.Building.SplitTowerScalarExtension
import Langlands.Geometry.Building.QuasiSplitFiniteSeparableExtension
import Langlands.Geometry.Building.SplitGaloisScalarExtensionRigidity

/-! # Composition of scalar extensions through a split intermediate field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building

/-- A positive integral power relation on valuations becomes multiplication
of real orders on the embedded units. -/
theorem IntegerValuation.order_eq_mul_of_comap_pow {F E : Type u}
    [Field F] [Field E] [Algebra F E]
    {v : Valuation F (WithZero (Multiplicative ℤ))}
    {w : Valuation E (WithZero (Multiplicative ℤ))} {n : ℕ}
    (h : ∀ x : F, w (algebraMap F E x) = v x ^ n) (t : Fˣ) :
    IntegerValuation.order w (Units.map (algebraMap F E).toMonoidHom t) =
      (n : ℝ) * IntegerValuation.order v t := by
  simp only [IntegerValuation.order, IntegerValuation.orderUnits_toAdd]
  change ((-WithZero.log (w (algebraMap F E (t : F))) : ℤ) : ℝ) =
    (n : ℝ) * ((-WithZero.log (v (t : F)) : ℤ) : ℝ)
  rw [h, WithZero.log_pow, nsmul_eq_mul]
  push_cast
  ring

variable {k F E : Type u} [Field k] [Field F] [Field E]
  [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}

local notation "b" => algebraBaseMap k F
local notation "c" => algebraBaseMap F E
local notation "d" => algebraBaseMap k E
local notation "T_F" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "T_E" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange d) T
local notation "e" => torusTowerIso k F E T

/-- Extending the direction through a split intermediate torus gives the direct
scalar-extension direction. -/
theorem scalarExtensionDirection_splitTower {S : CommGroupScheme (Spec (CommRingCat.of k))}
    (s : S ⟶ T) (hT : IsSplitTorus (T_F).toGrp) (z : V S) :
    (cocharacterRealCongr e).symm
      (splitCocharacterBaseChange (K := E) T_F hT (scalarExtensionDirection F s z)) =
    scalarExtensionDirection E s z := by
  have hl :
      (splitCocharacterBaseChange (K := E) T_F hT).toLinearMap.comp (scalarExtensionDirection F s) =
        (cocharacterRealCongr e).toLinearMap.comp (scalarExtensionDirection E s) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r ν
    simp only [LinearMap.comp_apply, scalarExtensionDirection, cocharacterMapReal_tmul,
      LinearMap.baseChange_tmul]
    change splitCocharacterBaseChange (K := E) T_F hT
        (r ⊗ₜ[ℤ] cocharacterLattice.baseChange b T (ν ≫ s)) =
      cocharacterRealCongr e (r ⊗ₜ[ℤ] cocharacterLattice.baseChange d T (ν ≫ s))
    rw [splitCocharacterBaseChange_tmul, cocharacterRealCongr_tmul,
      cocharacterLattice.baseChange_comp_torusTowerIso]
  apply (cocharacterRealCongr e).injective
  rw [LinearEquiv.apply_symm_apply]
  exact DFunLike.congr_fun hl z

/-- A factorization of the lower torus inclusion through the intermediate torus
induces the direct scalar-extension direction after tower comparison. -/
theorem scalarExtensionDirection_tower_factor
    {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {S' : CommGroupScheme (Spec (CommRingCat.of F))}
    (s : S ⟶ T) (s' : S' ⟶ T_F) (f : (CommGroupScheme.baseChange b).obj S ⟶ S')
    (hf : f ≫ s' = (CommGroupScheme.baseChange b).map s) (hS : IsSplitTorus S.toGrp)
    (z : V S) :
    (cocharacterRealCongr e).symm (scalarExtensionDirection E s'
      (cocharacterMapReal f (splitCocharacterBaseChange (K := F) S hS z))) =
      scalarExtensionDirection E s z := by
  have hl :
      (scalarExtensionDirection E s').comp
        ((cocharacterMapReal f).comp (splitCocharacterBaseChange (K := F) S hS).toLinearMap) =
        (cocharacterRealCongr e).toLinearMap.comp (scalarExtensionDirection E s) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r ν
    change scalarExtensionDirection E s' (cocharacterMapReal f
        (splitCocharacterBaseChange (K := F) S hS (r ⊗ₜ[ℤ] ν))) =
      cocharacterRealCongr e (scalarExtensionDirection E s (r ⊗ₜ[ℤ] ν))
    rw [splitCocharacterBaseChange_tmul, cocharacterMapReal_tmul]
    simp only [LinearMap.comp_apply, scalarExtensionDirection, cocharacterMapReal_tmul,
      LinearMap.baseChange_tmul]
    change (r ⊗ₜ[ℤ] cocharacterLattice.baseChange c T_F
      ((cocharacterLattice.baseChange b S ν ≫ f) ≫ s')) =
      cocharacterRealCongr e (r ⊗ₜ[ℤ] cocharacterLattice.baseChange d T (ν ≫ s))
    rw [Category.assoc, hf, ← cocharacterLattice.baseChange_comp,
      cocharacterRealCongr_tmul, cocharacterLattice.baseChange_comp_torusTowerIso]
  apply (cocharacterRealCongr e).injective
  rw [LinearEquiv.apply_symm_apply]
  exact DFunLike.congr_fun hl z

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  [Smooth G.X.hom] {j : T.toGrp ⟶ G}
  {v : Valuation k (WithZero (Multiplicative ℤ))}
  {vF : Valuation F (WithZero (Multiplicative ℤ))}
  {w : Valuation E (WithZero (Multiplicative ℤ))}

local notation "G_F" => baseChanged k F G
local notation "G_E" => baseChanged k E G
local notation "j_F" =>
  (CategoryTheory.Functor.map (GroupScheme.baseChange b) j : CommGroupScheme.toGrp T_F ⟶ G_F)
local notation "j_E" =>
  (CategoryTheory.Functor.map (GroupScheme.baseChange d) j : CommGroupScheme.toGrp T_E ⟶ G_E)
local notation "Restrict" => @RootFunctionFamily.towerFieldRestrict k F E _ _ _ _ _ _ _ T G

private instance affineIntermediate : IsAffineHom (G_F).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

private instance affineDirect : IsAffineHom (G_E).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom d)
  infer_instance

set_option maxHeartbeats 450000 in
omit [Smooth G.X.hom] in
/-- The chart and point formulas of split scalar extension suffice to compose
it with a Galois scalar extension from the ground field. -/
theorem isGaloisScalarExtension_comp_splitTower [Normal k F]
    [hmF : Mono (j_F).hom.hom.left] [hmE : Mono (j_E).hom.hom.left]
    (D : @KPApartmentData F _ T_F G_F j_F hmF affineIntermediate (IntegerValuation.order vF))
    (A : @KPApartmentData E _ T_E G_E j_E hmE affineDirect (IntegerValuation.order w))
    (hA : @KPApartmentData.GaloisStable k E _ _ _ T G _ j hmE (IntegerValuation.order w) A)
    (hT : IsSplitTorus (T_F).toGrp) (n : ℕ)
    (α : D.Apartment → A.Apartment) (f : D.ReducedBuilding → A.ReducedBuilding)
    (hα : ∀ x, Restrict (α x).val = (x.val).rescale (n : ℝ))
    (hf : ∀ x, f (D.apartmentMap x) = A.apartmentMap (α x))
    (hequiv : ∀ g x, f (g • x) = fieldEmbeddingSectionHom k F E G g • f x)
    (hdir : ∀ (x : D.Apartment) (z : V T_F),
      α ((rootAnnihilator j_F).mkQ z +ᵥ x) =
        (rootAnnihilator j_E).mkQ ((cocharacterRealCongr e).symm
          ((splitCocharacterBaseChange (K := E) T_F hT) ((n : ℝ) • z))) +ᵥ α x)
    (hinj : Function.Injective (fun y : A.Apartment => Restrict y.val))
    (B : IntegerValuationBuildingData v G) (s : B.S ⟶ T) (m : ℕ)
    (θ : B.ReducedBuilding → D.ReducedBuilding)
    (hθ : @IsGaloisScalarExtension k _ F _ _ v vF G _ T j hmF B s D m θ) :
    @IsGaloisScalarExtension k _ E _ _ v w G _ T j hmE B s A (n * m) (f ∘ θ) := by
  refine ⟨hθ.comp_eq, ?_, ?_⟩
  · intro g x
    change f (θ (g • x)) = rationalExtend k E G g • f (θ x)
    rw [hθ.equivariant, hequiv, fieldEmbeddingSectionHom_rationalExtend]
  · obtain ⟨β, hβ, hbdir, hbfix⟩ := hθ.apartment
    refine ⟨α ∘ β, ?_, ?_, ?_⟩
    · intro x
      change f (θ (B.apartmentMap x)) = A.apartmentMap (α (β x))
      rw [hβ, hf]
    · intro x z
      change α (β ((rootAnnihilator B.i).mkQ z +ᵥ x)) =
        (rootAnnihilator j_E).mkQ (((n * m : ℕ) : ℝ) • scalarExtensionDirection E s z) +ᵥ α (β x)
      rw [hbdir, hdir, smul_smul, Nat.cast_mul]
      simp only [map_smul, scalarExtensionDirection_splitTower s hT]
    · intro x σ
      exact @KPApartmentData.galoisFixed_of_splitTowerRestrict k F E _ _ _ _ _ _ _
        T G _ j _ hmE (IntegerValuation.order w) A hA hinj (α (β x)) (β x).val
        (hbfix x) (n : ℝ) (hα (β x)) σ

end Langlands.Geometry.Building
