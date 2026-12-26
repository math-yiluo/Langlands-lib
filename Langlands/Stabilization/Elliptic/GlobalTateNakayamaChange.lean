import Langlands.Stabilization.Elliptic.GlobalTateNakayamaFixed
import Langlands.Stabilization.Elliptic.GlobalTateNakayamaTower
import Langlands.ClassFieldTheory.Global.CohomologyTowerProof
import Langlands.ClassFieldTheory.Global.CohomologyMaps

/-! # Changing the splitting level

Let `F ⊆ E ⊆ L ⊆ F̄` be number fields. Evaluation of cocharacters at ideles is compatible
with the inclusion `A_E^× → A_L^×` and the extension of cocharacters from `E` to `L`. -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct MonoidalCategory

namespace Langlands.Stabilization.Elliptic.GlobalTateNakayama

open Global GroupScheme Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global
open TensorGaloisPoint TorusTransfer groupCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] relativeIdeleAction relativeIdeleClassAction

section Adeles

variable (F : Type) [Field F] [NumberField F]
  (E : Type) [Field E] [NumberField E] [Algebra F E]
  (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra E L] [IsScalarTower F E L]

/-- The map `E ⊗ A_F → L ⊗ A_F` induced by the inclusion `E → L`. -/
abbrev tensorInclusion : E ⊗[F] Adeles F →ₐ[E] L ⊗[F] Adeles F :=
  Algebra.TensorProduct.map (Algebra.ofId E L) (AlgHom.id F (Adeles F))

/-- The tensor description of the adeles is compatible with the inclusion `A_E → A_L`. -/
theorem adeleTensor_inclusion (a : Adeles E) :
    (numberFieldAdeleTensorEquiv F L).symm (AdelicFunctoriality.adeleInclusion a) =
      tensorInclusion F E L ((numberFieldAdeleTensorEquiv F E).symm a) := by
  obtain ⟨t, rfl⟩ := (numberFieldAdeleTensorEquiv F E).surjective a
  rw [AlgEquiv.symm_apply_apply]
  apply (numberFieldAdeleTensorEquiv F L).injective
  rw [AlgEquiv.apply_symm_apply]
  induction t using TensorProduct.inductionOn with
  | tmul e x =>
    rw [Algebra.TensorProduct.map_tmul, numberFieldAdeleTensorEquiv_tmul,
      numberFieldAdeleTensorEquiv_tmul, _root_.map_mul, AdelicFunctoriality.adeleInclusion_trans,
      AdelicFunctoriality.adeleInclusion_diagonal, Algebra.ofId_apply, AlgHom.id_apply]
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]

/-- The tensor unit of an included idele. -/
theorem tensorUnit_ideleInclusion (u : Ideles E) :
    tensorUnit F L (AdelicFunctoriality.ideleInclusion u) =
      Units.map (tensorInclusion F E L).toMonoidHom (tensorUnit F E u) := by
  apply Units.ext
  exact adeleTensor_inclusion F E L (u : Adeles E)

variable [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
  [Algebra L (AlgebraicClosure F)] [IsScalarTower F L (AlgebraicClosure F)]
  [IsScalarTower E L (AlgebraicClosure F)]

omit [NumberField E] [NumberField L] in
/-- Extending coefficients from `E` through `L` to `F̄` is extending them from `E`. -/
theorem extendTensor_comp_tensorInclusion :
    (extendTensor F L).comp ((tensorInclusion F E L).restrictScalars F) = extendTensor F E := by
  apply Algebra.TensorProduct.ext'
  intro e x
  change algebraMap L (AlgebraicClosure F) (algebraMap E L e) ⊗ₜ[F] x =
    algebraMap E (AlgebraicClosure F) e ⊗ₜ[F] x
  rw [← IsScalarTower.algebraMap_apply]

variable (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- Evaluation is compatible with the inclusion of ideles and the extension of
cocharacters. -/
theorem evaluate_ideleInclusion (x : lattice F T E) (u : Ideles E) :
    evaluate F T L (cocharacterLattice.towerExtension F E L T x) (AdelicFunctoriality.ideleInclusion u) =
      evaluate F T E x u := by
  rw [evaluate_apply, evaluate_apply, tensorUnit_ideleInclusion,
    cocharacterValue_towerExtension_algebra F E L T (L ⊗[F] Adeles F),
    WeilGm.cocharacterValue_naturality F E T (CommGroupScheme.groupHom x)
      (tensorInclusion F E L), ← Lie.affineMap_comp, extendTensor_comp_tensorInclusion]

/-- Adelic evaluation is compatible with the inclusion of ideles and the extension of
cocharacters. -/
theorem adelicEvaluation_ideleInclusion (x : lattice F T E) (u : Ideles E) :
    adelicEvaluation F T L (cocharacterLattice.towerExtension F E L T x) (AdelicFunctoriality.ideleInclusion u) =
      adelicEvaluation F T E x u := by
  rw [← evaluate_mod, ← evaluate_mod, evaluate_ideleInclusion]

end Adeles

section Separation

variable {Γ : Type} [Group Γ] {M : Type} [AddCommGroup M] (ρ : Representation ℤ Γ M)

/-- A fixed character on the torsion of the coinvariants is the character itself at a
representative. -/
theorem torsionRestriction_apply_mk (κ : fixedDual ρ) (ξ : TorsionCoinvariants ρ) (x : M)
    (hx : Representation.Coinvariants.mk ρ x = ξ.val) :
    torsionRestriction ρ κ (Multiplicative.ofAdd ξ) = κ.val (Multiplicative.ofAdd x) := by
  change onCoinvariants ρ κ (Multiplicative.ofAdd ξ.val) = _
  rw [← hx]
  rfl

/-- Fixed characters separate the torsion of the coinvariants. -/
theorem torsion_eq_of_characters [Module.Finite ℤ M] (ξ₁ ξ₂ : TorsionCoinvariants ρ)
    (h : ∀ κ : fixedDual ρ, torsionRestriction ρ κ (Multiplicative.ofAdd ξ₁) =
      torsionRestriction ρ κ (Multiplicative.ofAdd ξ₂)) : ξ₁ = ξ₂ := by
  have : Finite (TorsionCoinvariants ρ) := (componentDuality ρ).1
  have : NeZero ((Monoid.exponent (Multiplicative (TorsionCoinvariants ρ)) : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have key := (CommGroup.forall_apply_eq_apply_iff
    (Multiplicative (TorsionCoinvariants ρ)) (M := ℂ)).mp (fun χ => by
      obtain ⟨κ, rfl⟩ := torsionRestriction_surjective ρ χ
      exact h κ)
  exact Multiplicative.ofAdd.injective key

end Separation

section Change

variable (F : Type) [Field F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (E : Type) [Field E] [NumberField E] [Algebra F E]
  (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
  [IsGalois F E]

/-- Restriction from `Gal(L/F)` to `Gal(E/F)`. -/
abbrev resL : Gal(L/F) →* Gal(E/F) := AlgEquiv.restrictNormalHom E

/-- The idele-class inclusion `C_E → C_L`. -/
abbrev classInclusion : classRep F E →ₗ[Tate.IntegralScalar.{0}] classRep F L :=
  ideleClassInclusionLinear F E L

/-- Extension of cocharacters from `E` to `L`, as a linear map. -/
def latInclusion : latRep F T E →ₗ[Tate.IntegralScalar.{0}] latRep F T L where
  toFun := cocharacterLattice.towerExtension F E L T
  map_add' := map_add _
  map_smul' r x := by
    have h1 : r • x = r.down • x := Int.cast_smul_eq_zsmul Tate.IntegralScalar.{0} r.down x
    have h2 : r • cocharacterLattice.towerExtension F E L T x =
        r.down • cocharacterLattice.towerExtension F E L T x :=
      Int.cast_smul_eq_zsmul Tate.IntegralScalar.{0} r.down _
    rw [RingHom.id_apply, h1, h2, map_zsmul]

omit [NumberField E] [NumberField L] [IsGalois F E] in
theorem latInclusion_apply (x : latRep F T E) :
    latInclusion F T E L x = cocharacterLattice.towerExtension F E L T x := rfl

theorem classInclusion_equivariant (g : Gal(L/F)) (c : classRep F E) :
    classInclusion F E L ((classRep F E).ρ (resL F E L g) c) =
      (classRep F L).ρ g (classInclusion F E L c) :=
  congrArg Additive.ofMul
    (ideleClassInclusion_relativeIdeleClassAut g (@Additive.toMul (IdeleClassGroup (𝓞 E) E) c))

variable (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)

omit [NumberField E] [NumberField L] in
include hs in
theorem latInclusion_equivariant (g : Gal(L/F)) (x : latRep F T E) :
    latInclusion F T E L ((latRep F T E).ρ (resL F E L g) x) =
      (latRep F T L).ρ g (latInclusion F T E L x) :=
  cocharacterLattice.towerExtension_galois F E L T hs _ g
    (fun y => (AlgEquiv.restrictNormal_commutes g E y).symm) x

include hs in
/-- Inflation of a one-cocycle from `Gal(E/F)` to `Gal(L/F)`. -/
def inflateCocycle (z : cocycles₁ (tensorRep F T E)) : cocycles₁ (tensorRep F T L) :=
  ⟨fun g => TensorProduct.map (classInclusion F E L) (latInclusion F T E L) (z (resL F E L g)), by
    rw [mem_cocycles₁_iff]
    intro g h
    change TensorProduct.map (classInclusion F E L) (latInclusion F T E L)
        (z (resL F E L (g * h))) = _
    rw [_root_.map_mul, (mem_cocycles₁_iff (A := tensorRep F T E) z).mp z.property, map_add,
      tensor_map_equivariant (resL F E L) (classInclusion F E L) (latInclusion F T E L)
        (classInclusion_equivariant F E L) (latInclusion_equivariant F T E L hs)]⟩

theorem inflateCocycle_apply (z : cocycles₁ (tensorRep F T E)) (g : Gal(L/F)) :
    inflateCocycle F T E L hs z g =
      TensorProduct.map (classInclusion F E L) (latInclusion F T E L) (z (resL F E L g)) := rfl

variable [NumberField F] [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
  [Algebra L (AlgebraicClosure F)] [IsScalarTower F L (AlgebraicClosure F)]
  [IsScalarTower E L (AlgebraicClosure F)]
  (hsL : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp)

omit [IsGalois F E] in
/-- Evaluation commutes with the inclusion `C_E ⊗ X_E → C_L ⊗ X_L`. -/
theorem evalTensor_map (t : tensorRep F T E) :
    evalTensor F T L hsL (TensorProduct.map (classInclusion F E L) (latInclusion F T E L) t) =
      evalTensor F T E hs t := by
  induction t using TensorProduct.inductionOn with
  | tmul c x =>
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (Additive.toMul c)
    rw [TensorProduct.map_tmul, evalTensor_tmul_mk F T E hs c x b hb.symm,
      evalTensor_tmul_mk F T L hsL _ _ (AdelicFunctoriality.ideleInclusion b)]
    · exact congrArg Additive.ofMul (adelicEvaluation_ideleInclusion F E L T x b)
    · change AdelicFunctoriality.ideleClassInclusion (Additive.toMul c) = _
      rw [← hb]
      rfl
  | add s t hs' ht' => rw [map_add, map_add, map_add, hs', ht']

variable [IsGalois F L] [Fintype Gal(E/F)] [Fintype Gal(L/F)]

/-- Inflation does not change the evaluated class. -/
theorem levelClass_inflate (z : cocycles₁ (tensorRep F T E)) :
    levelClass F T L hsL (inflateCocycle F T E L hs z) = levelClass F T E hs z := by
  apply Subtype.ext
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  funext σ
  change (evalTensor F T L hsL (TensorProduct.map (classInclusion F E L) (latInclusion F T E L)
    (z (resL F E L (resE F L σ))))).toMul = (evalTensor F T E hs (z (resE F E σ))).toMul
  rw [evalTensor_map F T E L hs hsL]
  congr 3
  exact (IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply E L σ).symm

end Change

section LevelH1

variable (F : Type) [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (E : Type) [Field E] [NumberField E] [Algebra F E]
  [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)] [IsGalois F E]
  [Fintype Gal(E/F)]
  (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)

omit [NumberField F] [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
  [IsGalois F E] [Fintype Gal(E/F)] in
theorem exists_H1π (c : H1 (tensorRep F T E)) :
    ∃ z : cocycles₁ (tensorRep F T E), H1π _ z = c :=
  H1_induction_on c (fun z => ⟨z, rfl⟩)

/-- Evaluation of first cohomology classes of `C_E ⊗ X_*(T)`. -/
def levelOfH1 (c : H1 (tensorRep F T E)) : TorusAdeleH1 F T :=
  levelClass F T E hs (exists_H1π F T E c).choose

theorem levelOfH1_H1π (z : cocycles₁ (tensorRep F T E)) :
    levelOfH1 F T E hs (H1π _ z) = levelClass F T E hs z :=
  levelClass_eq_of_H1π_eq F T E hs _ _ (exists_H1π F T E (H1π _ z)).choose_spec

theorem levelOfH1_add (c c' : H1 (tensorRep F T E)) :
    levelOfH1 F T E hs (c + c') = levelOfH1 F T E hs c * levelOfH1 F T E hs c' := by
  obtain ⟨z, rfl⟩ := exists_H1π F T E c
  obtain ⟨z', rfl⟩ := exists_H1π F T E c'
  rw [← map_add, levelOfH1_H1π, levelOfH1_H1π, levelOfH1_H1π, levelClass_add]

end LevelH1

section LevelChange

variable (F : Type) [Field F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (E : Type) [Field E] [NumberField E] [Algebra F E]
  (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
  [IsGalois F E] [IsGalois F L]
  (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)

/-- The torsion in the coinvariants of the cocharacters at a splitting level. -/
abbrev levelTorsion := TorsionCoinvariants (integralAction (latRep F T E))

/-- The map on coinvariants induced by extending cocharacters from `E` to `L`. -/
def coinvariantsInclusion :
    Representation.Coinvariants (integralAction (latRep F T E)) →ₗ[ℤ]
      Representation.Coinvariants (integralAction (latRep F T L)) :=
  Representation.Coinvariants.lift _
    ((Representation.Coinvariants.mk _).comp
      (latInclusion F T E L).toAddMonoidHom.toIntLinearMap) (fun g => by
    obtain ⟨g', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := E) L g
    apply LinearMap.ext
    intro x
    change Representation.Coinvariants.mk (integralAction (latRep F T L))
        (latInclusion F T E L ((latRep F T E).ρ (resL F E L g') x)) =
      Representation.Coinvariants.mk (integralAction (latRep F T L)) (latInclusion F T E L x)
    rw [latInclusion_equivariant F T E L hs]
    exact Representation.Coinvariants.mk_self_apply (integralAction (latRep F T L)) g' _)

omit [NumberField E] [NumberField L] in
theorem coinvariantsInclusion_mk (x : latRep F T E) :
    coinvariantsInclusion F T E L hs
        (Representation.Coinvariants.mk (integralAction (latRep F T E)) x) =
      Representation.Coinvariants.mk (integralAction (latRep F T L)) (latInclusion F T E L x) :=
  rfl

/-- The map on torsion coinvariants induced by extending cocharacters from `E` to `L`. -/
def torsionInclusion : levelTorsion F T E →ₗ[ℤ] levelTorsion F T L :=
  (coinvariantsInclusion F T E L hs).restrict (fun c hc => by
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff c).mp hc
    refine (Submodule.mem_torsion_iff _).mpr ⟨a, ?_⟩
    rw [Submonoid.smul_def] at ha ⊢
    rw [← map_zsmul, ha, map_zero])

omit [NumberField E] [NumberField L] in
theorem torsionInclusion_val (ξ : levelTorsion F T E) :
    (torsionInclusion F T E L hs ξ).val = coinvariantsInclusion F T E L hs ξ.val := rfl

variable [NumberField F] [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
  [Algebra L (AlgebraicClosure F)] [IsScalarTower F L (AlgebraicClosure F)]
  [IsScalarTower E L (AlgebraicClosure F)] [Fintype Gal(E/F)] [Fintype Gal(L/F)]
  (hsL : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp)

/-- Changing the splitting level: under the inflation relation between the degree-two
classes, the evaluated class of a torsion element at level `E` is the evaluated class of
its image at level `L`. -/
theorem levelOfH1_change
    (aE : cocycles₂ (classRep F E)) (aL : cocycles₂ (classRep F L)) (m : ℕ)
    (hinf : ∃ β : Gal(L/F) → classRep F L, ∀ σ ρ : Gal(L/F),
      classInclusion F E L (aE (resL F E L σ, resL F E L ρ)) + β (σ * ρ) =
        β σ + (classRep F L).ρ σ (β ρ) + m • aL (σ, ρ))
    (hord : addOrderOf (H2π (classRep F L) aL) = Fintype.card Gal(L/F))
    (hcard : m * Fintype.card Gal(E/F) = Fintype.card Gal(L/F))
    (eE : levelTorsion F T E ≃+ H1 (tensorRep F T E))
    (heE : IsTensorClassMap (classRep F E) (latRep F T E) aE eE)
    (eL : levelTorsion F T L ≃+ H1 (tensorRep F T L))
    (heL : IsTensorClassMap (classRep F L) (latRep F T L) aL eL)
    (ξ : levelTorsion F T E) :
    levelOfH1 F T L hsL (eL (torsionInclusion F T E L hs ξ)) = levelOfH1 F T E hs (eE ξ) := by
  have : Module.Free Tate.IntegralScalar.{0} (latRep F T L) :=
    TorusPointsTensorGalois.latticeRepresentation_free F L T hsL
  have : Module.Finite Tate.IntegralScalar.{0} (latRep F T L) :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F L T hsL
  have : Module.Finite ℤ (latRep F T L) := Module.Finite.trans Tate.IntegralScalar.{0} (latRep F T L)
  obtain ⟨x, hx⟩ := Representation.Coinvariants.mk_surjective (integralAction (latRep F T E)) ξ.val
  obtain ⟨hxn, zE, hzE_val, hzE⟩ := heE ξ x hx
  obtain ⟨x', hx'⟩ := Representation.Coinvariants.mk_surjective (integralAction (latRep F T L))
    (eL.symm (H1π _ (inflateCocycle F T E L hs zE))).val
  obtain ⟨hx'n, zL, hzL_val, hzL⟩ := heL _ x' hx'
  rw [AddEquiv.apply_symm_apply] at hzL
  obtain ⟨w, hw⟩ := (H1π_eq_iff zL (inflateCocycle F T E L hs zE)).mp hzL
  have hcoh : ∃ w : classRep F L ⊗[Tate.IntegralScalar.{0}] latRep F T L, ∀ g : Gal(L/F),
      Tate.normZeroCochain (classRep F L) (latRep F T L) aL x' g =
        TensorProduct.map (classInclusion F E L) (latInclusion F T E L)
          (Tate.normZeroCochain (classRep F E) (latRep F T E) aE x (resL F E L g)) +
          ((tensorRep F T L).ρ g w - w) := by
    refine ⟨w, fun g => ?_⟩
    have h1 : (tensorRep F T L).ρ g w - w = zL g - inflateCocycle F T E L hs zE g :=
      congrFun hw g
    have hzLg : zL g = Tate.normZeroCochain (classRep F L) (latRep F T L) aL x' g :=
      congrFun hzL_val g
    have hzEg : zE (resL F E L g) =
        Tate.normZeroCochain (classRep F E) (latRep F T E) aE x (resL F E L g) :=
      congrFun hzE_val _
    rw [← hzLg, ← hzEg, ← inflateCocycle_apply F T E L hs zE g]
    change zL g = _ + ((tensorRep F T L).ρ g w - w)
    rw [h1]
    abel
  have hκ := fun κ => character_eq_of_inflation (D := latRep F T E) (π := resL F E L)
    (AlgEquiv.restrictNormalHom_surjective (K₁ := E) L) (classInclusion F E L)
    (classInclusion_equivariant F E L) (latInclusion F T E L)
    (latInclusion_equivariant F T E L hs) aE aL m hinf hord hcard x hxn x' hx'n hcoh κ
  have hξ : torsionInclusion F T E L hs ξ = eL.symm (H1π _ (inflateCocycle F T E L hs zE)) := by
    apply torsion_eq_of_characters
    intro κ
    rw [torsionRestriction_apply_mk _ κ _ (latInclusion F T E L x)
        (by rw [torsionInclusion_val, ← hx, coinvariantsInclusion_mk]),
      torsionRestriction_apply_mk _ κ _ x' hx']
    exact (hκ κ).symm
  rw [hξ, AddEquiv.apply_symm_apply, levelOfH1_H1π, levelClass_inflate, ← levelOfH1_H1π, hzE]

end LevelChange

end Langlands.Stabilization.Elliptic.GlobalTateNakayama
