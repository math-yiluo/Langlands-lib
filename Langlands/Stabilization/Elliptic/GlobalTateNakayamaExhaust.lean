import Langlands.Stabilization.Elliptic.GlobalTateNakayamaClass
import Langlands.Stabilization.Elliptic.AdelicTorusDescent

/-! # Every class of the adelic quotient comes from a splitting level

A locally constant cocycle of `Gal(F̄/F)` with values in `T(Ā)/T(F̄)` is invariant under
the fixing group of some finite Galois extension `E/F`, which can be chosen to split `T` and to
contain any given finite Galois extension. Its values are then fixed by `Gal(F̄/E)`, hence are
evaluations of idele classes tensor cocharacters at level `E`. -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct MonoidalCategory

namespace Langlands.Stabilization.Elliptic.GlobalTateNakayama

open Global GroupScheme Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global
open TensorGaloisPoint groupCohomology AdelicLocalization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- A finite Galois subextension of `F̄/F` is a number field. -/
theorem level_numberField (E : Level F) : NumberField E :=
  NumberField.of_module_finite F E

/-- The Galois group of a finite Galois subextension of `F̄/F`, as a finite type. -/
abbrev levelFintype (E : Level F) : Fintype Gal(E/F) :=
  Fintype.ofFinite _

attribute [local instance] level_numberField levelFintype

/-- Every class of `H¹(F, T(Ā)/T(F̄))` is the evaluated class of a cocycle at a splitting
level containing any given finite Galois extension. -/
theorem exists_level_levelClass (hT : IsTorus T.toGrp) (y : TorusAdeleH1 F T) (D : Level F) :
    ∃ E : Level F, D.1 ≤ E.1 ∧
      ∃ hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp,
        ∃ z : cocycles₁ (tensorRep F T E), levelClass F T E hs z = y := by
  classical
  obtain ⟨u, hu, huy⟩ := y.property
  obtain ⟨D', hD'⟩ := GaloisCohomology.Local.exists_finiteGalois_rightInvariant F (AC F) hu
  obtain ⟨E, hle, hs⟩ := split_larger F T hT (D ⊔ D')
  have hDE : D.1 ≤ E.1 :=
    le_trans ((FiniteGaloisIntermediateField.le_iff _ _).mp le_sup_left) hle
  have hD'E : D'.1 ≤ E.1 :=
    le_trans ((FiniteGaloisIntermediateField.le_iff _ _).mp le_sup_right) hle
  refine ⟨E, hDE, hs, ?_⟩
  have hres (σ τ : Gal(AlgebraicClosure F/F)) (h : resE F E σ = resE F E τ) :
      u.val σ = u.val τ := by
    have hm := GaloisCohomology.Local.inv_mul_mem_fixingSubgroup F (AC F) (E := E.1) h
    simpa using (hD' σ _ (IntermediateField.fixingSubgroup_le hD'E hm)).symm
  have key : ∀ {G : Type} [CommGroup G] (x y : G), x * y = y → x = 1 := fun x y hxy => by
    simpa using hxy
  have h1 : u.val 1 = 1 := by
    have h := u.property 1 1
    rw [one_mul, one_smul] at h
    exact key (G := TorusAdeleQuotient F T) _ _ (by rw [mul_comm]; exact h.symm)
  have hfix (σ n : Gal(AlgebraicClosure F/F)) (hn : n.restrictNormal E = 1) :
      n • u.val σ = u.val σ := by
    have hn' : resE F E n = 1 := hn
    have h := hres (n * σ) σ (by rw [map_mul, hn', one_mul])
    rw [u.property, hres n 1 (hn'.trans (map_one _).symm), h1, one_mul] at h
    exact h
  have hsur : Function.Surjective (resE F E) :=
    AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F)
  choose s hsec using fun g => hsur g
  choose t ht using fun g => exists_evalTensor_eq F T E hs hT (u.val (s g)) (hfix (s g))
  have hc (σ : Gal(AlgebraicClosure F/F)) :
      evalTensor F T E hs (t (resE F E σ)) = Additive.ofMul (u.val σ) :=
    (ht _).trans (congrArg Additive.ofMul (hres _ _ (hsec _)))
  have hz : t ∈ cocycles₁ (tensorRep F T E) := by
    rw [mem_cocycles₁_iff]
    intro g h
    obtain ⟨σ, rfl⟩ := hsur g
    obtain ⟨τ, rfl⟩ := hsur h
    have : Function.Injective (evalTensor F T E hs) := by
      have : IsAffine T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
      exact evalTensor_injective F T E hs
    apply this
    rw [← map_mul, hc, u.property, map_add, evalTensor_equivariant, hc, hc, toMul_ofMul,
      ofMul_mul, add_comm]
  refine ⟨⟨t, hz⟩, Subtype.ext ?_⟩
  refine Eq.trans ?_ huy
  exact congrArg (Quotient.mk _) (Subtype.ext (funext fun σ =>
    congrArg Additive.toMul (hc σ)))

section Witness

variable (E : Type) [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype Gal(E/F)]
  [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
  (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)

omit [IsGalois F E] in
/-- Evaluation of the norm-zero cochain of a lifted fundamental cocycle is the adelic
Tate cochain. -/
theorem evalTensor_normZeroCochain (a : RelativeIdeleCocycle F E)
    (b : Gal(E/F) × Gal(E/F) → Ideles E) (hb : ∀ p, QuotientGroup.mk (b p) = a p)
    (x : latRep F T E) (g : Gal(E/F)) :
    evalTensor F T E hs (Tate.normZeroCochain (classRep F E) (latRep F T E) a.toCocycle₂ x g) =
      Additive.ofMul (adelicTateCochain F T E x b g) := by
  rw [Tate.normZeroCochain, map_sum, adelicTateCochain, ofMul_prod]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact evalTensor_tmul_mk F T E hs _ _ (b (g, t)) (hb (g, t)).symm

/-- The level-`E` Tate–Nakayama map of a torsion class is represented by the inflated
adelic Tate cochain of any representative. -/
theorem levelDuality_witness (a : RelativeIdeleCocycle F E)
    (ha : a.cohomologyClass = arithmeticClasses F E)
    (b : Gal(E/F) × Gal(E/F) → Ideles E) (hb : ∀ p, QuotientGroup.mk (b p) = a p)
    (ξ : levelTorsion F T E) (x : latRep F T E)
    (hx : Representation.Coinvariants.mk (integralAction (latRep F T E)) x = ξ.val) :
    (∑ g : Gal(E/F), cocharacterLattice.galoisRepresentation F E T g x) = 0 ∧
    ∃ (z : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (TorusAdeleQuotient F T))
      (hz : IsLocallyConstant z.val), lcClass z hz = levelDuality F T E hs ξ ∧
        ∀ σ, z.val σ = adelicTateCochain F T E x b (σ.restrictNormal E) := by
  obtain ⟨hnorm, w, hw, hwe⟩ := levelClassMap_spec F T E hs a.toCocycle₂ ha ξ x hx
  refine ⟨hnorm, levelCocycle F T E hs w, levelCocycle_isLocallyConstant F T E hs w, ?_,
    fun σ => ?_⟩
  · rw [levelDuality, ← hwe, levelOfH1_H1π]
    rfl
  · rw [levelCocycle_apply]
    have h : w (resE F E σ) =
        Tate.normZeroCochain (classRep F E) (latRep F T E) a.toCocycle₂ x (resE F E σ) :=
      congrFun hw _
    rw [h, evalTensor_normZeroCochain F T E hs a b hb x, toMul_ofMul]
    rfl

omit [NumberField F] [NumberField E] [IsGalois F E] [Algebra E (AlgebraicClosure F)]
  [IsScalarTower F E (AlgebraicClosure F)] in
/-- A cocharacter of norm zero has torsion image in the coinvariants. -/
theorem mk_mem_torsion (x : latRep F T E)
    (hnorm : (∑ g : Gal(E/F), cocharacterLattice.galoisRepresentation F E T g x) = 0) :
    Representation.Coinvariants.mk (integralAction (latRep F T E)) x ∈
      Submodule.torsion ℤ (Representation.Coinvariants (integralAction (latRep F T E))) := by
  refine (Submodule.mem_torsion_iff _).mpr
    ⟨⟨(Fintype.card Gal(E/F) : ℤ), mem_nonZeroDivisors_of_ne_zero
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)⟩, ?_⟩
  rw [Submonoid.smul_def]
  change ((Fintype.card Gal(E/F) : ℕ) : ℤ) •
    Representation.Coinvariants.mk (integralAction (latRep F T E)) x = 0
  have hsum : (∑ g : Gal(E/F), (integralAction (latRep F T E)) g x) = 0 := hnorm
  calc ((Fintype.card Gal(E/F) : ℕ) : ℤ) •
        Representation.Coinvariants.mk (integralAction (latRep F T E)) x
      = ∑ _g : Gal(E/F), Representation.Coinvariants.mk (integralAction (latRep F T E)) x := by
        rw [Finset.sum_const, Finset.card_univ, natCast_zsmul]
    _ = ∑ g : Gal(E/F), Representation.Coinvariants.mk (integralAction (latRep F T E))
          ((integralAction (latRep F T E)) g x) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Representation.Coinvariants.mk_self_apply]
    _ = 0 := by rw [← map_sum, hsum, map_zero]

/-- The level-`E` Tate–Nakayama map, read on the torsion of the geometric
cocharacter coinvariants. -/
def geometricDuality (τ : TorsionCoinvariants (geometricAction F T)) : TorusAdeleH1 F T :=
  levelDuality F T E hs ((levelTransport F T E hs).symm τ)

theorem geometricDuality_add (τ τ' : TorsionCoinvariants (geometricAction F T)) :
    geometricDuality F T E hs (τ + τ') =
      geometricDuality F T E hs τ * geometricDuality F T E hs τ' := by
  rw [geometricDuality, map_add, levelDuality_add]
  rfl

theorem geometricDuality_levelTransport (ξ : levelTorsion F T E) :
    geometricDuality F T E hs (levelTransport F T E hs ξ) = levelDuality F T E hs ξ := by
  rw [geometricDuality, AddEquiv.symm_apply_apply]

theorem geometricDuality_injective (hT : IsTorus T.toGrp) :
    Function.Injective (geometricDuality F T E hs) :=
  (levelOfH1_injective F T E hs hT).comp
    ((levelClassMap F T E hs).injective.comp (levelTransport F T E hs).symm.injective)

variable (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
  [IsGalois F L] [Fintype Gal(L/F)] [Algebra L (AlgebraicClosure F)]
  [IsScalarTower F L (AlgebraicClosure F)] [IsScalarTower E L (AlgebraicClosure F)]
  (hsL : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp)

/-- The geometric reading of the Tate–Nakayama map does not change when the splitting
field is enlarged. -/
theorem geometricDuality_change :
    geometricDuality F T L hsL = geometricDuality F T E hs := by
  funext τ
  have h : (levelTransport F T L hsL).symm τ =
      torsionInclusion F T E L hs ((levelTransport F T E hs).symm τ) := by
    rw [AddEquiv.symm_apply_eq, levelTransport_change, AddEquiv.apply_symm_apply]
  rw [geometricDuality, h, levelDuality_change]
  rfl

end Witness

/-- Any finite Galois splitting field and any splitting level give the same geometric
reading of the Tate–Nakayama map. -/
theorem geometricDuality_eq_level (E : Type) [Field E] [NumberField E] [Algebra F E]
    [IsGalois F E] [Fintype Gal(E/F)] [Algebra E (AlgebraicClosure F)]
    [IsScalarTower F E (AlgebraicClosure F)]
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
    (E₀ : Level F)
    (hs₀ : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E₀)).obj T).toGrp) :
    geometricDuality F T E hs = geometricDuality F T E₀ hs₀ := by
  let i : E →ₐ[F] AlgebraicClosure F := IsScalarTower.toAlgHom F E (AlgebraicClosure F)
  have : FiniteDimensional F i.fieldRange := i.equivFieldRange.toLinearEquiv.finiteDimensional
  have : IsGalois F i.fieldRange := IsGalois.of_algEquiv i.equivFieldRange
  let R : Level F := .mk i.fieldRange
  let L : Level F := R ⊔ E₀
  have hRL : i.fieldRange ≤ L.1 :=
    (FiniteGaloisIntermediateField.le_iff R L).mp (le_sup_left : R ≤ R ⊔ E₀)
  have h0L : E₀.1 ≤ L.1 :=
    (FiniteGaloisIntermediateField.le_iff E₀ L).mp (le_sup_right : E₀ ≤ R ⊔ E₀)
  let j : E →ₐ[F] L := (IntermediateField.inclusion hRL).comp i.equivFieldRange.toAlgHom
  let : Algebra E L := j.toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  have : IsScalarTower E L (AlgebraicClosure F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hsL : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp :=
    hs.baseChange_fieldTower F E L T.toGrp
  let : Algebra E₀ L := (IntermediateField.inclusion h0L).toAlgebra
  have : IsScalarTower F E₀ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E₀ L (AlgebraicClosure F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [← geometricDuality_change F T E hs L hsL, geometricDuality_change F T E₀ hs₀ L hsL]

/-- The arithmetic Tate–Nakayama isomorphism between the torsion of the geometric
cocharacter coinvariants and `H¹(F, T(Ā)/T(F̄))`, characterized by the values of fixed
characters computed at finite Galois splitting fields. -/
theorem exists_geometric_duality (hT : IsTorus T.toGrp) :
    ∃ D : Multiplicative (TorsionCoinvariants (geometricAction F T)) ≃* TorusAdeleH1 F T,
      ∀ y κ v, HasAdelicTorusValue F T y κ v ↔
        torsionRestriction (geometricAction F T) κ (D.symm y) = v := by
  classical
  obtain ⟨E₀, -, hs₀⟩ := split_larger F T hT ⊥
  let d := geometricDuality F T E₀ hs₀
  have hinj : Function.Injective d := geometricDuality_injective F T E₀ hs₀ hT
  have hsurj : Function.Surjective d := by
    intro y
    obtain ⟨L, hle, hsL, z, hz⟩ := exists_level_levelClass F T hT y E₀
    let : Algebra E₀ L := (IntermediateField.inclusion hle).toAlgebra
    have : IsScalarTower F E₀ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower E₀ L (AlgebraicClosure F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    refine ⟨levelTransport F T L hsL ((levelClassMap F T L hsL).symm (H1π _ z)), ?_⟩
    change geometricDuality F T E₀ hs₀ _ = y
    rw [← geometricDuality_change F T E₀ hs₀ L hsL, geometricDuality_levelTransport, levelDuality,
      AddEquiv.apply_symm_apply, levelOfH1_H1π, hz]
  let Dhom : Multiplicative (TorsionCoinvariants (geometricAction F T)) →* TorusAdeleH1 F T :=
    { toFun := fun τ => d τ.toAdd
      map_one' := by
        have h := geometricDuality_add F T E₀ hs₀ 0 0
        rw [add_zero] at h
        have key : ∀ {G : Type} [CommGroup G] (x : G), x = x * x → x = 1 := fun x hx => by
          simpa using hx
        exact key (G := TorusAdeleH1 F T) _ h
      map_mul' := fun τ τ' => geometricDuality_add F T E₀ hs₀ τ.toAdd τ'.toAdd }
  have hDinj : Function.Injective Dhom := fun _ _ h => Multiplicative.toAdd.injective (hinj h)
  have hDsurj : Function.Surjective Dhom := fun y => by
    obtain ⟨τ, hτ⟩ := hsurj y
    exact ⟨Multiplicative.ofAdd τ, hτ⟩
  let D := MulEquiv.ofBijective Dhom ⟨hDinj, hDsurj⟩
  refine ⟨D, fun y κ v => ?_⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, D.symm y = Multiplicative.ofAdd τ := ⟨_, rfl⟩
  have hdτ : d τ = y := by
    rw [← D.apply_symm_apply y, hτ]
    rfl
  rw [hτ]
  constructor
  · rintro ⟨E, _, _, _, _, _, _, _, hs, x, a, b, hnorm, ha, hb, ⟨z, hz, hzy, hzσ⟩, hv⟩
    let ξ : levelTorsion F T E := ⟨_, mk_mem_torsion F T E x hnorm⟩
    obtain ⟨-, z', hz', hz'y, hz'σ⟩ := levelDuality_witness F T E hs a ha b hb ξ x rfl
    have hzz : z = z' := Subtype.ext (funext fun σ => (hzσ σ).trans (hz'σ σ).symm)
    subst hzz
    have hy : d (levelTransport F T E hs ξ) = y := by
      change geometricDuality F T E₀ hs₀ _ = y
      rw [← geometricDuality_eq_level F T E hs E₀ hs₀, geometricDuality_levelTransport]
      exact hz'y.symm.trans hzy
    have hττ : τ = levelTransport F T E hs ξ := hinj (hdτ.trans hy.symm)
    rw [hττ, torsionRestriction_apply_mk _ κ _ _ (levelTransport_val F T E hs ξ x rfl).symm]
    exact hv
  · intro hv
    obtain ⟨x, hx⟩ := Representation.Coinvariants.mk_surjective _
      ((levelTransport F T E₀ hs₀).symm τ).val
    obtain ⟨a, ha⟩ := RelativeIdeleCocycle.cohomologyClass_surjective (arithmeticClasses F E₀)
    choose b hb using fun p => QuotientGroup.mk_surjective (a p)
    obtain ⟨hnorm, z, hz, hzy, hzσ⟩ :=
      levelDuality_witness F T E₀ hs₀ a ha b hb ((levelTransport F T E₀ hs₀).symm τ) x hx
    refine ⟨E₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, hs₀, x, a, b, hnorm, ha, hb, ⟨z, hz, ?_, hzσ⟩, ?_⟩
    · rw [hzy, ← hdτ]
      rfl
    · rw [← hv, ← torsionRestriction_apply_mk _ κ _ _
        (levelTransport_val F T E₀ hs₀ ((levelTransport F T E₀ hs₀).symm τ) x hx).symm,
        AddEquiv.apply_symm_apply]

end Langlands.Stabilization.Elliptic.GlobalTateNakayama
