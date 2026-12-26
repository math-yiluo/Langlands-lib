import Langlands.Stabilization.Elliptic.GlobalTateNakayamaChange
import Langlands.ClassFieldTheory.Global.IdeleClassFundamentalTateInput
import Langlands.Endoscopy.LocalDuality.FiniteTensorProof
import Langlands.Cohomology.Tate.FreeTensorCupProof
import Langlands.Cohomology.Tate.NormZeroCocycleProof
import Langlands.Endoscopy.Cover.FiniteFieldChange
import Langlands.Stabilization.Elliptic.AdelicTorusArithmetic
import Batteries.Tactic.OpenPrivate

/-! # The arithmetic Tate–Nakayama map at a splitting level

Let `E/F` be a finite Galois extension of number fields splitting the torus `T`. The
arithmetic global fundamental class `u_{E/F}` satisfies Tate's conditions, so cup product
with it identifies the torsion of the coinvariants `X_*(T)_{Gal(E/F)}` with
`H¹(Gal(E/F), C_E ⊗ X_*(T))`. Composing with evaluation gives a map to
`H¹(F, T(Ā)/T(F̄))`. This map does not change when `E` is enlarged, and the torsion of the
coinvariants at level `E` is identified with that of the geometric cocharacters. -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct MonoidalCategory

namespace Langlands.Stabilization.Elliptic.GlobalTateNakayama

open Global GroupScheme Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global
open ClassFieldTheory.Local TensorGaloisPoint TorusTransfer groupCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] relativeIdeleAction relativeIdeleClassAction

open private Langlands.Stabilization.Elliptic.TorusTransfer.arithmetic_spec from
  Langlands.Stabilization.Elliptic.AdelicTorusArithmetic

/-- The defining properties of the arithmetic family of global fundamental classes. -/
theorem arithmetic_spec :
    FundamentalClass.Generates arithmeticClasses ∧ FundamentalClass.Restriction arithmeticClasses ∧
    FundamentalClass.Inflation arithmeticClasses ∧
    FundamentalClass.LocalCompatibility (fun p _ => (localRelativeClassFormation.{0} p).choose)
      arithmeticClasses :=
  Langlands.Stabilization.Elliptic.TorusTransfer.arithmetic_spec

section Class

variable (F : Type) [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (E : Type) [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype Gal(E/F)]

omit [Fintype Gal(E/F)] in
/-- The arithmetic fundamental class satisfies Tate's conditions on every subgroup. -/
theorem arithmetic_isTateClass [Fintype Gal(E/F)] :
    Tate.IsTateClass (classRep F E) (arithmeticClasses F E) := by
  intro S
  obtain ⟨h1, h2, h3⟩ := fundamentalClass_subgroupConditions F E arithmeticClasses
    arithmetic_spec.1 arithmetic_spec.2.1 S
  have hmem : ∀ y, y ∈ AddSubgroup.zmultiples
      ((groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype (classRep F E))) 2).hom
        (arithmeticClasses F E)) := fun y => h3 ▸ AddSubgroup.mem_top y
  refine ⟨ModuleCat.isZero_iff_subsingleton.mpr h1, ?_, fun y => ?_⟩
  · rw [← h2]
    exact addOrderOf_eq_card_of_forall_mem_zmultiples hmem
  · obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hmem y)
    exact ⟨m, hm.symm⟩

variable (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)

include hs in
/-- The finite tensor description of `H¹(Gal(E/F), C_E ⊗ X_*(T))` for the arithmetic
class. -/
theorem levelTensor_spec :
    Finite (H1 (tensorRep F T E)) ∧
    ∃! e : levelTorsion F T E ≃+ H1 (tensorRep F T E),
      ∀ a : cocycles₂ (classRep F E), H2π (classRep F E) a = arithmeticClasses F E →
        IsTensorClassMap (classRep F E) (latRep F T E) a e := by
  have : Module.Free Tate.IntegralScalar.{0} (latRep F T E) :=
    TorusPointsTensorGalois.latticeRepresentation_free F E T hs
  have : Module.Finite Tate.IntegralScalar.{0} (latRep F T E) :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F E T hs
  exact finiteTensor Tate.freeTensorCup Tate.normZeroCocycle Gal(E/F) (classRep F E)
    (latRep F T E) (arithmeticClasses F E) (arithmetic_isTateClass F E)

/-- The normalized class map at level `E`, identifying the torsion of the coinvariants with
`H¹(Gal(E/F), C_E ⊗ X_*(T))`. -/
def levelClassMap : levelTorsion F T E ≃+ H1 (tensorRep F T E) :=
  (levelTensor_spec F T E hs).2.exists.choose

theorem levelClassMap_spec (a : cocycles₂ (classRep F E))
    (ha : H2π (classRep F E) a = arithmeticClasses F E) :
    IsTensorClassMap (classRep F E) (latRep F T E) a (levelClassMap F T E hs) :=
  (levelTensor_spec F T E hs).2.exists.choose_spec a ha

variable [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]

/-- The Tate–Nakayama map at level `E`. -/
def levelDuality (ξ : levelTorsion F T E) : TorusAdeleH1 F T :=
  levelOfH1 F T E hs (levelClassMap F T E hs ξ)

theorem levelDuality_add (ξ₁ ξ₂ : levelTorsion F T E) :
    levelDuality F T E hs (ξ₁ + ξ₂) = levelDuality F T E hs ξ₁ * levelDuality F T E hs ξ₂ := by
  rw [levelDuality, map_add, levelOfH1_add]
  rfl

/-- The level-`E` Tate–Nakayama map as a homomorphism. -/
def levelDualityHom : Multiplicative (levelTorsion F T E) →* TorusAdeleH1 F T where
  toFun ξ := levelDuality F T E hs ξ.toAdd
  map_one' := by
    have h := levelDuality_add F T E hs 0 0
    rw [add_zero] at h
    have key : ∀ {G : Type} [CommGroup G] (x : G), x = x * x → x = 1 := fun x hx => by
      simpa using hx
    exact key (G := TorusAdeleH1 F T) _ h
  map_mul' ξ₁ ξ₂ := levelDuality_add F T E hs ξ₁.toAdd ξ₂.toAdd

theorem levelDualityHom_apply (ξ : levelTorsion F T E) :
    levelDualityHom F T E hs (Multiplicative.ofAdd ξ) = levelDuality F T E hs ξ := rfl

end Class

section Change

variable (F : Type) [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (E : Type) [Field E] [NumberField E] [Algebra F E]
  (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
  [IsGalois F E] [IsGalois F L]
  [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
  [Algebra L (AlgebraicClosure F)] [IsScalarTower F L (AlgebraicClosure F)]
  [IsScalarTower E L (AlgebraicClosure F)] [Fintype Gal(E/F)] [Fintype Gal(L/F)]
  (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
  (hsL : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp)

/-- The arithmetic Tate–Nakayama map does not change when the splitting field is
enlarged. -/
theorem levelDuality_change (ξ : levelTorsion F T E) :
    levelDuality F T L hsL (torsionInclusion F T E L hs ξ) = levelDuality F T E hs ξ := by
  obtain ⟨xE, hxE⟩ := RelativeIdeleCocycle.cohomologyClass_surjective (arithmeticClasses F E)
  obtain ⟨xL, hxL⟩ := RelativeIdeleCocycle.cohomologyClass_surjective (arithmeticClasses F L)
  obtain ⟨b, hb⟩ := arithmetic_spec.2.2.1 F E L xE xL hxE hxL
  refine levelOfH1_change F T E L hs hsL xE.toCocycle₂ xL.toCocycle₂ (Module.finrank E L)
    ⟨fun σ => Additive.ofMul (b σ), fun σ ρ => congrArg Additive.ofMul (hb σ ρ)⟩ ?_ ?_ _
    (levelClassMap_spec F T E hs _ hxE) _ (levelClassMap_spec F T L hsL _ hxL) ξ
  · change addOrderOf xL.cohomologyClass = _
    rw [hxL, (arithmetic_spec.1 F L).1, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
      IsGalois.card_aut_eq_finrank, mul_comm, Module.finrank_mul_finrank]

end Change

section Transport

open Representation

/-- An additive equivalence of lattices, compatible with a surjection of acting groups,
identifies the coinvariants. -/
def coinvariantsTransport {G H M N : Type} [Group G] [Group H] [AddCommGroup M]
    [AddCommGroup N] (ρ : Representation ℤ G M) (τ : Representation ℤ H N) (r : H → G)
    (hr : Function.Surjective r) (f : M ≃+ N)
    (hf : ∀ (h : H) (x : M), f (ρ (r h) x) = τ h (f x)) :
    Coinvariants ρ ≃ₗ[ℤ] Coinvariants τ :=
  LinearEquiv.ofLinearMap
    (Coinvariants.lift ρ (Coinvariants.mk τ ∘ₗ f.toAddMonoidHom.toIntLinearMap) (by
      intro g
      obtain ⟨h, rfl⟩ := hr g
      apply LinearMap.ext
      intro x
      change Coinvariants.mk τ (f (ρ (r h) x)) = Coinvariants.mk τ (f x)
      rw [hf, Coinvariants.mk_self_apply]))
    (Coinvariants.lift τ (Coinvariants.mk ρ ∘ₗ f.symm.toAddMonoidHom.toIntLinearMap) (by
      intro h
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := f.surjective y
      change Coinvariants.mk ρ (f.symm (τ h (f x))) = Coinvariants.mk ρ (f.symm (f x))
      rw [← hf, f.symm_apply_apply, f.symm_apply_apply, Coinvariants.mk_self_apply]))
    (by
      apply LinearMap.ext
      intro y
      obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective τ y
      exact congrArg (Coinvariants.mk τ) (f.apply_symm_apply v))
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective ρ x
      exact congrArg (Coinvariants.mk ρ) (f.symm_apply_apply v))

theorem coinvariantsTransport_mk {G H M N : Type} [Group G] [Group H] [AddCommGroup M]
    [AddCommGroup N] (ρ : Representation ℤ G M) (τ : Representation ℤ H N) (r : H → G)
    (hr : Function.Surjective r) (f : M ≃+ N)
    (hf : ∀ (h : H) (x : M), f (ρ (r h) x) = τ h (f x)) (x : M) :
    coinvariantsTransport ρ τ r hr f hf (Coinvariants.mk ρ x) = Coinvariants.mk τ (f x) :=
  rfl

theorem torsion_map_coinvariantsTransport {G H M N : Type} [Group G] [Group H]
    [AddCommGroup M] [AddCommGroup N] (ρ : Representation ℤ G M)
    (τ : Representation ℤ H N) (r : H → G) (hr : Function.Surjective r) (f : M ≃+ N)
    (hf : ∀ (h : H) (x : M), f (ρ (r h) x) = τ h (f x)) :
    (Submodule.torsion ℤ (Coinvariants ρ)).map
        (coinvariantsTransport ρ τ r hr f hf).toLinearMap =
      Submodule.torsion ℤ (Coinvariants τ) := by
  set e := coinvariantsTransport ρ τ r hr f hf
  ext y
  constructor
  · rintro ⟨x, ⟨n, hn⟩, rfl⟩
    refine ⟨n, ?_⟩
    change (n : ℤ) • e x = 0
    rw [← map_smul, show (n : ℤ) • x = 0 from hn, map_zero]
  · rintro ⟨n, hn⟩
    refine ⟨e.symm y, ⟨n, ?_⟩, e.apply_symm_apply y⟩
    change (n : ℤ) • e.symm y = 0
    rw [← map_smul, show (n : ℤ) • y = 0 from hn, map_zero]

/-- The induced identification of the torsion in the coinvariants. -/
def torsionTransport {G H M N : Type} [Group G] [Group H] [AddCommGroup M]
    [AddCommGroup N] (ρ : Representation ℤ G M) (τ : Representation ℤ H N) (r : H → G)
    (hr : Function.Surjective r) (f : M ≃+ N)
    (hf : ∀ (h : H) (x : M), f (ρ (r h) x) = τ h (f x)) :
    TorsionCoinvariants ρ ≃+ TorsionCoinvariants τ :=
  ((coinvariantsTransport ρ τ r hr f hf).ofSubmodules _ _
    (torsion_map_coinvariantsTransport ρ τ r hr f hf)).toAddEquiv

theorem torsionTransport_val {G H M N : Type} [Group G] [Group H] [AddCommGroup M]
    [AddCommGroup N] (ρ : Representation ℤ G M) (τ : Representation ℤ H N) (r : H → G)
    (hr : Function.Surjective r) (f : M ≃+ N)
    (hf : ∀ (h : H) (x : M), f (ρ (r h) x) = τ h (f x)) (ξ : TorsionCoinvariants ρ) :
    (torsionTransport ρ τ r hr f hf ξ).val = coinvariantsTransport ρ τ r hr f hf ξ.val :=
  rfl

end Transport

section LevelTransport

variable (F : Type) [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (E : Type) [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
  [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
  (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)

/-- Extension of cocharacters from a splitting level `E` to `F̄` identifies the torsion
in the coinvariants at level `E` with that of the geometric cocharacters. -/
def levelTransport : levelTorsion F T E ≃+ TorsionCoinvariants (geometricAction F T) :=
  torsionTransport (integralAction (latRep F T E)) (geometricAction F T)
    (AlgEquiv.restrictNormalHom E) (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F))
    (AddEquiv.ofBijective (cocharacterLattice.towerExtension F E (AlgebraicClosure F) T)
      (cocharacterLattice.towerExtension_bijective F E (AlgebraicClosure F) T hs))
    (fun σ => cocharacterLattice.towerExtension_galois F E (AlgebraicClosure F) T hs
      (σ.restrictNormal E) σ (fun x => (σ.restrictNormal_commutes E x).symm))

omit [NumberField E] in
theorem levelTransport_val (ξ : levelTorsion F T E) (x : latRep F T E)
    (hx : Representation.Coinvariants.mk (integralAction (latRep F T E)) x = ξ.val) :
    (levelTransport F T E hs ξ).val = Representation.Coinvariants.mk (geometricAction F T)
      (cocharacterLattice.towerExtension F E (AlgebraicClosure F) T x) := by
  rw [levelTransport, torsionTransport_val, ← hx, coinvariantsTransport_mk]
  rfl

variable (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
  [IsGalois F L] [Algebra L (AlgebraicClosure F)] [IsScalarTower F L (AlgebraicClosure F)]
  [IsScalarTower E L (AlgebraicClosure F)]
  (hsL : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp)

omit [NumberField E] [NumberField L] in
/-- The identification with the geometric torsion coinvariants is compatible with
enlarging the splitting field. -/
theorem levelTransport_change (ξ : levelTorsion F T E) :
    levelTransport F T L hsL (torsionInclusion F T E L hs ξ) = levelTransport F T E hs ξ := by
  obtain ⟨x, hx⟩ := Representation.Coinvariants.mk_surjective _ ξ.val
  apply Subtype.ext
  rw [levelTransport_val F T E hs ξ x hx,
    levelTransport_val F T L hsL _ (latInclusion F T E L x)
      (by rw [torsionInclusion_val, ← hx, coinvariantsInclusion_mk])]
  exact congrArg _
    (Langlands.Endoscopy.Cover.towerExtension_towerExtension F E L (AlgebraicClosure F) T x)

end LevelTransport

section Injective

variable (F : Type) [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (E : Type) [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype Gal(E/F)]
  [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
  (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)

/-- A cocycle whose evaluated class is trivial is a coboundary. -/
theorem H1π_eq_zero_of_levelClass_eq_one (hT : IsTorus T.toGrp)
    (z : cocycles₁ (classRep F E ⊗ latRep F T E)) (h : levelClass F T E hs z = 1) :
    H1π _ z = 0 := by
  have : IsAffine T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
  have h' : Quotient.mk (TwistedConjugacy.cohomologySetoid _ _) (levelCocycle F T E hs z) =
      Quotient.mk _ ⟨fun _ => 1, fun σ τ => by simp⟩ := congrArg Subtype.val h
  obtain ⟨a, ha⟩ := Quotient.exact h'
  have hfix : ∀ σ : Gal(AlgebraicClosure F/F), σ.restrictNormal E = 1 → σ • a = a := by
    intro σ hσ
    have h1 : (1 : TorusAdeleQuotient F T) =
        a⁻¹ * (evalTensor F T E hs (z (resE F E σ))).toMul * σ • a := ha σ
    rw [resE_apply, hσ, cocycles₁_map_one, map_zero, toMul_zero, mul_one] at h1
    exact (inv_mul_eq_one.mp h1.symm).symm
  obtain ⟨t, ht⟩ := exists_evalTensor_eq F T E hs hT a hfix
  refine (H1π_eq_zero_iff z).2 ⟨-t, funext fun g => ?_⟩
  change (classRep F E ⊗ latRep F T E).ρ g (-t) - -t = z g
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := E) (AlgebraicClosure F) g
  apply evalTensor_injective F T E hs
  have hσa : evalTensor F T E hs ((tensorRep F T E).ρ (resE F E σ) t) =
      Additive.ofMul (σ • a) := by
    rw [evalTensor_equivariant, ht, toMul_ofMul]
  have hc : evalTensor F T E hs (z (resE F E σ)) = Additive.ofMul (a * (σ • a)⁻¹) := by
    have h1 : (1 : TorusAdeleQuotient F T) =
        a⁻¹ * (evalTensor F T E hs (z (resE F E σ))).toMul * σ • a := ha σ
    have h2 : (evalTensor F T E hs (z (resE F E σ))).toMul = a * (σ • a)⁻¹ := by
      calc (evalTensor F T E hs (z (resE F E σ))).toMul
          = a * (a⁻¹ * (evalTensor F T E hs (z (resE F E σ))).toMul * σ • a) * (σ • a)⁻¹ := by
            group
        _ = a * (σ • a)⁻¹ := by rw [← h1, mul_one]
    rw [← h2, ofMul_toMul]
  change evalTensor F T E hs ((tensorRep F T E).ρ (resE F E σ) (-t) - -t) = _
  rw [map_neg, sub_neg_eq_add, map_add, map_neg, hσa, ht, hc, ← ofMul_inv, ← ofMul_mul,
    mul_comm]

/-- Evaluation of first cohomology classes of `C_E ⊗ X_*(T)` is injective. -/
theorem levelOfH1_injective (hT : IsTorus T.toGrp) :
    Function.Injective (levelOfH1 F T E hs) := by
  intro c c' hcc
  obtain ⟨z, rfl⟩ := exists_H1π F T E c
  obtain ⟨z', rfl⟩ := exists_H1π F T E c'
  rw [levelOfH1_H1π, levelOfH1_H1π] at hcc
  have key : ∀ {G : Type} [CommGroup G] (x y : G), x * y = y → x = 1 := fun x y hxy => by
    simpa using hxy
  have h1 : levelClass F T E hs (z - z') = 1 := by
    refine key (G := TorusAdeleH1 F T) _ (levelClass F T E hs z') ?_
    rw [← levelClass_add, sub_add_cancel, hcc]
  have h2 := H1π_eq_zero_of_levelClass_eq_one F T E hs hT (z - z') h1
  rw [map_sub, sub_eq_zero] at h2
  exact h2

end Injective

end Langlands.Stabilization.Elliptic.GlobalTateNakayama
