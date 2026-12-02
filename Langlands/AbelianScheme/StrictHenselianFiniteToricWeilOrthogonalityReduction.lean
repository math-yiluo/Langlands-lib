import Langlands.AbelianScheme.StrictHenselianFiniteToricWeilOrthogonalityStatement
import Langlands.AbelianScheme.StrictHenselianToricWeilOrthogonalityStatement
import Langlands.GroupScheme.QuasiCompactComponentPowers

/-! # The toric orthogonality from its finite-level form -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.AlgebraicGeometry.FiniteEtale

section Restriction

variable (preservation : pullbackTensorComparisonIsIsoStatement.{u})
  (composition : PullbackTensorCompositionStatement.{u})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{u})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{u})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{u})
  (symmetry : PullbackTensorSymmetryStatement.{u})
  (stability : PicardZeroPullbackStatement.{u})
  {S : Scheme.{u}} [QuasiSeparatedSpace S] {A : AbelianScheme S}
  (hA : HasDualScheme A)
  (MA : LineBundle ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (evaluationA : tensorObj (poincareFamily A hA).obj.carrier MA.obj ≅
    structureSheaf ((relativeSpace A.X.hom).obj (dualScheme A hA)))

local notation "GA" => dualCommGroupSchemeFromEvaluation A hA preservation MA evaluationA
  stability composition unitCoherence associativity comparison symmetry
local notation "GD" => Langlands.CommGroupScheme.toGrp GA
local notation "levelPair" => finiteWeilLevelBilinearMap preservation composition unitCoherence
  associativity comparison symmetry stability hA MA evaluationA

omit [QuasiSeparatedSpace S] in
/-- The kernel lift of the restriction of a torsion point to `s` is the restriction of its
kernel lift. -/
lemma kernelLift_pointRestriction {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ S)
    (G : Grp (Over S)) [IsCommMonObj G.X] (n : ℕ)
    (x : GroupScheme.Tate.Level G (Over.mk (𝟙 S)) n) :
    GroupScheme.Tate.kernelLift G (Over.mk s) n
        (GroupScheme.Tate.pointLevelMap (Tate.pointRestriction s G) n x) =
      Tate.basePoint s ≫ GroupScheme.Tate.kernelLift G (Over.mk (𝟙 S)) n x := by
  have h : GroupScheme.Tate.kernelLevelEquiv G (Over.mk s) n
      (Additive.ofMul (Tate.basePoint s ≫ GroupScheme.Tate.kernelLift G (Over.mk (𝟙 S)) n x)) =
        GroupScheme.Tate.pointLevelMap (Tate.pointRestriction s G) n x := by
    apply GroupScheme.Tate.toSection_injective G (Over.mk s) n
    change (Tate.basePoint s ≫ GroupScheme.Tate.kernelLift G (Over.mk (𝟙 S)) n x) ≫
        (GroupScheme.kernelι (GroupScheme.multiplication G n)).hom.hom =
      Tate.basePoint s ≫ (Additive.toMul x).val
    rw [Category.assoc, GroupScheme.Tate.kernelLift_ι]
  rw [← h]
  simp only [GroupScheme.Tate.kernelLift, AddEquiv.symm_apply_apply, toMul_ofMul]

/-- A vanishing value of the finite Weil pairing on `S`-points stays zero after restriction of
both points to a point `s` of `S`. -/
lemma finiteWeilLevelBilinearMap_pointRestriction_eq_zero {Ω : Type u} [Field Ω]
    (s : Spec (.of Ω) ⟶ S) (n : ℕ) (x : GroupScheme.Tate.Level A.toGrp (Over.mk (𝟙 S)) n)
    (y : GroupScheme.Tate.Level GD (Over.mk (𝟙 S)) n)
    (h : levelPair n (Over.mk (𝟙 S)) x y = 0) :
    levelPair n (Over.mk s) (GroupScheme.Tate.pointLevelMap (Tate.pointRestriction s A.toGrp) n x)
      (GroupScheme.Tate.pointLevelMap (Tate.pointRestriction s GD) n y) = 0 := by
  rw [finiteWeilLevelBilinearMap_apply] at h ⊢
  rw [kernelLift_pointRestriction, kernelLift_pointRestriction, ← prod.comp_lift,
    Category.assoc]
  have h1 := (AddEquiv.map_eq_zero_iff _).mp h
  rw [ofMul_eq_zero] at h1
  rw [h1, MonObj.comp_one, ofMul_one, map_zero]

end Restriction

section Main

open GroupScheme.Tate.PrimeAdic (pointMap rationalPointMap rationalPointMap_tmul
  evaluation_pointMap pointMap_bijective_of_level)

/-- An element of the integral Tate twist vanishes when all its prime-power coordinates
vanish. -/
lemma _root_.Langlands.TateTwist.eq_zero_of_evaluation_eq_zero (R : Type u) [CommRing R]
    (p : ℕ) [Fact p.Prime] (x : TateTwist.Integral R p)
    (h : ∀ m, TateTwist.evaluation R p m x = 0) : x = 0 :=
  Subtype.ext (funext h)

/-- Applying a homomorphism of group schemes commutes with restricting torsion points to a
point `s` of the base. -/
lemma levelMap_pointLevelMap_pointRestriction {S : Scheme.{u}} {Ω : Type u} [Field Ω]
    (s : Spec (.of Ω) ⟶ S) {G H : Grp (Over S)} [IsCommMonObj G.X] [IsCommMonObj H.X]
    (f : G ⟶ H) (n : ℕ) (x : GroupScheme.Tate.Level G (Over.mk (𝟙 S)) n) :
    GroupScheme.Tate.levelMap (Over.mk s) f n
        (GroupScheme.Tate.pointLevelMap (Tate.pointRestriction s G) n x) =
      GroupScheme.Tate.pointLevelMap (Tate.pointRestriction s H) n
        (GroupScheme.Tate.levelMap (Over.mk (𝟙 S)) f n x) := by
  apply GroupScheme.Tate.toSection_injective H (Over.mk s) n
  exact Category.assoc (Tate.basePoint s) (Additive.toMul x).val f.hom.hom

variable {W L : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
  [HenselianLocalRing W] [IsSepClosed (ResidueField W)]
  [Field L] [Algebra W L] [IsFractionRing W L]
  {A : AbelianScheme (Spec (.of L))} (N : NeronModel W L A) {d : ℕ}
  (t : GroupScheme.splitTorus.commGroupScheme
      (Spec (.of (AlgebraicClosure (ResidueField W)))) (ULift.{u} (Fin d)) ⟶
    N.geometricSpecialFibre)
  {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ Spec (.of L)) (ℓ : ℕ) [Fact ℓ.Prime]

/-- The integral core of the reduction: if `a` is an `ℓ`-adic Tate vector of the integral
points of the Néron model whose reduction comes from the torus, and `e` is a natural number
such that the `e`-th power of every rational point of the geometric special fibre lies in the
identity component, then `e` times the `ℓ`-adic Weil pairing along the Mumford homomorphism
`λ_M` of a line bundle `M` of the restrictions of `a` and of any other integral vector `c` to
`s` vanishes. -/
lemma nsmul_primeWeilAlongHomBilinearMap_geometricPoints_eq_zero
    (hfin : StrictHenselianFiniteToricWeilOrthogonalityStatement.{u})
    (ht : Mono (CommGroupScheme.hom t)) (hℓ : IsUnit (ℓ : W))
    (P : PolarizedFiniteLevel.Prerequisites.{u})
    (compatibility : RelativeFiniteWeilTransitionStatement.{u})
    (M : LineBundle A.X.left)
    (a c : GroupScheme.Tate.PrimeAdic.Integral N.group.toGrp (Over.mk (𝟙 (Spec (.of W)))) ℓ)
    (b : GroupScheme.Tate.PrimeAdic.Integral
      (GroupScheme.splitTorus.commGroupScheme
        (Spec (.of (AlgebraicClosure (ResidueField W)))) (ULift.{u} (Fin d))).toGrp
      (Over.mk (𝟙 _)) ℓ)
    (hab : pointMap ℓ N.specialPointsHom a =
      GroupScheme.Tate.PrimeAdic.map (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom t) b)
    (e : ℕ) (he : ∀ x, x ^ e ∈
      GroupScheme.IdentityComponent.rationalIdentityKernel N.geometricSpecialFibre.toGrp) :
    e • primeWeilAlongHomBilinearMap P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability
        (PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A).hasDual
        (PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A).geometry
        (PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A).inverseBundle
        (PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A).evaluation
        compatibility (Over.mk s) ℓ
        (PolarizedFiniteLevel.lineBundleMumford P A
          (PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A) M)
        (pointMap ℓ (N.geometricPointsHom s) a) (pointMap ℓ (N.geometricPointsHom s) c) = 0 := by
  refine ((map_nsmul _ e _).symm.trans
    (congrArg _ (map_nsmul (pointMap ℓ (N.geometricPointsHom s)) e c).symm)).trans ?_
  refine TateTwist.eq_zero_of_evaluation_eq_zero _ ℓ _ (fun m => ?_)
  rw [evaluation_primeWeilAlongHomBilinearMap,
    ← finiteWeilLevelBilinearMap_alongHom]
  have hy : N.specialPointsHom (Additive.toMul ((e • c).val m)).val ∈
      GroupScheme.IdentityComponent.rationalIdentityKernel N.geometricSpecialFibre.toGrp := by
    change N.specialPointsHom (Additive.toMul (e • c.val m)).val ∈ _
    rw [toMul_nsmul, SubgroupClass.coe_pow, map_pow]
    exact he _
  have hx : (Additive.toMul (b.val m)).val ≫ (CommGroupScheme.groupHom t).hom.hom =
      N.specialPointsHom (Additive.toMul (a.val m)).val :=
    (congrArg (fun z => (Additive.toMul (z.val m)).val) hab).symm
  have hu : IsUnit ((ℓ ^ m : ℕ) : W) := by
    rw [Nat.cast_pow]
    exact hℓ.pow m
  have h := hfin W L A N d t ht (ℓ ^ m) hu P M (a.val m) ((e • c).val m) ⟨_, hx⟩ hy
  have h' := finiteWeilLevelBilinearMap_pointRestriction_eq_zero P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability
    (PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A).hasDual
    (PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A).inverseBundle
    (PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A).evaluation s (ℓ ^ m) _ _ h
  have e2 := levelMap_pointLevelMap_pointRestriction s
    (groupHom (PolarizedFiniteLevel.lineBundleMumford P A
      (PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A) M)) (ℓ ^ m)
    (GroupScheme.Tate.pointLevelMap N.genericPointsHom (ℓ ^ m) ((e • c).val m))
  exact (congrArg _ e2).trans h'

/-- **The toric orthogonality from its finite-level form.** The finite-level statement
`StrictHenselianFiniteToricWeilOrthogonalityStatement` implies
`StrictHenselianToricWeilOrthogonalityStatement`: the vectors of the fixed subspace are
rational Tate vectors of integral points of the Néron model, the toric vector comes from
integral points reducing into the torus, and after scaling by an exponent `e` killing the
component group of the geometric special fibre, the pairing is computed coordinatewise by the
finite-level statement and its restriction to the geometric point. -/
theorem strictHenselianToricWeilOrthogonality_of_finite
    (hfin : StrictHenselianFiniteToricWeilOrthogonalityStatement.{u}) :
    StrictHenselianToricWeilOrthogonalityStatement.{u} := by
  intro W L _ _ _ _ _ _ _ _ A N ℓ _ hℓ d t ht Ω _ _ s hu w P compatibility M _ v hv
  have : Smooth N.geometricSpecialFibre.toGrp.X.hom :=
    have : Smooth N.group.X.hom := N.property.smooth
    inferInstanceAs (Smooth (pullback.snd N.group.X.hom (geometricSpecialPoint W)))
  have : QuasiCompact N.geometricSpecialFibre.toGrp.X.hom :=
    have : QuasiCompact N.group.X.hom := N.property.quasiCompact
    inferInstanceAs (QuasiCompact (pullback.snd N.group.X.hom (geometricSpecialPoint W)))
  obtain ⟨e, he, hpow⟩ :=
    GroupScheme.IdentityComponent.exists_pos_pow_mem_rationalIdentityKernel
      N.geometricSpecialFibre.toGrp
  have hfix : ∀ z,
      ((N.fixedTateEquiv s ℓ hu).symm z : Tate.PrimeAdic.Rational A (Over.mk s) ℓ) =
        rationalPointMap ℓ (N.geometricPointsHom s) z := fun _ => rfl
  have hv' : v =
      rationalPointMap ℓ (N.geometricPointsHom s) (N.fixedTateEquiv s ℓ hu ⟨v, hv⟩) := by
    rw [← hfix, LinearEquiv.symm_apply_apply]
  rw [hv', LinearEquiv.symm_trans_apply, hfix]
  generalize N.fixedTateEquiv s ℓ hu ⟨v, hv⟩ = z
  induction w using TensorProduct.inductionOn generalizing z with
  | add w₁ w₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, LinearMap.add_apply, h₁, h₂, add_zero]
  | tmul q w₀ =>
    obtain ⟨u₀, hu₀⟩ :=
      (pointMap_bijective_of_level ℓ (N.specialPointsHom_level_bijective hℓ)).2
        (GroupScheme.Tate.PrimeAdic.map (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom t) w₀)
    have hs : (N.specialTateEquiv ℓ hℓ).symm (GroupScheme.Tate.PrimeAdic.rationalMap
        (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom t) (q ⊗ₜ[ℤ_[ℓ]] w₀)) = q ⊗ₜ[ℤ_[ℓ]] u₀ := by
      rw [LinearEquiv.symm_apply_eq, NeronModel.specialTateEquiv_apply, rationalPointMap_tmul,
        hu₀, GroupScheme.Tate.PrimeAdic.rationalMap_tmul]
    rw [hs, rationalPointMap_tmul]
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
    | tmul r c =>
      rw [rationalPointMap_tmul, primeRationalWeilAlongHomBilinearMap_tmul]
      have hZ := nsmul_primeWeilAlongHomBilinearMap_geometricPoints_eq_zero N t s ℓ hfin ht hℓ
        P compatibility M u₀ c w₀ hu₀ e hpow
      have he' : (e : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast he.ne'
      have hqr : q * r = (e : ℤ_[ℓ]) • (q * r * (e : ℚ_[ℓ])⁻¹) := by
        rw [Nat.cast_smul_eq_nsmul ℤ_[ℓ], nsmul_eq_mul]
        field_simp
      rw [hqr]
      refine (TensorProduct.smul_tmul _ _ _).trans ?_
      have hZ' := (Nat.cast_smul_eq_nsmul ℤ_[ℓ] e _).trans hZ
      exact (congrArg _ hZ').trans (TensorProduct.tmul_zero _ _)

end Main

end Langlands.AbelianScheme
