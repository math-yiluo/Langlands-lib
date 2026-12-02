import Langlands.GroupScheme.Rational.RootPointLieTorusCommutator
import Langlands.GroupScheme.Rational.RootSubgroupGaloisTransport
import Langlands.GroupScheme.Lie.WeightSupportGalois
import Langlands.GroupScheme.Torus.WeightBaseChange

/-! # Galois transport of the root-point Lie comparisons -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.RelativeRoot

set_option backward.isDefEq.respectTransparency false

open GaloisPointComparison

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
    {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]

local notation "b" => algebraBaseMap k K
local notation "G_K" => Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G
local notation "T_K" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k K)) T

private local instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

section Tests

variable (σ : K ≃ₐ[k] K) {A : Type u} [CommRing A] [Algebra K A]

local notation "Aσ" => Lie.GaloisTestAlgebra σ A

omit [IsAffineHom G.X.hom] in
/-- Precomposing a dual-number test with the coefficient automorphism
gives a linear map into the test algebra with its twisted scalar structure. -/
def galoisDualNumberTestMap (f : DualNumber K →ₐ[K] A) : DualNumber K →ₐ[K] Aσ :=
  let cσ := GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of k) σ.toAlgHom
  { toRingHom := f.toRingHom.comp cσ.toRingHom
    commutes' c := by
      change f ⟨σ c, σ 0⟩ = algebraMap K A (σ c)
      rw [map_zero]
      exact f.commutes (σ c) }

variable [Algebra k A] [IsScalarTower k K A]

omit [IsAffineHom G.X.hom] in
private theorem affineBaseChangeEquiv_rationalCoeff (v : rationalPoints G_K) :
    Lie.affineBaseChangeEquiv k K G K (rationalCoeffEquiv K G_K v) =
      baseChangeCoeffEquiv k K G v := by
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left, rationalCoeffEquiv_left, baseChangeCoeffEquiv_left]

omit [IsAffineHom G.X.hom] in
private theorem affineBaseChangeEquiv_rationalConjugate_test (v : rationalPoints G_K) :
    Lie.affineBaseChangeEquiv k K G A (Lie.affineMap G_K (Algebra.ofId K A)
      (rationalCoeffEquiv K G_K (rationalConjugate k K G σ v))) =
    Lie.affineBaseChangeEquiv k K G Aσ (Lie.affineMap G_K (Algebra.ofId K Aσ)
      (rationalCoeffEquiv K G_K v)) := by
  rw [Lie.affineBaseChangeEquiv_naturality, Lie.affineBaseChangeEquiv_naturality,
    affineBaseChangeEquiv_rationalCoeff, affineBaseChangeEquiv_rationalCoeff,
    baseChangeCoeffEquiv_rationalConjugate]
  change Lie.affineMap G ((Algebra.ofId K A).restrictScalars k)
      (Lie.affineMap G σ.toAlgHom (baseChangeCoeffEquiv k K G v)) = _
  rw [← Lie.affineMap_comp]
  rfl

private theorem affineBaseChangeEquiv_galoisTangent_test (f : DualNumber K →ₐ[K] A)
    (g : DualNumber K →ₐ[K] Aσ)
    (hg : g.restrictScalars k = (f.restrictScalars k).comp
      (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of k) σ.toAlgHom))
    (X : Additive (lieKernel G_K K)) :
    Lie.affineBaseChangeEquiv k K G A
        (Lie.affineMap G_K f (Lie.baseChangeGaloisEquiv k K G σ X).toMul.val) =
      Lie.affineBaseChangeEquiv k K G Aσ (Lie.affineMap G_K g X.toMul.val) := by
  let e := Lie.kernelBaseChangeLinearEquiv k K G K
  have h : e (Lie.baseChangeGaloisEquiv k K G σ X) =
      lieKernelMapLinear G σ.toAlgHom (e X) := by
    rw [Lie.baseChangeGaloisEquiv_apply]
    exact LinearEquiv.apply_symm_apply e _
  have hp := congrArg (fun Y : Additive (lieKernel G K) => Y.toMul.val) h
  change Lie.affineBaseChangeEquiv k K G (DualNumber K)
      (Lie.baseChangeGaloisEquiv k K G σ X).toMul.val =
    Lie.affineMap G (GeneralLinear.DualNumber.coefficientAlgMap
      (R := CommRingCat.of k) σ.toAlgHom)
      (Lie.affineBaseChangeEquiv k K G (DualNumber K) X.toMul.val) at hp
  rw [Lie.affineBaseChangeEquiv_naturality, Lie.affineBaseChangeEquiv_naturality,
    hp, ← Lie.affineMap_comp, hg]
  rfl

end Tests

set_option maxHeartbeats 600000 in
/-- Galois conjugation transports the infinitesimal torus commutator condition,
including its subgroup modulus. -/
theorem IsTorusCommutatorTangent.galois
    (i : T.toGrp ⟶ G) (σ : K ≃ₐ[k] K) {a : characterLattice T_K}
    {N : SubgroupFunctor G_K} {v : rationalPoints G_K} {X : Additive (lieKernel G_K K)}
    (h : IsTorusCommutatorTangent ((GroupScheme.baseChange b).map i) a N v X) :
    IsTorusCommutatorTangent ((GroupScheme.baseChange b).map i)
      (characterLattice.galoisRepresentation k K T σ a)
      (SubgroupFunctor.galoisTransport k K G σ N)
      (rationalConjugate k K G σ v) (Lie.baseChangeGaloisEquiv k K G σ X) := by
  intro A _ _ f t ht
  let : Algebra k A := Algebra.compHom A (algebraMap k K)
  let : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq' rfl
  let Aσ := Lie.GaloisTestAlgebra σ A
  let tσ := Lie.galoisTestPoint k K σ A T.toGrp t
  let cσ := GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of k) σ.toAlgHom
  let g := galoisDualNumberTestMap k K σ f
  have hc : cσ (1 + TrivSqZeroExt.inr (1 : K)) = 1 + TrivSqZeroExt.inr (1 : K) := by
    rw [map_add, map_one]
    congr 1
    apply TrivSqZeroExt.ext
    · exact map_zero σ
    · exact map_one σ
  have hg : (Lie.characterValue a tσ : Aσ) = g (1 + TrivSqZeroExt.inr (1 : K)) := by
    rw [Lie.characterValue_galoisRepresentation] at ht
    change (Lie.characterValue a tσ : Aσ) = f (cσ (1 + TrivSqZeroExt.inr (1 : K)))
    rwa [hc]
  let iK := (GroupScheme.baseChange b).map i
  let vA := Lie.affineMap G_K (Algebra.ofId K A)
    (rationalCoeffEquiv K G_K (rationalConjugate k K G σ v))
  let vσ := Lie.affineMap G_K (Algebra.ofId K Aσ) (rationalCoeffEquiv K G_K v)
  let z := (Lie.affineMap G_K f (Lie.baseChangeGaloisEquiv k K G σ X).toMul.val)⁻¹ *
    ((t ≫ iK.hom.hom) * vA * (t ≫ iK.hom.hom)⁻¹ * vA⁻¹)
  let zσ := (Lie.affineMap G_K g X.toMul.val)⁻¹ *
    ((tσ ≫ iK.hom.hom) * vσ * (tσ ≫ iK.hom.hom)⁻¹ * vσ⁻¹)
  have heq : Lie.galoisTestPoint k K σ A G z = zσ := by
    apply (Lie.affineBaseChangeEquiv k K G Aσ).injective
    rw [Lie.affineBaseChangeEquiv_galoisTestPoint]
    dsimp only [z, zσ, iK]
    simp only [map_mul, map_inv, Lie.affineBaseChangeEquiv_target]
    rw [show Lie.affineBaseChangeEquiv k K T.toGrp Aσ tσ =
        Lie.affineBaseChangeEquiv k K T.toGrp A t from
      Lie.affineBaseChangeEquiv_galoisTestPoint k K σ A T.toGrp t,
      show Lie.affineBaseChangeEquiv k K G A vA =
        Lie.affineBaseChangeEquiv k K G Aσ vσ from
      affineBaseChangeEquiv_rationalConjugate_test k K G σ v,
      affineBaseChangeEquiv_galoisTangent_test k K G σ f g rfl X]
  have hz : zσ ∈ N.carrier _ := h Aσ g tσ hg
  rw [← heq] at hz
  have h' := N.comp_mem (Lie.galoisTestIso k K σ A).hom hz
  change z ∈ (SubgroupFunctor.descentTransport b (galoisBaseMap k K σ)
    (galoisBaseMap_over k K σ) G N).carrier _
  rw [SubgroupFunctor.mem_descentTransport_iff_descentPoint]
  simpa only [Lie.galoisTestPoint, Iso.hom_inv_id_assoc] using h'

omit [IsAffineHom G.X.hom] in
private theorem galoisTransport_bot (σ : K ≃ₐ[k] K) :
    SubgroupFunctor.galoisTransport k K G σ (⊥ : SubgroupFunctor G_K) = ⊥ := by
  apply SubgroupFunctor.ext
  intro W
  apply Subgroup.ext
  intro z
  change z ∈ (SubgroupFunctor.descentTransport b (galoisBaseMap k K σ)
    (galoisBaseMap_over k K σ) G ⊥).carrier W ↔ _
  have h1 : descentPoint b (galoisBaseMap k K σ) (galoisBaseMap_over k K σ) G W 1 = 1 := by
    apply (baseChangePointsEquiv b G ((Over.map (galoisBaseMap k K σ)).obj W)).injective
    rw [baseChangePointsEquiv_descentPoint, map_one, map_one, MonObj.comp_one]
  rw [SubgroupFunctor.mem_descentTransport_iff_descentPoint,
    SubgroupFunctor.bot_carrier, SubgroupFunctor.bot_carrier,
    Subgroup.mem_bot, Subgroup.mem_bot, ← h1]
  exact (descentPoint_injective b (galoisBaseMap k K σ)
    (galoisBaseMap_over k K σ) G W).eq_iff

section Roots

variable (i : T.toGrp ⟶ G) (σ : K ≃ₐ[k] K)

local notation "i_K" => CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap k K)) i
local notation "σ₁" => characterLattice.galoisRepresentation k K T σ

/-- Semilinear transport sends an adjoint weight vector to the conjugate weight space. -/
theorem galois_mem_weightSpace {a : characterLattice T_K} {X : Additive (lieKernel G_K K)}
    (hX : X ∈ weightSpace i_K a) :
    Lie.baseChangeGaloisEquiv k K G σ X ∈ weightSpace i_K (σ₁ a) := by
  rw [← actionWeightSpace_conjugation, ← AutomorphicAction.baseChange_conjugation]
  apply galois_mem_actionWeightSpace k K (AutomorphicAction.conjugation i) σ a
  simpa only [AutomorphicAction.baseChange_conjugation, actionWeightSpace_conjugation] using hX

/-- The infinitesimal torus commutator without a modulus identifies the
Galois conjugate of the original tangent. -/
theorem IsTorusCommutatorTangent.galois_eq_of_bot
    (hS : IsSplitTorus (T_K).toGrp)
    {a : characterLattice T_K} (ha' : σ₁ a ≠ 0)
    {v : rationalPoints G_K} {X Y : Additive (lieKernel G_K K)}
    (hX : IsTorusCommutatorTangent i_K a ⊥ v X)
    (hY : IsTorusCommutatorTangent i_K (σ₁ a) ⊥ (rationalConjugate k K G σ v) Y) :
    Lie.baseChangeGaloisEquiv k K G σ X = Y := by
  have h := hX.galois k K G i σ
  rw [galoisTransport_bot k K G σ] at h
  exact h.eq_of_bot hS ha' hY

/-- Transport of the doubled-root commutator condition transports its modulus
to the double of the conjugate root. -/
theorem IsTorusCommutatorTangent.galois_double
    {a : characterLattice T_K} {v : rationalPoints G_K} {X : Additive (lieKernel G_K K)}
    (hX : IsTorusCommutatorTangent i_K a (subgroup i_K (2 • a)) v X)
    : IsTorusCommutatorTangent i_K (σ₁ a) (subgroup i_K (2 • σ₁ a))
        (rationalConjugate k K G σ v) (Lie.baseChangeGaloisEquiv k K G σ X) := by
  have h := hX.galois k K G i σ
  rw [subgroup_galoisTransport k K i σ, map_nsmul] at h
  exact h

set_option maxHeartbeats 800000 in
/-- **Galois equivariance of the point-to-Lie map of a root without higher multiples.**
Coefficient conjugation by `σ` sends the Lie vector `θ_a(v)` of a rational point `v` of
`U_a` to the Lie vector `θ_{σa}(σ v)` of its conjugate. -/
theorem rootPointLieEquiv_galois
    [Smooth (Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G).X.hom]
    (hS : IsSplitTorus (T_K).toGrp)
    {a : characterLattice T_K} (ha : a ≠ 0) (hhigh : HasNoHigherRoots i_K a)
    (ha' : σ₁ a ≠ 0) (hhigh' : HasNoHigherRoots i_K (σ₁ a))
    (v : (subgroup i_K a).carrier (Over.mk (𝟙 _)))
    (hv : rationalConjugate k K G σ v.val ∈ (subgroup i_K (σ₁ a)).carrier (Over.mk (𝟙 _))) :
    Lie.baseChangeGaloisEquiv k K G σ
        ((rootPointLieEquiv hS i_K ha hhigh (Additive.ofMul v) : weightSpace i_K a) :
          Additive (lieKernel G_K K)) =
      ((rootPointLieEquiv hS i_K ha' hhigh' (Additive.ofMul ⟨_, hv⟩) :
          weightSpace i_K (σ₁ a)) : Additive (lieKernel G_K K)) :=
  IsTorusCommutatorTangent.galois_eq_of_bot k K G i σ hS ha'
    (rootPointLieEquiv_isTorusCommutatorTangent hS i_K ha hhigh v)
    (rootPointLieEquiv_isTorusCommutatorTangent hS i_K ha' hhigh' ⟨_, hv⟩)

set_option maxHeartbeats 800000 in
/-- The doubled-root commutator condition identifies the Galois conjugate of a
weight-`a` tangent among the vectors of the conjugate weight. -/
theorem IsTorusCommutatorTangent.galois_eq_of_double
    [Smooth (Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G).X.hom]
    (hS : IsSplitTorus (T_K).toGrp) {a : characterLattice T_K}
    (ha' : σ₁ a ≠ 0) (h2 : HasNoHigherRoots i_K (2 • σ₁ a))
    {v : rationalPoints G_K} {X : weightSpace i_K a} {Y : weightSpace i_K (σ₁ a)}
    (hX : IsTorusCommutatorTangent i_K a (subgroup i_K (2 • a)) v X.val)
    (hY : IsTorusCommutatorTangent i_K (σ₁ a) (subgroup i_K (2 • σ₁ a))
      (rationalConjugate k K G σ v) Y.val) :
    Lie.baseChangeGaloisEquiv k K G σ X.val = Y.val := by
  have hmem := galois_mem_weightSpace k K G i σ X.2
  exact congrArg Subtype.val
    (IsTorusCommutatorTangent.eq_of_double hS ha' h2
      (X := ⟨_, hmem⟩) (hX.galois_double k K G i σ) hY)

end Roots

end Langlands.GroupScheme.RelativeRoot
