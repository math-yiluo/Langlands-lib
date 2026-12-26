import Langlands.Endoscopy.Weighted.FacetFrobeniusDescent
import Langlands.GroupScheme.Descent.GaloisConjugateDifferential
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.Reductive.AlgebraicExtensionAscent
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof

/-! # Frobenius forms from Frobenius-compatible geometric isomorphisms

A group `G` over the finite field `k` with an isomorphism
`ψ : G_kbar ≅ (Γ.S.G)_kbar` satisfying the `frobenius` clause of
`GeometricGrading.Form` on `kbar`-points gives a Frobenius form of `Γ`
(`GeometricGrading.Form.ofFrobenius`). The `lie` clause follows: the
differential of `ψ` intertwines the arithmetic Frobenius with
`GeometricGrading.twistLie`, and a Frobenius-fixed geometric Lie vector of `G`
is rational. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GradedNilpotent
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

section Field

variable {k : Type r} [Field k] [Finite k]

local notation "kbar" => AlgebraicClosure k
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k kbar)) G

attribute [local instance] frobeniusAffineBaseChange

/-- An element of the algebraic closure of a finite field fixed by the
arithmetic Frobenius lies in the finite field. -/
theorem mem_range_of_arithmeticFrobenius_eq {z : kbar} (hz : arithmeticFrobenius k z = z) :
    z ∈ Set.range (algebraMap k kbar) := by
  classical
  let := Fintype.ofFinite k
  have hq : 1 < Fintype.card k := Fintype.one_lt_card
  let P : Polynomial kbar := Polynomial.X ^ Fintype.card k - Polynomial.X
  have hP : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero kbar hq
  have hroot (u : kbar) (hu : u ^ Fintype.card k = u) : u ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, hu, sub_self]
  have himg : Finset.univ.image (algebraMap k kbar) ⊆ P.roots.toFinset := by
    intro u hu
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hu
    exact hroot _ (by rw [← map_pow, FiniteField.pow_card])
  have hcard : P.roots.toFinset.card ≤ (Finset.univ.image (algebraMap k kbar)).card := by
    rw [Finset.card_image_of_injective _ (algebraMap k kbar).injective, Finset.card_univ]
    calc P.roots.toFinset.card ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = Fintype.card k := FiniteField.X_pow_card_sub_X_natDegree_eq kbar hq
  have heq := Finset.eq_of_subset_of_card_le himg hcard
  have hzr : z ∈ P.roots.toFinset := hroot z hz
  rw [← heq] at hzr
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hzr
  exact ⟨a, ha⟩

/-- A geometric Lie vector fixed by the arithmetic Frobenius is the extension of
a rational Lie vector. -/
theorem exists_lieKernelMapLinear_eq_of_frobenius_smul (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (X : Additive (lieKernel G kbar))
    (hX : arithmeticFrobenius k • X = X) :
    ∃ X₀ : Additive (lieKernel G k), lieKernelMapLinear G (Algebra.ofId k kbar) X₀ = X := by
  let c := Lie.finiteCoordinates G
  have hc (j) : c.equiv (CommAlgCat.of k kbar) X j ∈ Set.range (algebraMap k kbar) := by
    apply mem_range_of_arithmeticFrobenius_eq
    have hn :
        c.equiv (CommAlgCat.of k kbar)
            (lieKernelMapLinear G (arithmeticFrobenius k).toAlgHom X) =
          fun j => arithmeticFrobenius k (c.equiv (CommAlgCat.of k kbar) X j) :=
      c.naturality (CommAlgCat.ofHom (arithmeticFrobenius k).toAlgHom) X
    have hX' : lieKernelMapLinear G (arithmeticFrobenius k).toAlgHom X = X := hX
    rw [hX'] at hn
    exact congrFun hn.symm j
  let f : Fin (Module.finrank k (Additive (lieKernel G k))) → k := fun j => (hc j).choose
  refine ⟨(c.equiv (CommAlgCat.of k k)).symm f, ?_⟩
  apply (c.equiv (CommAlgCat.of k kbar)).injective
  have hn :
      c.equiv (CommAlgCat.of k kbar)
          (lieKernelMapLinear G (Algebra.ofId k kbar) ((c.equiv (CommAlgCat.of k k)).symm f)) =
        fun j => algebraMap k kbar (c.equiv (CommAlgCat.of k k)
          ((c.equiv (CommAlgCat.of k k)).symm f) j) :=
    c.naturality (CommAlgCat.ofHom (Algebra.ofId k kbar)) _
  exact hn.trans (by
    rw [LinearEquiv.apply_symm_apply]
    funext j
    exact (hc j).choose_spec)

end Field

/-- Morphisms into the spectrum of the base ring, viewed over itself, are unique. -/
theorem hom_ext_algSpec_self {R : CommRingCat.{r}} {T : Over (Spec R)}
    (p q : T ⟶ (algSpec R).obj (Opposite.op (CommAlgCat.of R R))) : p = q := by
  have h : ((algSpec R).obj (Opposite.op (CommAlgCat.of R R))).hom = 𝟙 _ := by
    rw [algSpec_obj_hom]
    change Spec.map (CommRingCat.ofHom (RingHom.id R)) = _
    rw [CommRingCat.ofHom_id, Spec.map_id]
    rfl
  apply Over.OverMorphism.ext
  have hp := Over.w p
  have hq := Over.w q
  rw [h, Category.comp_id] at hp hq
  exact hp.trans hq.symm

/-- The base as a point of the spectrum of the base ring over itself. -/
def algSpecSelf (R : CommRingCat.{r}) :
    Over.mk (𝟙 (Spec R)) ⟶ (algSpec R).obj (Opposite.op (CommAlgCat.of R R)) :=
  Over.homMk (𝟙 _) (by
    rw [algSpec_obj_hom]
    change 𝟙 _ ≫ Spec.map (CommRingCat.ofHom (RingHom.id R)) = _
    rw [CommRingCat.ofHom_id, Spec.map_id]
    rfl)

section Ring

variable {k K : Type r} [CommRing k] [CommRing K] [Algebra k K]

local notation "extK" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G

/-- Base change along a ring map keeps the structure morphism affine. -/
local instance frobeniusFormAffineBaseChange {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] : IsAffineHom (extK G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

variable {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- The constant morphism of a geometric group to a point given over the base. -/
def constantHom (c : Lie.AffinePoints (extK H) K) : (extK G).X ⟶ (extK H).X :=
  toUnit _ ≫ algSpecSelf (CommRingCat.of K) ≫ c

omit [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] in
theorem comp_constantHom (c : Lie.AffinePoints (extK H) K) {T : Over (Spec (CommRingCat.of K))}
    (t : T ⟶ (extK G).X) (p : T ⟶ (algSpec (CommRingCat.of K)).obj
      (Opposite.op (CommAlgCat.of (CommRingCat.of K) K))) :
    t ≫ constantHom (G := G) c = p ≫ c := by
  unfold constantHom
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  exact hom_ext_algSpec_self _ _

/-- The differential of a homomorphism of base changes, read on the Lie
algebras of the original groups with coefficients in the extension. -/
def baseChangeLie (f : (extK G) ⟶ extK H) (Z : Additive (lieKernel G K)) :
    Additive (lieKernel H K) :=
  Lie.kernelBaseChangeLinearEquiv k K H K
    (Lie.targetMapLinear f K ((Lie.kernelBaseChangeLinearEquiv k K G K).symm Z))

omit [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] in
/-- The differential does not depend on whether the coefficients are taken as
a ring or as an object of `CommRingCat`. -/
theorem targetMapLinear_coefficient_eq [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (f : (extK G) ⟶ extK H) (W : Additive (lieKernel (extK G) K)) :
    Lie.targetMapLinear f K W = Lie.targetMapLinear f (CommRingCat.of K) W :=
  rfl

theorem baseChangeLie_inv_hom (ψ : (extK G) ≅ extK H) (Z : Additive (lieKernel G K)) :
    baseChangeLie ψ.inv (baseChangeLie ψ.hom Z) = Z := by
  unfold baseChangeLie
  rw [LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply, ← Lie.targetMapLinear_comp,
    Iso.hom_inv_id, Lie.targetMapLinear_id, LinearMap.id_apply, LinearEquiv.apply_symm_apply]

theorem baseChangeLie_hom_inv (ψ : (extK G) ≅ extK H) (Y : Additive (lieKernel H K)) :
    baseChangeLie ψ.hom (baseChangeLie ψ.inv Y) = Y := by
  unfold baseChangeLie
  rw [LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply, ← Lie.targetMapLinear_comp,
    Iso.inv_hom_id, Lie.targetMapLinear_id, LinearMap.id_apply, LinearEquiv.apply_symm_apply]

set_option maxHeartbeats 200000 in
omit [IsAffineHom G.X.hom] in
/-- The adjoint action of the base change, read through the base-change
identification of Lie algebras. -/
theorem adjoint_baseChange_symm (c : Lie.AffinePoints H K)
    (V : Additive (lieKernel (extK H) K)) :
    adjoint (extK H) K ((Lie.affineBaseChangeEquiv k K H K).symm c) V =
      (Lie.kernelBaseChangeLinearEquiv k K H K).symm
        (adjoint H K c (Lie.kernelBaseChangeLinearEquiv k K H K V)) := by
  apply (Lie.kernelBaseChangeLinearEquiv k K H K).injective
  refine (Lie.kernelBaseChangeLinearEquiv_adjoint k K H _ V).trans ?_
  rw [MulEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

set_option maxHeartbeats 200000 in
/-- A homomorphism that is, as a morphism of schemes, a conjugate of another
homomorphism followed by a third one has the corresponding differential. -/
theorem baseChangeLie_eq_of_hom_eq (ψ φ : (extK G) ⟶ extK H) (α : (extK H) ⟶ extK H)
    (c : Lie.AffinePoints H K)
    (h : ψ.hom.hom = (constantHom ((Lie.affineBaseChangeEquiv k K H K).symm c) * φ.hom.hom *
      (constantHom ((Lie.affineBaseChangeEquiv k K H K).symm c))⁻¹) ≫ α.hom.hom)
    (Z : Additive (lieKernel G K)) :
    baseChangeLie ψ Z = baseChangeLie α (adjoint H K c (baseChangeLie φ Z)) := by
  set c' := (Lie.affineBaseChangeEquiv k K H K).symm c with hc'
  have hc (W : Additive (lieKernel (extK G) K)) :
      W.toMul.val ≫ constantHom (G := G) c' = Lie.constant (extK H) c' := by
    simp only [Lie.constant, Lie.affineMap_apply]
    exact comp_constantHom c' _ _
  have hL (W : Additive (lieKernel (extK G) K)) :
      Lie.targetMapLinear ψ K W = Lie.targetMapLinear α K
        (adjoint (extK H) K c' (Lie.targetMapLinear φ K W)) := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change W.toMul.val ≫ ψ.hom.hom = (Lie.constant (extK H) c' * (W.toMul.val ≫ φ.hom.hom) *
      (Lie.constant (extK H) c')⁻¹) ≫ α.hom.hom
    rw [h, ← Category.assoc, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, hc]
  unfold baseChangeLie
  rw [hL, hc', adjoint_baseChange_symm]

set_option maxHeartbeats 200000 in
omit [IsAffineHom H.X.hom] in
/-- The coefficient action of `σ` on the Lie algebra of `G`, read on the Lie
algebra of the base change, is the Galois map of `σ`. -/
theorem kernelBaseChange_symm_lieKernelMap (σ : K ≃ₐ[k] K) (Z : Additive (lieKernel G K)) :
    (Lie.kernelBaseChangeLinearEquiv k K G K).symm (lieKernelMapLinear G σ.toAlgHom Z) =
      Lie.baseChangeGaloisEquiv k K G σ ((Lie.kernelBaseChangeLinearEquiv k K G K).symm Z) :=
  ((Lie.baseChangeGaloisEquiv_apply k K G σ _).trans
    (congrArg (fun y => (Lie.kernelBaseChangeLinearEquiv k K G K).symm
      (lieKernelMapLinear G σ.toAlgHom y))
      ((Lie.kernelBaseChangeLinearEquiv k K G K).apply_symm_apply Z))).symm

set_option maxHeartbeats 200000 in
omit [IsAffineHom G.X.hom] in
/-- The Galois map of `σ` on the Lie algebra of the base change, read on the
Lie algebra of `H`, is the coefficient action of `σ`. -/
theorem kernelBaseChange_baseChangeGalois (σ : K ≃ₐ[k] K) (V : Additive (lieKernel (extK H) K)) :
    Lie.kernelBaseChangeLinearEquiv k K H K (Lie.baseChangeGaloisEquiv k K H σ V) =
      lieKernelMapLinear H σ.toAlgHom (Lie.kernelBaseChangeLinearEquiv k K H K V) :=
  (congrArg (Lie.kernelBaseChangeLinearEquiv k K H K)
    (Lie.baseChangeGaloisEquiv_apply k K H σ V)).trans
    ((Lie.kernelBaseChangeLinearEquiv k K H K).apply_symm_apply _)

set_option maxHeartbeats 200000 in
/-- The Galois compatibility of the differential of a conjugate by `Spec σ`,
read on the Lie algebra of `H`. -/
theorem kernelBaseChange_targetMapLinear_descentConjugate (σ : K ≃ₐ[k] K) (f : (extK G) ⟶ extK H)
    (W : Additive (lieKernel (extK G) K)) :
    Lie.kernelBaseChangeLinearEquiv k K H K
        (Lie.targetMapLinear (descentConjugate (algebraBaseMap k K) (galoisBaseMap k K σ)
          (galoisBaseMap_over k K σ) f) (CommRingCat.of K) (Lie.baseChangeGaloisEquiv k K G σ W)) =
      Lie.kernelBaseChangeLinearEquiv k K H K
        (Lie.baseChangeGaloisEquiv k K H σ (Lie.targetMapLinear f (CommRingCat.of K) W)) :=
  congrArg (Lie.kernelBaseChangeLinearEquiv k K H K)
    (targetMapLinear_descentConjugate_baseChangeGaloisEquiv k K σ f W)

omit [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] in
/-- The differential, read on the Lie algebra of `H`, does not depend on
whether the coefficients are taken as a ring or as an object of `CommRingCat`. -/
theorem kernelBaseChange_targetMapLinear_coefficient_eq [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (f : (extK G) ⟶ extK H) (W : Additive (lieKernel (extK G) K)) :
    Lie.kernelBaseChangeLinearEquiv k K H K (Lie.targetMapLinear f K W) =
      Lie.kernelBaseChangeLinearEquiv k K H K (Lie.targetMapLinear f (CommRingCat.of K) W) :=
  rfl

set_option maxHeartbeats 200000 in
/-- Second step of `baseChangeLie_descentConjugate`: change of the coefficient
ring to `CommRingCat.of K`. -/
theorem baseChangeLie_descentConjugate_aux₀ (σ : K ≃ₐ[k] K) (f : (extK G) ⟶ extK H)
    (Z : Additive (lieKernel G K)) :
    Lie.kernelBaseChangeLinearEquiv k K H K
        (Lie.targetMapLinear (descentConjugate (algebraBaseMap k K) (galoisBaseMap k K σ)
          (galoisBaseMap_over k K σ) f) K
          (Lie.baseChangeGaloisEquiv k K G σ ((Lie.kernelBaseChangeLinearEquiv k K G K).symm Z))) =
      Lie.kernelBaseChangeLinearEquiv k K H K
        (Lie.targetMapLinear (descentConjugate (algebraBaseMap k K) (galoisBaseMap k K σ)
          (galoisBaseMap_over k K σ) f) (CommRingCat.of K)
          (Lie.baseChangeGaloisEquiv k K G σ ((Lie.kernelBaseChangeLinearEquiv k K G K).symm Z))) :=
  kernelBaseChange_targetMapLinear_coefficient_eq _
    (Lie.baseChangeGaloisEquiv k K G σ ((Lie.kernelBaseChangeLinearEquiv k K G K).symm Z))

set_option maxHeartbeats 200000 in
/-- First step of `baseChangeLie_descentConjugate`: the coefficient action on
the source is the Galois map on the base change. -/
theorem baseChangeLie_descentConjugate_aux₁ (σ : K ≃ₐ[k] K) (f : (extK G) ⟶ extK H)
    (Z : Additive (lieKernel G K)) :
    baseChangeLie (descentConjugate (algebraBaseMap k K) (galoisBaseMap k K σ)
        (galoisBaseMap_over k K σ) f) (lieKernelMapLinear G σ.toAlgHom Z) =
      Lie.kernelBaseChangeLinearEquiv k K H K
        (Lie.targetMapLinear (descentConjugate (algebraBaseMap k K) (galoisBaseMap k K σ)
          (galoisBaseMap_over k K σ) f) K
          (Lie.baseChangeGaloisEquiv k K G σ ((Lie.kernelBaseChangeLinearEquiv k K G K).symm Z))) :=
  congrArg (fun W => Lie.kernelBaseChangeLinearEquiv k K H K
      (Lie.targetMapLinear (descentConjugate (algebraBaseMap k K) (galoisBaseMap k K σ)
        (galoisBaseMap_over k K σ) f) K W))
    (kernelBaseChange_symm_lieKernelMap σ Z)

set_option maxHeartbeats 200000 in
/-- Third step of `baseChangeLie_descentConjugate`: the Galois compatibility of
the differential of the conjugate. -/
theorem baseChangeLie_descentConjugate_aux₂ (σ : K ≃ₐ[k] K) (f : (extK G) ⟶ extK H)
    (Z : Additive (lieKernel G K)) :
    Lie.kernelBaseChangeLinearEquiv k K H K
        (Lie.targetMapLinear (descentConjugate (algebraBaseMap k K) (galoisBaseMap k K σ)
          (galoisBaseMap_over k K σ) f) (CommRingCat.of K)
          (Lie.baseChangeGaloisEquiv k K G σ ((Lie.kernelBaseChangeLinearEquiv k K G K).symm Z))) =
      lieKernelMapLinear H σ.toAlgHom (baseChangeLie f Z) :=
  (kernelBaseChange_targetMapLinear_descentConjugate σ f _).trans
    ((kernelBaseChange_baseChangeGalois σ _).trans
      (congrArg (fun V => lieKernelMapLinear H σ.toAlgHom (Lie.kernelBaseChangeLinearEquiv k K H K V))
        (targetMapLinear_coefficient_eq f _).symm))

set_option maxHeartbeats 200000 in
/-- The differential of the conjugate of a homomorphism by `Spec σ` is the
conjugate of its differential by the coefficient action of `σ`. -/
theorem baseChangeLie_descentConjugate (σ : K ≃ₐ[k] K) (f : (extK G) ⟶ extK H)
    (Z : Additive (lieKernel G K)) :
    baseChangeLie (descentConjugate (algebraBaseMap k K) (galoisBaseMap k K σ)
        (galoisBaseMap_over k K σ) f) (lieKernelMapLinear G σ.toAlgHom Z) =
      lieKernelMapLinear H σ.toAlgHom (baseChangeLie f Z) :=
  ((baseChangeLie_descentConjugate_aux₁ σ f Z).trans (baseChangeLie_descentConjugate_aux₀ σ f Z)).trans
    (baseChangeLie_descentConjugate_aux₂ σ f Z)

end Ring

section General

variable {k K : Type r} [Field k] [Field K] [Algebra k K]

local notation "extK" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G

attribute [local instance] frobeniusFormAffineBaseChange

variable {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- A homomorphism of base changes acting on the points of the original groups
with coefficients in the extension. -/
def geometricPointMap (f : (extK G) ⟶ extK H) (z : GeometricLie.Points K G) :
    GeometricLie.Points K H :=
  Lie.affineBaseChangeEquiv k K H K
    ((Lie.affineBaseChangeEquiv k K G K).symm z ≫ f.hom.hom)

set_option maxHeartbeats 200000 in
/-- The conjugate of a homomorphism by `Spec σ` acts on points as the
homomorphism conjugated by the Galois action of `σ`. -/
theorem geometricPointMap_descentConjugate (σ : K ≃ₐ[k] K) (f : (extK G) ⟶ extK H)
    (z : GeometricLie.Points K G) :
    geometricPointMap (descentConjugate (algebraBaseMap k K) (galoisBaseMap k K σ)
      (galoisBaseMap_over k K σ) f) (σ • z) = σ • geometricPointMap f z := by
  let ρ : K →ₐ[K] Lie.GaloisTestAlgebra σ K :=
    { toRingHom := σ.toRingEquiv.toRingHom
      commutes' _ := rfl }
  have hp (M : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom M.X.hom]
      (u : Lie.AffinePoints (extK M) K) :
      Lie.galoisTestPoint k K σ K M ((Lie.affineBaseChangeEquiv k K M K).symm
        (σ • Lie.affineBaseChangeEquiv k K M K u)) = Lie.affineMap (extK M) ρ u := by
    apply (Lie.affineBaseChangeEquiv k K M (Lie.GaloisTestAlgebra σ K)).injective
    rw [Lie.affineBaseChangeEquiv_galoisTestPoint, MulEquiv.apply_symm_apply,
      Lie.affineBaseChangeEquiv_naturality]
    rfl
  obtain ⟨u, rfl⟩ := (Lie.affineBaseChangeEquiv k K G K).surjective z
  unfold geometricPointMap
  rw [MulEquiv.symm_apply_apply]
  apply (Lie.affineBaseChangeEquiv k K H K).symm.injective
  rw [MulEquiv.symm_apply_apply]
  apply galoisTestPoint_injective k K σ H K
  rw [galoisTestPoint_comp_of_descentPoint k K σ f _
      (descentPoint_comp_descentConjugate _ _ _ f), hp G u, hp H]
  simp only [Lie.affineMap_apply, Category.assoc]

end General

section Closed

variable {k K : Type r} [Field k] [Field K] [Algebra k K]

local notation "extK" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G

attribute [local instance] frobeniusFormAffineBaseChange

variable {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

variable [IsAlgClosed K] [Smooth H.X.hom] [LocallyOfFiniteType H.X.hom]

omit [IsAffineHom G.X.hom] in
/-- If an isomorphism of geometric groups agrees on points with a twisted
conjugate of another homomorphism, the two agree as morphisms of schemes. -/
theorem hom_eq_of_geometricPointMap (ψ : (extK G) ≅ extK H) (φ : (extK G) ⟶ extK H)
    (α : (extK H) ⟶ extK H) (c : GeometricLie.Points K H)
    (h : ∀ z, geometricPointMap ψ.hom z = geometricPointMap α (c * geometricPointMap φ z * c⁻¹)) :
    ψ.hom.hom.hom = (constantHom ((Lie.affineBaseChangeEquiv k K H K).symm c) * φ.hom.hom *
      (constantHom ((Lie.affineBaseChangeEquiv k K H K).symm c))⁻¹) ≫ α.hom.hom := by
  set c' := (Lie.affineBaseChangeEquiv k K H K).symm c
  have hs : Smooth (extK H).X.hom := by
    change Smooth (Limits.pullback.snd H.X.hom (algebraBaseMap k K))
    infer_instance
  have : IsReduced (extK H).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      (extK H).X.hom
  have : LocallyOfFiniteType (extK H).X.hom := inferInstance
  have hpt (w : Lie.AffinePoints (extK G) K) :
      w ≫ ψ.hom.hom.hom = w ≫ ((constantHom c' * φ.hom.hom * (constantHom c')⁻¹) ≫
        α.hom.hom) := by
    have e := h (Lie.affineBaseChangeEquiv k K G K w)
    unfold geometricPointMap at e
    rw [MulEquiv.symm_apply_apply] at e
    have e' := (Lie.affineBaseChangeEquiv k K H K).injective e
    rw [map_mul, map_mul, map_inv, MulEquiv.symm_apply_apply] at e'
    rw [e', ← Category.assoc, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv,
      comp_constantHom c' w (𝟙 _), Category.id_comp]
  have hinv : ψ.inv.hom.hom ≫ ψ.hom.hom.hom = 𝟙 _ := by
    rw [← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom]
  have hcomp : ψ.inv.hom.hom ≫ ψ.hom.hom.hom = ψ.inv.hom.hom ≫
      ((constantHom c' * φ.hom.hom * (constantHom c')⁻¹) ≫ α.hom.hom) := by
    apply hom_ext_rationalPoints
    intro z
    have hz : z = algSpecSelf (CommRingCat.of K) ≫ (toUnit _ ≫ z) := by
      rw [← Category.assoc, toUnit_unique (algSpecSelf (CommRingCat.of K) ≫ toUnit _) (𝟙 _),
        Category.id_comp]
    rw [hz]
    simp only [Category.assoc]
    rw [← Category.assoc (toUnit _) z, ← Category.assoc _ ψ.inv.hom.hom, hpt]
    simp only [Category.assoc]
  have hiso : IsIso ψ.inv.hom.hom := by
    refine ⟨ψ.hom.hom.hom, hinv, ?_⟩
    rw [← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom]
  exact (cancel_epi ψ.inv.hom.hom).mp hcomp

end Closed

section General

variable {k K : Type r} [Field k] [Field K] [Algebra k K]

local notation "extK" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G

attribute [local instance] frobeniusFormAffineBaseChange

variable {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

omit [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] in
/-- The Galois action on geometric Lie vectors is the coefficient action. -/
theorem galois_smul_lieKernel (M : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom M.X.hom]
    (σ : K ≃ₐ[k] K) (x : Additive (lieKernel M K)) :
    σ • x = lieKernelMapLinear M σ.toAlgHom x :=
  rfl

set_option maxHeartbeats 400000 in
omit [IsAffineHom G.X.hom] in
/-- If an isomorphism of base changes is, on points, the twisted conjugate of
its conjugate by `Spec σ`, its differential intertwines `σ` with the twisted
Galois action on the Lie algebra. -/
theorem baseChangeLie_galois [IsAlgClosed K] [Smooth H.X.hom] [LocallyOfFiniteType H.X.hom]
    [IsAffineHom G.X.hom] (σ : K ≃ₐ[k] K) (ψ : (extK G) ≅ extK H) (α : (extK H) ⟶ extK H)
    (c : GeometricLie.Points K H)
    (h : ∀ z, geometricPointMap ψ.hom z = geometricPointMap α (c * geometricPointMap
      (descentConjugate (algebraBaseMap k K) (galoisBaseMap k K σ)
        (galoisBaseMap_over k K σ) ψ.hom) z * c⁻¹))
    (Z : Additive (lieKernel G K)) :
    baseChangeLie ψ.hom (σ • Z) = baseChangeLie α (adjoint H K c (σ • baseChangeLie ψ.hom Z)) := by
  rw [baseChangeLie_eq_of_hom_eq ψ.hom _ α c (hom_eq_of_geometricPointMap ψ _ α c h),
    galois_smul_lieKernel, galois_smul_lieKernel, baseChangeLie_descentConjugate]

end General

section Form

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v : ToralPoint D ℚ} {w : Words W}

local notation "kbar" => AlgebraicClosure k
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k kbar)) G

attribute [local instance] frobeniusAffineBaseChange

namespace GeometricGrading

variable (Γ : GeometricGrading t v w) {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom]

/-- The `frobenius` condition of a Frobenius form, for a given geometric isomorphism. -/
def FrobeniusCompatible (ψ : (extG G) ≅ extG Γ.S.G) : Prop :=
  ∀ x : GeometricLie.Points kbar G,
    Lie.affineBaseChangeEquiv k kbar Γ.S.G kbar
        ((Lie.affineBaseChangeEquiv k kbar G kbar).symm (arithmeticFrobenius k • x) ≫
          ψ.hom.hom.hom) =
      Γ.twistPoints (arithmeticFrobenius k • Lie.affineBaseChangeEquiv k kbar Γ.S.G kbar
        ((Lie.affineBaseChangeEquiv k kbar G kbar).symm x ≫ ψ.hom.hom.hom))

variable {Γ}

/-- On points, a Frobenius-compatible isomorphism is the twisted conjugate of
its own conjugate by `Spec` of the arithmetic Frobenius. -/
theorem geometricPointMap_eq_twist {ψ : (extG G) ≅ extG Γ.S.G}
    (hψ : Γ.FrobeniusCompatible ψ) (z : GeometricLie.Points kbar G) :
    geometricPointMap ψ.hom z =
      geometricPointMap (Γ.S.p.toSplitPinning.basedRootDatumAutLift Γ.twist).asIso.hom
        (Γ.conj * geometricPointMap (descentConjugate (algebraBaseMap k kbar)
          (galoisBaseMap k kbar (arithmeticFrobenius k))
          (galoisBaseMap_over k kbar (arithmeticFrobenius k)) ψ.hom) z * Γ.conj⁻¹) := by
  obtain ⟨z, rfl⟩ : ∃ z', arithmeticFrobenius k • z' = z :=
    ⟨(arithmeticFrobenius k)⁻¹ • z, smul_inv_smul _ _⟩
  rw [geometricPointMap_descentConjugate]
  exact hψ z

set_option maxHeartbeats 200000 in
/-- The twisted Frobenius of the grading, written with the differential of the
twisting automorphism. -/
theorem twistLie_eq_baseChangeLie (Y : Additive (lieKernel Γ.S.G kbar)) :
    Γ.twistLie Y = baseChangeLie (Γ.S.p.toSplitPinning.basedRootDatumAutLift Γ.twist).asIso.hom
      (adjoint Γ.S.G kbar Γ.conj (arithmeticFrobenius k • Y)) :=
  rfl

set_option maxHeartbeats 400000 in
/-- The differential of a Frobenius-compatible isomorphism intertwines the
arithmetic Frobenius with the twisted Frobenius of the grading. -/
theorem baseChangeLie_frobenius {ψ : (extG G) ≅ extG Γ.S.G}
    (hψ : Γ.FrobeniusCompatible ψ) (Z : Additive (lieKernel G kbar)) :
    baseChangeLie ψ.hom (arithmeticFrobenius k • Z) = Γ.twistLie (baseChangeLie ψ.hom Z) := by
  have := Γ.S.redG.smooth
  exact (baseChangeLie_galois _ ψ _ _ (geometricPointMap_eq_twist hψ) Z).trans
    (twistLie_eq_baseChangeLie _).symm

set_option maxHeartbeats 200000 in
/-- The Lie map of a geometric isomorphism on a rational Lie vector, through the
base-change identification of Lie algebras. -/
theorem formLie_eq_baseChangeLie (ψ : (extG G) ≅ extG Γ.S.G) (X : RationalLie.Space G) :
    formLie ψ X = (Lie.kernelBaseChangeLinearEquiv k kbar Γ.S.G kbar).symm
      (baseChangeLie ψ.hom (lieKernelMapLinear G (Algebra.ofId k kbar) X)) :=
  ((Lie.kernelBaseChangeLinearEquiv k kbar Γ.S.G kbar).symm_apply_apply _).symm

set_option maxHeartbeats 400000 in
/-- The `lie` condition of a Frobenius form holds for a Frobenius-compatible
isomorphism. -/
theorem twistLie_eq_self_iff [LocallyOfFiniteType G.X.hom] {ψ : (extG G) ≅ extG Γ.S.G}
    (hψ : Γ.FrobeniusCompatible ψ) (Y : Additive (lieKernel Γ.S.G kbar)) :
    Γ.twistLie Y = Y ↔ ∃ X : RationalLie.Space G,
      formLie ψ X = (Lie.kernelBaseChangeLinearEquiv k kbar Γ.S.G kbar).symm Y := by
  constructor
  · intro h
    have hY : baseChangeLie ψ.hom (baseChangeLie ψ.inv Y) = Y := baseChangeLie_hom_inv ψ Y
    have hfix : arithmeticFrobenius k • baseChangeLie ψ.inv Y = baseChangeLie ψ.inv Y := by
      have h1 : baseChangeLie ψ.hom (arithmeticFrobenius k • baseChangeLie ψ.inv Y) =
          baseChangeLie ψ.hom (baseChangeLie ψ.inv Y) := by
        rw [baseChangeLie_frobenius hψ, hY, h]
      have h2 := congrArg (baseChangeLie ψ.inv) h1
      rwa [baseChangeLie_inv_hom, baseChangeLie_inv_hom] at h2
    obtain ⟨X₀, hX₀⟩ := exists_lieKernelMapLinear_eq_of_frobenius_smul G _ hfix
    refine ⟨X₀, ?_⟩
    rw [formLie_eq_baseChangeLie, hX₀, hY]
  · rintro ⟨X, hX⟩
    have hYX : Y = baseChangeLie ψ.hom (lieKernelMapLinear G (Algebra.ofId k kbar) X) := by
      rw [formLie_eq_baseChangeLie] at hX
      exact ((Lie.kernelBaseChangeLinearEquiv k kbar Γ.S.G kbar).symm.injective hX).symm
    rw [hYX, ← baseChangeLie_frobenius hψ]
    exact congrArg (baseChangeLie ψ.hom)
      (Lie.lieKernelMapLinear_base_fixed k kbar G X (arithmeticFrobenius k))

omit [IsAffineHom G.X.hom] in
/-- A group over the finite field whose geometric group is isomorphic to the
split group of the grading is connected reductive. -/
theorem isConnectedReductive_of_frobeniusIso [IsAffineHom G.X.hom]
    (ψ : (extG G) ≅ extG Γ.S.G) : IsConnectedReductive G :=
  IsConnectedReductive.of_fieldExtension (K := kbar)
    (IsConnectedReductive.of_iso ψ
      (IsConnectedReductive.baseChange_of_algebraicExtension Γ.S.redG))

variable (Γ) in
/-- The Frobenius form of the grading attached to a group over the finite field
and a geometric isomorphism compatible with the twisted Frobenius. -/
def Form.ofFrobenius (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (ψ : (extG G) ≅ extG Γ.S.G) (hψ : Γ.FrobeniusCompatible ψ) : Γ.Form :=
  have hred : IsConnectedReductive G := isConnectedReductive_of_frobeniusIso ψ
  have : Smooth G.X.hom := hred.smooth
  { G := G
    reductive := hred
    rank := (splitRank_eq_of_iso ψ).trans_le Γ.rank
    ψ := ψ
    frobenius := hψ
    lie := twistLie_eq_self_iff hψ }

end GeometricGrading

end Form

end Langlands.Endoscopy.Weighted.Facet
