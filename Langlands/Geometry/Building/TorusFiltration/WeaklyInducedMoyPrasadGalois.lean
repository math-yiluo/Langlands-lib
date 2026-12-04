import Langlands.Geometry.Building.TorusFiltration.CharacterRelationGalois
import Langlands.Geometry.Building.TorusFiltration.QuotientDegreePower
import Langlands.Geometry.Building.TorusFiltration.GaloisStability
import Langlands.Geometry.Building.TorusFiltration.MoyPrasadIntegerGalois
import Langlands.Geometry.Building.TorusFiltration.WeaklyInducedMoyPrasadGaloisStatement

/-! # Galois equivariance of the comparison for weakly induced tori -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj NNReal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4000
set_option quotPrecheck false

namespace Langlands.Geometry.Building

section FactorizationAndConjugation

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

/-- Multiplication by a natural number that is a unit of the coefficient ring
is injective on a module. -/
private theorem nsmul_cancel_of_isUnit {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (n : ℕ) (hn : IsUnit (n : R)) {x y : M} (h : n • x = n • y) : x = y := by
  rw [← Nat.cast_smul_eq_nsmul R, ← Nat.cast_smul_eq_nsmul R] at h
  exact hn.smul_left_cancel.mp h

namespace WeaklyInducedFactorization

variable (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
  [IsAffine T.X.left] (hT : IsTorus T.toGrp)
  (r s : ℝ≥0) (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
  (a : WeaklyInducedFactorization F T)

attribute [local instance] WeaklyInducedFactorization.factorAffine

/-- A tangent vector satisfying the first-order character relation with a
point represents the value of the transferred comparison at that point. -/
theorem moyPrasadAddEquiv_mk_of_characterRelation
    (g : minimalCongruentPoints F T hT r) (X : minimalCongruentLie F T hT r)
    (hX : TorusMoyPrasadCharacterRelation F T s g.val X.val) :
    moyPrasadAddEquiv F T hT r s hr hrs hs a (Additive.ofMul (QuotientGroup.mk g)) =
      Submodule.Quotient.mk X := by
  let y := minimalCongruentPointsMap F hT a.isInduced.isTorus a.inclusion r g
  obtain ⟨Y, hY, hcY⟩ := minimalCongruentMoyPrasadOfInduced_characterRepresentative
    F a.induced a.isInduced hr hrs hs y
  let Z : minimalCongruentLie F a.induced a.isInduced.isTorus r :=
    ⟨GenericLie.map O (CommGroupScheme.groupHom a.inclusion) X.val,
      map_minimalCongruentLie_le F T hT a.isInduced.isTorus a.inclusion r
        (Submodule.mem_map_of_mem X.property)⟩
  have hcZ : TorusMoyPrasadCharacterRelation F a.induced s y.val Z.val := hX.map F T a.inclusion
  have hq : (Submodule.Quotient.mk Y :
      minimalCongruentLieQuotient F a.induced a.isInduced.isTorus r s) =
      Submodule.Quotient.mk Z := by
    rw [Submodule.Quotient.eq]
    exact sub_mem_minimalCongruentLie_of_induced_characterRelation F a.induced a.isInduced
      (hr.trans_le hrs) y.val Y.val Z.val hcY hcZ
  apply inclusion_lieQuotient_injective F T hT r s a
  refine (moyPrasadAddEquiv_square F T hT r s hr hrs hs a
    (Additive.ofMul (QuotientGroup.mk g))).trans ?_
  change (minimalCongruentMoyPrasadOfInduced F a.induced a.isInduced r s hr hrs hs
    (QuotientGroup.mk y)).toAdd = Submodule.Quotient.mk Z
  rw [hY]
  exact hq

include hr hrs hs in
/-- For every point of depth `r` there is a tangent vector of depth `r` whose
multiple by the degree satisfies the first-order character relation with the
power of the point by the degree. -/
theorem exists_degree_characterRelation (g : minimalCongruentPoints F T hT r) :
    ∃ X : minimalCongruentLie F T hT r,
      TorusMoyPrasadCharacterRelation F T s (g.val ^ a.degree) (a.degree • X.val) := by
  let y := minimalCongruentPointsMap F hT a.isInduced.isTorus a.inclusion r g
  obtain ⟨Y, -, hcY⟩ := minimalCongruentMoyPrasadOfInduced_characterRepresentative
    F a.induced a.isInduced hr hrs hs y
  have hmap := hcY.map F a.induced a.transfer
  have hg : rationalPoints.map (CommGroupScheme.groupHom a.transfer) y.val =
      g.val ^ a.degree := by
    change (g.val ≫ (CommGroupScheme.groupHom a.inclusion).hom.hom) ≫
      (CommGroupScheme.groupHom a.transfer).hom.hom = _
    rw [← comp_groupHom_comp, a.composite]
    exact point_comp_degree F T a.degree g.val
  have hu := isUnit_natCast_fixedFieldIntegers_of_coprime F a.degree a.coprime
  have hW : GenericLie.map O (CommGroupScheme.groupHom a.transfer) Y.val ∈
      minimalCongruentLie F T hT r :=
    map_minimalCongruentLie_le F a.induced a.isInduced.isTorus hT a.transfer r
      (Submodule.mem_map_of_mem Y.property)
  refine ⟨⟨(↑hu.unit⁻¹ : O) • GenericLie.map O (CommGroupScheme.groupHom a.transfer) Y.val,
    Submodule.smul_mem _ _ hW⟩, ?_⟩
  have hd : a.degree • ((↑hu.unit⁻¹ : O) •
      GenericLie.map O (CommGroupScheme.groupHom a.transfer) Y.val) =
      GenericLie.map O (CommGroupScheme.groupHom a.transfer) Y.val := by
    rw [← Nat.cast_smul_eq_nsmul O, smul_smul, hu.mul_val_inv, one_smul]
  change TorusMoyPrasadCharacterRelation F T s (g.val ^ a.degree)
    (a.degree • ((↑hu.unit⁻¹ : O) •
      GenericLie.map O (CommGroupScheme.groupHom a.transfer) Y.val))
  rw [hd, ← hg]
  exact hmap

/-- A tangent vector whose multiple by the degree satisfies the first-order
character relation with the corresponding power of a point represents the
value of the transferred comparison at that point. -/
theorem moyPrasadAddEquiv_mk_of_degree_characterRelation
    (g : minimalCongruentPoints F T hT r) (X : minimalCongruentLie F T hT r)
    (hX : TorusMoyPrasadCharacterRelation F T s (g.val ^ a.degree) (a.degree • X.val)) :
    moyPrasadAddEquiv F T hT r s hr hrs hs a (Additive.ofMul (QuotientGroup.mk g)) =
      Submodule.Quotient.mk X := by
  have h1 := moyPrasadAddEquiv_mk_of_characterRelation F T hT r s hr hrs hs a
    (g ^ a.degree) (a.degree • X) hX
  have hq : (minimalCongruentQuotientMap F hT hT ((a.degree : ℤ) • 𝟙 T) r s).toAdditive
        (Additive.ofMul (QuotientGroup.mk g)) =
      Additive.ofMul (QuotientGroup.mk (g ^ a.degree)) :=
    congrArg Additive.ofMul
      (minimalCongruentQuotientMap_degree F T hT r s a.degree (QuotientGroup.mk g))
  have hl : (Submodule.Quotient.mk (a.degree • X) : minimalCongruentLieQuotient F T hT r s) =
      a.degree • Submodule.Quotient.mk X := rfl
  rw [← hq, moyPrasadAddEquiv_natural F T hT r s hr hrs hs a hT a,
    minimalCongruentLieQuotientMap_degree, hl] at h1
  exact nsmul_cancel_of_isUnit (R := O) a.degree
    (isUnit_natCast_fixedFieldIntegers_of_coprime F a.degree a.coprime) h1

/-- The transferred comparison commutes with a pair of maps of points and of
tangent vectors which preserve the filtrations and the first-order character
relation between powers and multiples by the degree. -/
theorem moyPrasadAddEquiv_equivariant
    (φ : rationalPoints T.toGrp → rationalPoints T.toGrp)
    (ψ : GenericLie O T.toGrp ≃+ GenericLie O T.toGrp)
    (hφ : ∀ x ∈ minimalCongruentPoints F T hT r, φ x ∈ minimalCongruentPoints F T hT r)
    (hψ : ∀ d : ℝ≥0, ∀ Z ∈ minimalCongruentLie F T hT d, ψ Z ∈ minimalCongruentLie F T hT d)
    (hrel : ∀ (x : rationalPoints T.toGrp) (Z : GenericLie O T.toGrp),
      TorusMoyPrasadCharacterRelation F T s (x ^ a.degree) (a.degree • Z) →
      TorusMoyPrasadCharacterRelation F T s (φ x ^ a.degree) (a.degree • ψ Z))
    (g : minimalCongruentPoints F T hT r) (X : minimalCongruentLie F T hT r)
    (h : moyPrasadAddEquiv F T hT r s hr hrs hs a (Additive.ofMul (QuotientGroup.mk g)) =
      Submodule.Quotient.mk X) :
    moyPrasadAddEquiv F T hT r s hr hrs hs a
        (Additive.ofMul (QuotientGroup.mk ⟨φ g.val, hφ _ g.property⟩)) =
      Submodule.Quotient.mk ⟨ψ X.val, hψ r _ X.property⟩ := by
  obtain ⟨X₀, hX₀⟩ := exists_degree_characterRelation F T hT r s hr hrs hs a g
  have e0 := moyPrasadAddEquiv_mk_of_degree_characterRelation F T hT r s hr hrs hs a g X₀ hX₀
  have e1 := moyPrasadAddEquiv_mk_of_degree_characterRelation F T hT r s hr hrs hs a
    ⟨φ g.val, hφ _ g.property⟩ ⟨ψ X₀.val, hψ r _ X₀.property⟩ (hrel _ _ hX₀)
  have hXX₀ : X₀.val - X.val ∈ minimalCongruentLie F T hT s := by
    have hh := e0.symm.trans h
    rw [Submodule.Quotient.eq] at hh
    exact hh
  have hdiff : ψ X₀.val - ψ X.val ∈ minimalCongruentLie F T hT s := by
    rw [← ψ.map_sub]
    exact hψ s _ hXX₀
  refine e1.trans ?_
  rw [Submodule.Quotient.eq]
  exact hdiff

end WeaklyInducedFactorization

section Galois

/-- A multiplicative equivalence obtained from an additive one sends a class
to the multiplicative form of the additive value. -/
private theorem mulEquiv_apply_of_addEquiv {G H : Type*} [Group G] [AddGroup H]
    (e : Additive G ≃+ H) (m : G ≃* Multiplicative H) (hm : e.toMultiplicativeRight = m)
    (q : G) (x : H) (hq : e (Additive.ofMul q) = x) : m q = Multiplicative.ofAdd x := by
  subst hm
  exact congrArg Multiplicative.ofAdd hq

private theorem addEquiv_apply_of_mulEquiv {G H : Type*} [Group G] [AddGroup H]
    (e : Additive G ≃+ H) (m : G ≃* Multiplicative H) (hm : e.toMultiplicativeRight = m)
    (q : G) (x : H) (hq : m q = Multiplicative.ofAdd x) : e (Additive.ofMul q) = x := by
  subst hm
  exact congrArg Multiplicative.toAdd hq

variable (S : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine S.X.left]
  [IsAffine (torusUnramifiedBaseChange F S).X.left] (hS : IsTorus S.toGrp)

local notation "T" => torusUnramifiedBaseChange F S
local notation "hT" => IsTorus.baseChange hS

private theorem torusGenericLieConjugate_eq (σ : K ≃ₐ[F] K) (X : GenericLie O (T).toGrp) :
    (GenericLie.equiv O (T).toGrp).symm
        (Lie.baseChangeGaloisEquiv F K S.toGrp σ (GenericLie.equiv O (T).toGrp X)) =
      torusGenericLieConjugate F S σ X :=
  rfl

/-- The first-order character relation between a power of a point and the
same multiple of a tangent vector is preserved by the coefficient Galois
action. -/
theorem TorusMoyPrasadCharacterRelation.galois_pow (σ : K ≃ₐ[F] K) (n : ℕ) {s : ℝ≥0}
    {g : rationalPoints (T).toGrp} {X : GenericLie O (T).toGrp}
    (h : TorusMoyPrasadCharacterRelation F T s (g ^ n) (n • X)) :
    TorusMoyPrasadCharacterRelation F T s (rationalConjugate F K S.toGrp σ g ^ n)
      (n • torusGenericLieConjugate F S σ X) := by
  have h' := TorusMoyPrasadCharacterRelation.galois F S σ h
  rw [torusGenericLieConjugate_eq, map_nsmul, map_pow] at h'
  exact h'

end Galois

end FactorizationAndConjugation

/-- **Galois equivariance of the comparison for weakly induced tori.** Let
`S` be an `F`-torus whose base change `T` to the maximal unramified extension
`K` is weakly induced, and `0 < r ≤ s ≤ 2r`. If the comparison sends the class
of `g ∈ T(K)_r` to the class of `X ∈ t(K)_r`, then for `σ ∈ Gal(K/F)` the
conjugates `σ g` and `σ X` lie in `T(K)_r` and `t(K)_r`, and the comparison
sends the class of `σ g` to the class of `σ X`. -/
theorem minimalCongruentMoyPrasadOfWeaklyInduced_galois :
    WeaklyInducedMoyPrasadGaloisStatement.{u} := by
  intro F _ _ _ _ S _ _ hS K _ T hT hWeak r s hr hrs hs σ g X h
  have hD := minimalCongruentUnramifiedDescentStatement.{u}
  have he := (minimalCongruentMoyPrasadOfWeaklyInduced_eq_factorization F T hT r s hr hrs hs
    hWeak (Classical.choice (nonemptyWeaklyInducedFactorization F T hT hWeak))).symm
  have key := (Classical.choice
      (nonemptyWeaklyInducedFactorization F T hT hWeak)).moyPrasadAddEquiv_equivariant
    F T hT r s hr hrs hs (rationalConjugate F K S.toGrp σ) (torusGenericLieConjugate F S σ)
    (fun x hx => minimalCongruentGaloisStable F S hS r σ x hx)
    (fun d _ hZ => minimalCongruentLie_mem_galois F S hS hD d σ hZ)
    (fun _ _ hZ => TorusMoyPrasadCharacterRelation.galois_pow F S σ _ hZ)
    g X (addEquiv_apply_of_mulEquiv _ _ he _ _ h)
  exact ⟨minimalCongruentGaloisStable F S hS r σ g.val g.property,
    minimalCongruentLie_mem_galois F S hS hD r σ X.property,
    mulEquiv_apply_of_addEquiv _ _ he _ _ key⟩

end Langlands.Geometry.Building
