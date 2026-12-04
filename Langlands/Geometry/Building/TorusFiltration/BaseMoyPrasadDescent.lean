import Langlands.Geometry.Building.MoyPrasadQuotientDescent
import Langlands.Geometry.Building.RootBuildingGaloisFieldExtension
import Langlands.Geometry.Building.TorusFiltration.BaseMoyPrasadDescentStatement
import Langlands.Geometry.Building.TorusFiltration.GaloisFixedLie
import Langlands.Geometry.Building.TorusFiltration.GaloisFixedPoints
import Langlands.Geometry.Building.TorusFiltration.MoyPrasadGaloisProof
import Langlands.Geometry.Building.TorusFiltration.WeaklyInducedMoyPrasadGalois
import Langlands.GroupScheme.IntegralModel.CongruenceLieFunctorialityProof

/-! # Descent of the torus Moy–Prasad isomorphism to the base field

The isomorphisms `T(K)_r / T(K)_s ≅ 𝔱(K)_r / 𝔱(K)_s` over the maximal unramified extension
`K` of `F`, for `T = S_K`, commute with `Gal(K/F)`. Every fixed class of either quotient has a
rational representative. So they descend to `S(F)_r / S(F)_s ≅ 𝔰_r / 𝔰_s`, as at the end of
the proof of KP Theorem 13.5.1 (printed p. 476).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 200000

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj NNReal ValuativeRel

namespace Langlands.Geometry.Building

attribute [local instance high] GenericLie.instIsScalarTower

/-- `H / H ≅ g / g`: both quotients are trivial. -/
theorem hasMoyPrasadQuotientIso_self {Γ M : Type*} [Group Γ] [AddCommGroup M]
    (H : Subgroup Γ) (g : AddSubgroup M) : HasMoyPrasadQuotientIso H H g g := by
  refine ⟨1, fun y => ⟨1, ?_⟩, ?_⟩
  · induction y using Multiplicative.rec with
    | ofAdd x =>
      induction x using QuotientAddGroup.induction_on with
      | H X =>
        refine (congrArg Multiplicative.ofAdd ((QuotientAddGroup.eq_zero_iff X).mpr ?_)).symm
        exact AddSubgroup.mem_addSubgroupOf.mpr X.property
  · rw [MonoidHom.ker_one, Subgroup.subgroupOf_self]

/-- An isomorphism `G / N ≅ Q`, composed with the quotient map, is surjective. -/
theorem surjective_mulEquiv_comp_mk' {G Q : Type*} [Group G] [AddCommGroup Q] (N : Subgroup G)
    [N.Normal] (e : G ⧸ N ≃* Multiplicative Q) :
    Function.Surjective (e.toMonoidHom.comp (QuotientGroup.mk' N)) :=
  e.surjective.comp (QuotientGroup.mk'_surjective N)

/-- An isomorphism `G / N ≅ Q`, composed with the quotient map, has kernel `N`. -/
theorem ker_mulEquiv_comp_mk' {G Q : Type*} [Group G] [AddCommGroup Q] (N : Subgroup G)
    [N.Normal] (e : G ⧸ N ≃* Multiplicative Q) :
    (e.toMonoidHom.comp (QuotientGroup.mk' N)).ker = N := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff,
    QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

section Torus

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffine T.X.left]
    (hT : IsTorus T.toGrp)

/-- The Moy–Prasad homomorphism `T(K)_r / T(K)_s → 𝔱(K)_r / 𝔱(K)_s` of KP Proposition B.10.16
as an isomorphism, given its bijectivity. -/
def minimalCongruentMoyPrasadIso (hbij : MinimalCongruentMoyPrasadBijectiveStatement.{u})
    {r s : ℝ≥0} (h1 : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ r + ⌊r⌋₊) :
    minimalCongruentQuotient F T hT r s ≃*
      Multiplicative (minimalCongruentLieQuotient F T hT r s) :=
  MulEquiv.ofBijective
    (minimalCongruentMoyPrasad F T hT IntegralModel.congruenceModelLieLattice
      IntegralModel.congruenceLieFunctoriality r s h1 hrs hs)
    (hbij F T hT IntegralModel.congruenceModelLieLattice
      IntegralModel.congruenceLieFunctoriality r s h1 hrs hs)

theorem minimalCongruentMoyPrasadIso_apply (hbij : MinimalCongruentMoyPrasadBijectiveStatement.{u})
    {r s : ℝ≥0} (h1 : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ r + ⌊r⌋₊)
    (x : minimalCongruentQuotient F T hT r s) :
    minimalCongruentMoyPrasadIso F T hT hbij h1 hrs hs x =
      minimalCongruentMoyPrasad F T hT IntegralModel.congruenceModelLieLattice
        IntegralModel.congruenceLieFunctoriality r s h1 hrs hs x :=
  rfl

end Torus

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (S : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine S.X.left]
    [IsAffine (torusUnramifiedBaseChange F S).X.left] (hS : IsTorus S.toGrp)

local notation "O" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F
local notation "T" => torusUnramifiedBaseChange F S
local notation "hT" => IsTorus.baseChange hS

theorem torusGenericLieConjugate_apply (σ : K ≃ₐ[F] K) (X : GenericLie O (T).toGrp) :
    torusGenericLieConjugate F S σ X = (GenericLie.equiv O (T).toGrp).symm
      (Lie.baseChangeGaloisEquiv F K S.toGrp σ (GenericLie.equiv O (T).toGrp X)) :=
  rfl

omit [IsAffine S.X.left] [IsAffine (torusUnramifiedBaseChange F S).X.left] in
/-- Extensions of rational points of `S` are fixed by `Gal(K/F)`. -/
theorem torusUnramifiedConjugate_extend (σ : K ≃ₐ[F] K) (x : rationalPoints S.toGrp) :
    torusUnramifiedConjugate F S σ (torusUnramifiedExtend F S x) = torusUnramifiedExtend F S x :=
  (torusUnramifiedConjugate_apply F S σ _).trans <|
    (rationalConjugate_rationalExtend F K S.toGrp σ x).trans (torusUnramifiedExtend_apply F S x).symm

/-- The relational Galois equivariance of an isomorphism
`T(K)_r / T(K)_s ≅ 𝔱(K)_r / 𝔱(K)_s`, in the form of `MinimalCongruentMoyPrasadGaloisStatement`:
if it sends the class of `g` to the class of `X`, then `σ g ∈ T(K)_r`, `σ X ∈ 𝔱(K)_r`, and it
sends the class of `σ g` to the class of `σ X`. -/
abbrev MinimalCongruentQuotientIsoGalois (r s : ℝ≥0)
    (e : minimalCongruentQuotient F T hT r s ≃*
      Multiplicative (minimalCongruentLieQuotient F T hT r s)) : Prop :=
  ∀ (σ : K ≃ₐ[F] K) (g : minimalCongruentPoints F T hT r) (X : minimalCongruentLie F T hT r),
    e (QuotientGroup.mk g) = Multiplicative.ofAdd (Submodule.Quotient.mk X) →
      ∃ (hg : rationalConjugate F K S.toGrp σ g.val ∈ minimalCongruentPoints F T hT r)
        (hX : (GenericLie.equiv O (T).toGrp).symm
            (Lie.baseChangeGaloisEquiv F K S.toGrp σ (GenericLie.equiv O (T).toGrp X.val)) ∈
          minimalCongruentLie F T hT r),
        e (QuotientGroup.mk ⟨_, hg⟩) = Multiplicative.ofAdd (Submodule.Quotient.mk ⟨_, hX⟩)

/-- The relational Galois equivariance of a homomorphism
`T(K)_r / T(K)_s → 𝔱(K)_r / 𝔱(K)_s`, as in `MinimalCongruentQuotientIsoGalois`. -/
abbrev MinimalCongruentQuotientHomGalois (r s : ℝ≥0)
    (m : minimalCongruentQuotient F T hT r s →*
      Multiplicative (minimalCongruentLieQuotient F T hT r s)) : Prop :=
  ∀ (σ : K ≃ₐ[F] K) (g : minimalCongruentPoints F T hT r) (X : minimalCongruentLie F T hT r),
    m (QuotientGroup.mk g) = Multiplicative.ofAdd (Submodule.Quotient.mk X) →
      ∃ (hg : rationalConjugate F K S.toGrp σ g.val ∈ minimalCongruentPoints F T hT r)
        (hX : (GenericLie.equiv O (T).toGrp).symm
            (Lie.baseChangeGaloisEquiv F K S.toGrp σ (GenericLie.equiv O (T).toGrp X.val)) ∈
          minimalCongruentLie F T hT r),
        m (QuotientGroup.mk ⟨_, hg⟩) = Multiplicative.ofAdd (Submodule.Quotient.mk ⟨_, hX⟩)

/-- An isomorphism agreeing with a homomorphism `m` inherits the relational Galois equivariance
of `m`. -/
theorem minimalCongruentQuotientIsoGalois_of_apply {r s : ℝ≥0}
    (e : minimalCongruentQuotient F T hT r s ≃*
      Multiplicative (minimalCongruentLieQuotient F T hT r s))
    (m : minimalCongruentQuotient F T hT r s →*
      Multiplicative (minimalCongruentLieQuotient F T hT r s))
    (he : ∀ x, e x = m x) (hm : MinimalCongruentQuotientHomGalois F S hS r s m) :
    MinimalCongruentQuotientIsoGalois F S hS r s e := by
  intro σ g X h
  have h' := hm σ g X ((he _).symm.trans h)
  exact Exists.elim h' fun hg hrest =>
    Exists.elim hrest fun hX heq => ⟨hg, hX, (he _).trans heq⟩

/-- The quotient map `T(K)_r → T(K)_r / T(K)_s`. -/
def minimalCongruentQuotientMk (r s : ℝ≥0) :
    minimalCongruentPoints F T hT r →* minimalCongruentQuotient F T hT r s :=
  QuotientGroup.mk'
    ((minimalCongruentPoints F T hT s).subgroupOf (minimalCongruentPoints F T hT r))

/-- The homomorphism `T(K)_r → 𝔱(K)_r / 𝔱(K)_s` given by an isomorphism of the quotients. -/
def minimalCongruentQuotientIsoHom (r s : ℝ≥0)
    (e : minimalCongruentQuotient F T hT r s ≃*
      Multiplicative (minimalCongruentLieQuotient F T hT r s)) :
    minimalCongruentPoints F T hT r →* Multiplicative (minimalCongruentLieQuotient F T hT r s) :=
  e.toMonoidHom.comp (minimalCongruentQuotientMk F S hS r s)

omit [IsAffine S.X.left] in
theorem minimalCongruentQuotientIsoHom_apply (r s : ℝ≥0)
    (e : minimalCongruentQuotient F T hT r s ≃*
      Multiplicative (minimalCongruentLieQuotient F T hT r s))
    (g : minimalCongruentPoints F T hT r) :
    minimalCongruentQuotientIsoHom F S hS r s e g = e (QuotientGroup.mk g) :=
  rfl

omit [IsAffine S.X.left] in
theorem minimalCongruentQuotientIsoHom_surjective (r s : ℝ≥0)
    (e : minimalCongruentQuotient F T hT r s ≃*
      Multiplicative (minimalCongruentLieQuotient F T hT r s)) :
    Function.Surjective (minimalCongruentQuotientIsoHom F S hS r s e) :=
  surjective_mulEquiv_comp_mk' _ e

omit [IsAffine S.X.left] in
theorem ker_minimalCongruentQuotientIsoHom (r s : ℝ≥0)
    (e : minimalCongruentQuotient F T hT r s ≃*
      Multiplicative (minimalCongruentLieQuotient F T hT r s)) :
    (minimalCongruentQuotientIsoHom F S hS r s e).ker =
      (minimalCongruentPoints F T hT s).subgroupOf (minimalCongruentPoints F T hT r) :=
  ker_mulEquiv_comp_mk' _ e

/-- The Lie quotient `𝔱(K)_r / 𝔱(K)_s` as a quotient of the additive subgroup `𝔱(K)_r`. -/
def minimalCongruentLieQuotientMk (r s : ℝ≥0) :
    (minimalCongruentLie F T hT r).toAddSubgroup →+ minimalCongruentLieQuotient F T hT r s where
  toFun X := Submodule.Quotient.mk ⟨X.1, X.2⟩
  map_zero' := Submodule.Quotient.mk_zero _
  map_add' _ _ := Submodule.Quotient.mk_add _

omit [IsAffine S.X.left] in
theorem minimalCongruentLieQuotientMk_apply (r s : ℝ≥0)
    (X : (minimalCongruentLie F T hT r).toAddSubgroup) :
    minimalCongruentLieQuotientMk F S hS r s X = Submodule.Quotient.mk ⟨X.1, X.2⟩ :=
  rfl

omit [IsAffine S.X.left] in
theorem minimalCongruentLieQuotientMk_surjective (r s : ℝ≥0) :
    Function.Surjective (minimalCongruentLieQuotientMk F S hS r s) := fun x =>
  Exists.elim (Submodule.Quotient.mk_surjective _ x) fun X hX => ⟨⟨X.1, X.2⟩, hX⟩

omit [IsAffine S.X.left] in
theorem minimalCongruentLieQuotientMk_eq_zero_iff (r s : ℝ≥0)
    (X : (minimalCongruentLie F T hT r).toAddSubgroup) :
    minimalCongruentLieQuotientMk F S hS r s X = 0 ↔
      (X : GenericLie O (T).toGrp) ∈ (minimalCongruentLie F T hT s).toAddSubgroup :=
  Submodule.Quotient.mk_eq_zero _

/-- The relational Galois equivariance in terms of `minimalCongruentQuotientIsoHom` and
`minimalCongruentLieQuotientMk`. -/
theorem minimalCongruentQuotientIsoHom_galois {r s : ℝ≥0}
    {e : minimalCongruentQuotient F T hT r s ≃*
      Multiplicative (minimalCongruentLieQuotient F T hT r s)}
    (he : MinimalCongruentQuotientIsoGalois F S hS r s e) (σ : K ≃ₐ[F] K)
    (g : minimalCongruentPoints F T hT r) (X : (minimalCongruentLie F T hT r).toAddSubgroup)
    (h : minimalCongruentQuotientIsoHom F S hS r s e g =
      Multiplicative.ofAdd (minimalCongruentLieQuotientMk F S hS r s X)) :
    ∃ (hg : torusUnramifiedConjugate F S σ g ∈ minimalCongruentPoints F T hT r)
      (hX : torusGenericLieConjugate F S σ X ∈ (minimalCongruentLie F T hT r).toAddSubgroup),
      minimalCongruentQuotientIsoHom F S hS r s e ⟨_, hg⟩ =
        Multiplicative.ofAdd (minimalCongruentLieQuotientMk F S hS r s ⟨_, hX⟩) :=
  Exists.elim (he σ g ⟨X.1, X.2⟩ h) fun hg hrest =>
    Exists.elim hrest fun hX heq => ⟨hg, hX, heq⟩

omit [IsAffine S.X.left] in
/-- Fixed classes of `T(K)_r / T(K)_s` have rational representatives, in the form used by
`hasMoyPrasadQuotientIso_comap_of_fixedRepresentatives`. -/
theorem minimalCongruentPoints_fixedRepresentatives
    (hcoh : MinimalCongruentCohomologyStatement.{u}) {r s : ℝ≥0} (hs : 0 < s) :
    ∀ g ∈ minimalCongruentPoints F T hT r,
      (∀ σ : K ≃ₐ[F] K, g⁻¹ * torusUnramifiedConjugate F S σ g ∈ minimalCongruentPoints F T hT s) →
        ∃ h ∈ minimalCongruentPoints F T hT s, g * h ∈ (torusUnramifiedExtend F S).range :=
  fun g hg hfix => exists_mem_minimalCongruentPoints_mul_mem_range F S hS hcoh hs g hg hfix

/-- Fixed classes of `𝔱(K)_r / 𝔱(K)_s` have rational representatives, in the form used by
`hasMoyPrasadQuotientIso_comap_of_fixedRepresentatives`. -/
theorem minimalCongruentLie_fixedRepresentatives (r s : ℝ≥0) :
    ∀ X ∈ (minimalCongruentLie F T hT r).toAddSubgroup,
      (∀ σ : K ≃ₐ[F] K, torusGenericLieConjugate F S σ X - X ∈
        (minimalCongruentLie F T hT s).toAddSubgroup) →
        ∃ Y ∈ (minimalCongruentLie F T hT s).toAddSubgroup, X + Y ∈ (torusBaseChangeLie F S).range :=
  fun X _ hX => Exists.elim (exists_mem_minimalCongruentLie_add_eq_baseChangeMap F S hS s X hX)
    fun Y hY => ⟨Y, hY.1, hY.2⟩

/-- **Descent of an equivariant isomorphism.** Assume the cohomology statement for the minimal
congruent filtration (corrected KP Corollary B.10.14), and let `0 < r ≤ s`. A Galois-equivariant
isomorphism `T(K)_r / T(K)_s ≅ 𝔱(K)_r / 𝔱(K)_s` gives `S(F)_r / S(F)_s ≅ 𝔰_r / 𝔰_s`. -/
theorem hasMoyPrasadQuotientIso_base_of_galois (hcoh : MinimalCongruentCohomologyStatement.{u})
    {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s)
    (e : minimalCongruentQuotient F T hT r s ≃*
      Multiplicative (minimalCongruentLieQuotient F T hT r s))
    (he : MinimalCongruentQuotientIsoGalois F S hS r s e) :
    HasMoyPrasadQuotientIso
      (minimalCongruentBasePoints F S hT r) (minimalCongruentBasePoints F S hT s)
      (minimalCongruentBaseLie F S hS r) (minimalCongruentBaseLie F S hS s) :=
  hasMoyPrasadQuotientIso_comap_of_fixedRepresentatives
    (minimalCongruentPoints_antitone F T hT hrs)
    (fun _ hx => minimalCongruentLie_antitone F T hT hrs hx)
    (fun σ x => torusUnramifiedConjugate F S σ x) (fun σ X => torusGenericLieConjugate F S σ X)
    (torusUnramifiedExtend F S) (torusBaseChangeLie F S)
    (torusUnramifiedConjugate_extend F S) (torusGenericLieConjugate_baseChangeMap F S)
    (minimalCongruentQuotientIsoHom F S hS r s e)
    (minimalCongruentQuotientIsoHom_surjective F S hS r s e)
    (ker_minimalCongruentQuotientIsoHom F S hS r s e)
    (minimalCongruentLieQuotientMk F S hS r s)
    (minimalCongruentLieQuotientMk_surjective F S hS r s)
    (minimalCongruentLieQuotientMk_eq_zero_iff F S hS r s)
    (minimalCongruentQuotientIsoHom_galois F S hS he)
    (minimalCongruentPoints_fixedRepresentatives F S hS hcoh (lt_of_lt_of_le hr hrs))
    (minimalCongruentLie_fixedRepresentatives F S hS r s)

/-- Depth arithmetic for the second alternative of KP §13.5: if `r = r₀ + n` with `0 ≤ r₀ < 1`,
`n` a positive integer and `s ≤ r₀ + 2n`, then `1 ≤ r` and `s ≤ r + ⌊r⌋`. -/
theorem one_le_and_le_add_floor_of_level {r₀ s : ℝ≥0} {n : ℕ} (hr₀ : r₀ < 1) (hn : 0 < n)
    (hs : s ≤ r₀ + 2 * n) : 1 ≤ r₀ + n ∧ s ≤ r₀ + n + ⌊r₀ + (n : ℝ≥0)⌋₊ := by
  have hfloor : ⌊r₀ + (n : ℝ≥0)⌋₊ = n :=
    (Nat.floor_eq_iff zero_le).mpr
      ⟨le_add_self, (add_lt_add_left hr₀ (n : ℝ≥0)).trans_eq (add_comm 1 (n : ℝ≥0))⟩
  refine ⟨(Nat.one_le_cast.mpr hn).trans le_add_self, ?_⟩
  rw [hfloor, add_assoc, ← two_mul]
  exact hs

/-- Galois compatibility of the Moy–Prasad homomorphism of KP Proposition B.10.16,
with the conjugate Lie vector named `Y`. -/
theorem minimalCongruentMoyPrasad_galois_of_conjugate_eq {r s : ℝ≥0} (h1 : 1 ≤ r)
    (hrs : r ≤ s) (hs : s ≤ r + ⌊r⌋₊) (σ : K ≃ₐ[F] K) (g : minimalCongruentPoints F T hT r)
    (X : minimalCongruentLie F T hT r)
    (hX : minimalCongruentMoyPrasad F T hT IntegralModel.congruenceModelLieLattice
        IntegralModel.congruenceLieFunctoriality r s h1 hrs hs (QuotientGroup.mk g) =
      Multiplicative.ofAdd (Submodule.Quotient.mk X))
    (Y : GenericLie O (T).toGrp) (hY : torusGenericLieConjugate F S σ X.val = Y) :
    ∃ (hg : rationalConjugate F K S.toGrp σ g.val ∈ minimalCongruentPoints F T hT r)
      (hX' : Y ∈ minimalCongruentLie F T hT r),
      minimalCongruentMoyPrasad F T hT IntegralModel.congruenceModelLieLattice
          IntegralModel.congruenceLieFunctoriality r s h1 hrs hs (QuotientGroup.mk ⟨_, hg⟩) =
        Multiplicative.ofAdd (Submodule.Quotient.mk ⟨_, hX'⟩) := by
  subst hY
  exact minimalCongruentMoyPrasad_integer_galois F S hS minimalCongruentUnramifiedDescentStatement
    IntegralModel.congruenceModelLieLattice IntegralModel.congruenceLieFunctoriality r s h1 hrs hs
    σ g X hX

/-- The Moy–Prasad homomorphism of KP Proposition B.10.16 commutes with `Gal(K/F)`. -/
theorem minimalCongruentMoyPrasad_homGalois {r s : ℝ≥0} (h1 : 1 ≤ r) (hrs : r ≤ s)
    (hs : s ≤ r + ⌊r⌋₊) :
    MinimalCongruentQuotientHomGalois F S hS r s
      (minimalCongruentMoyPrasad F T hT IntegralModel.congruenceModelLieLattice
        IntegralModel.congruenceLieFunctoriality r s h1 hrs hs) := by
  intro σ g X hX
  exact minimalCongruentMoyPrasad_galois_of_conjugate_eq F S hS h1 hrs hs σ g X hX _
    (torusGenericLieConjugate_apply F S σ X.val)

/-- In the range of KP Proposition B.10.16, the bijectivity statement makes the Moy–Prasad
homomorphism an isomorphism, which commutes with `Gal(K/F)`. -/
theorem exists_galois_quotientIso_of_bijective
    (hbij : MinimalCongruentMoyPrasadBijectiveStatement.{u}) {r s : ℝ≥0} (h1 : 1 ≤ r)
    (hrs : r ≤ s) (hs : s ≤ r + ⌊r⌋₊) :
    ∃ e : minimalCongruentQuotient F T hT r s ≃*
        Multiplicative (minimalCongruentLieQuotient F T hT r s),
      MinimalCongruentQuotientIsoGalois F S hS r s e :=
  ⟨minimalCongruentMoyPrasadIso F T hT hbij h1 hrs hs,
    minimalCongruentQuotientIsoGalois_of_apply F S hS _ _
      (minimalCongruentMoyPrasadIso_apply F T hT hbij h1 hrs hs)
      (minimalCongruentMoyPrasad_homGalois F S hS h1 hrs hs)⟩

/-- In the range of the corrected KP Proposition B.10.17, some isomorphism
`T(K)_r / T(K)_s ≅ 𝔱(K)_r / 𝔱(K)_s` commutes with `Gal(K/F)`. -/
theorem exists_galois_quotientIso_shallow {r s : ℝ≥0} (hr : 0 < r) (hrs : r < s)
    (hs : s ≤ r + 1) (h₂r : s ≤ 2 * r) :
    ∃ e : minimalCongruentQuotient F T hT r s ≃*
        Multiplicative (minimalCongruentLieQuotient F T hT r s),
      MinimalCongruentQuotientIsoGalois F S hS r s e :=
  minimalCongruentMoyPrasad_shallow_galois F S hS minimalCongruentUnramifiedDescentStatement
    minimalCongruentKernelImage minimalCongruentResiduePower IntegralModel.congruenceModelLieLattice
    r s hr hrs hs h₂r

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- The weakly induced comparison has the relational equivariance used for descent. -/
private theorem weaklyInducedQuotientIso_galois
    (hWeak : IsWeaklyInducedTorus F T) {r s : ℝ≥0}
    (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r) :
    MinimalCongruentQuotientIsoGalois F S hS r s
      (minimalCongruentMoyPrasadOfWeaklyInduced F T hT r s hr hrs hs hWeak) := by
  have he := minimalCongruentMoyPrasadOfWeaklyInduced_galois.{u} F S hS hWeak r s hr hrs hs
  -- Compare the equivariance propositions with the filtration definitions folded.
  with_reducible exact he

/-- **Equivariant isomorphisms over `K`.** In each of the three alternatives of KP §13.5 with
`0 < r < s`, some isomorphism `T(K)_r / T(K)_s ≅ 𝔱(K)_r / 𝔱(K)_s` commutes with `Gal(K/F)`:
(1) the weakly induced comparison, (2) the Moy–Prasad homomorphism of KP Proposition B.10.16,
assuming its bijectivity, (3) the isomorphism of the corrected Proposition B.10.17. -/
theorem exists_galois_quotientIso (hbij : MinimalCongruentMoyPrasadBijectiveStatement.{u})
    {r s : ℝ≥0} (hr : 0 < r) (hrs : r < s)
    (halt : (IsWeaklyInducedTorus F T ∧ s ≤ 2 * r) ∨
      (∃ (r₀ : ℝ≥0) (n : ℕ), r₀ < 1 ∧ 0 < n ∧ r = r₀ + n ∧ s ≤ r₀ + 2 * n) ∨
      (s ≤ 2 * r ∧ 2 * r ≤ r + 1)) :
    ∃ e : minimalCongruentQuotient F T hT r s ≃*
        Multiplicative (minimalCongruentLieQuotient F T hT r s),
      MinimalCongruentQuotientIsoGalois F S hS r s e := by
  rcases halt with ⟨hWeak, hs⟩ | ⟨r₀, n, hr₀, hn, hrn, hs⟩ | ⟨hs, h2⟩
  · exact ⟨_, weaklyInducedQuotientIso_galois F S hS hWeak hr hrs.le hs⟩
  · have key := one_le_and_le_add_floor_of_level hr₀ hn hs
    rw [← hrn] at key
    exact exists_galois_quotientIso_of_bijective F S hS hbij key.1 hrs.le key.2
  · exact exists_galois_quotientIso_shallow F S hS hr hrs (hs.trans h2) hs

end Langlands.Geometry.Building

namespace Langlands.Geometry.Building

/-- **KP Theorem 13.5.1 (1) for tori, from the cohomology vanishing and the bijectivity of
KP Proposition B.10.16.** The cohomology statement for the minimal congruent filtration
(corrected KP Corollary B.10.14) and the bijectivity statement of Proposition B.10.16 imply
`MinimalCongruentBaseMoyPrasadStatement`. -/
theorem minimalCongruentBaseMoyPrasad_of_cohomology_of_bijective :
    MinimalCongruentBaseMoyPrasadDescentStatement.{u} := by
  intro hcoh hbij F _ _ _ _ S _ _ hS r s hr hrs halt
  rcases eq_or_lt_of_le hrs with rfl | hlt
  · exact hasMoyPrasadQuotientIso_self _ _
  · exact Exists.elim (exists_galois_quotientIso F S hS hbij hr hlt halt) fun e he =>
      hasMoyPrasadQuotientIso_base_of_galois F S hS hcoh hr hrs e he

end Langlands.Geometry.Building
