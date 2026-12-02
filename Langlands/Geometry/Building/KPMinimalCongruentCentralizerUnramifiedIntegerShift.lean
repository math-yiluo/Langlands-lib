import Langlands.Geometry.Building.KPMinimalCongruentCentralizerUnramifiedCases
import Langlands.Geometry.Building.KPMoyPrasadUnramifiedCongruenceProof
import Langlands.GroupScheme.IntegralModel.CongruenceLieCoefficientConjugation
import Langlands.GroupScheme.IntegralModel.CongruenceLiePropertiesProof
import Langlands.GroupScheme.IntegralModel.CongruenceLieTruncationProof
import Langlands.GroupScheme.IntegralModel.SmoothHomExtensionProof
import Langlands.GroupScheme.Dilatation.StructureProof
import Langlands.BruhatTits.IntegralModels.UnramifiedTorusIwahoriModelAssembly
import Langlands.BruhatTits.IntegralModels.MinimalCongruentCell
import Langlands.Geometry.FormalGroup.CompletedUnramifiedFrobenius
import Langlands.Galois.Local.SeparableUnramifiedCompletion
import Langlands.GroupScheme.Descent.FiniteUnramifiedAutomorphismLift

/-! # The integer-shift case of the centralizer Moy–Prasad isomorphism over `F^ur`

Let `Z = Z_G(S)` be the centralizer of the maximal split torus of a parahoric building datum `P`
over a nonarchimedean local field `F`, `K = F^ur` and `𝒪_K` its integers. For `r = r₀ + n` with
`0 ≤ r₀ < 1`, `n` a positive integer and `r ≤ s ≤ r₀ + 2n`, this module proves the
Galois-equivariant isomorphism `Z(K)_{x₀,r} / Z(K)_{x₀,s} ≅ 𝔷(K)_r / 𝔷(K)_s`
(`MinimalCongruentCentralizerUnramifiedIntegerShiftCaseStatement`), following the proof of KP
Theorem 13.5.1 under condition (2) (printed p. 475), carried out over `𝒪_K`: the isomorphism is
the congruence–Lie homomorphism of KP Proposition A.5.19 for the base change of the model `𝒵_{r₀}`
to `𝒪_K`, at the levels `n ≤ 2n`.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.IntegralModel
open Langlands.BruhatTits.IntegralModels
open Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

private local instance integerShiftIntegersHenselian (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    HenselianLocalRing (fixedFieldIntegers F) :=
  (fixedFieldIntegers_strictHenselian F).2.1

attribute [local instance 2000] HenselianLocalRing.toIsLocalRing

private local instance integerShiftIntegerTower (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

/- The affineness instance for the generic fibre of a base change is the one used by the
statements on coefficient conjugation of congruence–Lie classes. -/
attribute [local instance]
  Langlands.GroupScheme.IntegralModel.instIsAffineHomHomSchemeXOverSpecOfBaseChanged_1

private theorem integerConjugation_commutes {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F) :
    (algebraMap (fixedFieldIntegers F) (inertiaFixedField F)).comp
        (fixedFieldIntegerAlgAut F σ).toRingHom =
      σ.toRingHom.comp (algebraMap (fixedFieldIntegers F) (inertiaFixedField F)) :=
  RingHom.ext (fun x =>
    Langlands.GroupScheme.Descent.FiniteUnramified.fixedFieldIntegerAut_coe F σ x)

private theorem integerShift_le_two_mul (n : ℕ+) : n ≤ 2 * n := by
  rw [← PNat.coe_le_coe, PNat.mul_coe, PNat.val_ofNat]
  omega

private theorem integerShift_two_mul_coe_le (n : ℕ+) : ((2 * n : ℕ+) : ℕ) ≤ 2 * (n : ℕ) := by
  rw [PNat.mul_coe, PNat.val_ofNat]

section QuotientTransport

/- A surjective homomorphism onto a lattice quotient, with its kernel and its compatibility with
given actions, transported along equalities of the groups and lattices involved; on the target,
the submodule quotient becomes the quotient of additive groups. -/
private theorem exists_quotientHom_of_eq {Γ R V I : Type*} [Group Γ] [CommRing R]
    [AddCommGroup V] [Module R V] (a : I → Γ → Γ) (b : I → V → V)
    {C D Zr Zs : Subgroup Γ} {A B : Submodule R V} {Lr Ls : AddSubgroup V}
    (hC : C = Zr) (hD : D = Zs) (hA : A.toAddSubgroup = Lr) (hB : B.toAddSubgroup = Ls)
    (T : C →* Multiplicative (A ⧸ B.comap A.subtype))
    (hsurj : Function.Surjective T) (hker : T.ker = D.subgroupOf C)
    (hgal : ∀ (i : I) (g : C) (X : A), T g = Multiplicative.ofAdd (Submodule.Quotient.mk X) →
      ∃ (hg : a i g ∈ C) (hX : b i X ∈ A),
        T ⟨_, hg⟩ = Multiplicative.ofAdd (Submodule.Quotient.mk ⟨_, hX⟩)) :
    ∃ φ : Zr →* Multiplicative (Lr ⧸ Ls.addSubgroupOf Lr),
      Function.Surjective φ ∧ φ.ker = Zs.subgroupOf Zr ∧
      ∀ (i : I) (g : Zr) (X : Lr), φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
        ∃ (hg : a i g ∈ Zr) (hX : b i X ∈ Lr),
          φ ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩) := by
  subst hC hD hA hB
  let e : A ≃+ A.toAddSubgroup :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have he : (B.comap A.subtype).toAddSubgroup.map (e : A →+ A.toAddSubgroup) =
      B.toAddSubgroup.addSubgroupOf A.toAddSubgroup := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x.1, x.2⟩, hx, rfl⟩
  let Ψ : (A ⧸ B.comap A.subtype) ≃+
      (A.toAddSubgroup ⧸ B.toAddSubgroup.addSubgroupOf A.toAddSubgroup) :=
    QuotientAddGroup.congr (B.comap A.subtype).toAddSubgroup _ e he
  have hΨ (X : A) : Ψ (Submodule.Quotient.mk X) = QuotientAddGroup.mk (e X) := rfl
  have hinj : Function.Injective Ψ.toAddMonoidHom.toMultiplicative := by
    intro x y h
    apply Multiplicative.toAdd.injective
    apply Ψ.injective
    exact congrArg Multiplicative.toAdd h
  refine ⟨Ψ.toAddMonoidHom.toMultiplicative.comp T, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨g, hg⟩ := hsurj (Multiplicative.ofAdd (Ψ.symm (Multiplicative.toAdd y)))
    refine ⟨g, ?_⟩
    change Multiplicative.ofAdd (Ψ (Multiplicative.toAdd (T g))) = y
    rw [hg, toAdd_ofAdd, AddEquiv.apply_symm_apply, ofAdd_toAdd]
  · rw [← hker, ← MonoidHom.comap_ker, (MonoidHom.ker_eq_bot_iff _).mpr hinj,
      MonoidHom.comap_bot]
  · intro i g X hgX
    have hT : T g = Multiplicative.ofAdd (Submodule.Quotient.mk (e.symm X)) := by
      apply hinj
      refine hgX.trans ?_
      change Multiplicative.ofAdd (QuotientAddGroup.mk X) =
        Multiplicative.ofAdd (Ψ (Submodule.Quotient.mk (e.symm X)))
      rw [hΨ, AddEquiv.apply_symm_apply]
    obtain ⟨hg, hX, h⟩ := hgal i g (e.symm X) hT
    refine ⟨hg, hX, ?_⟩
    change Multiplicative.ofAdd (Ψ (Multiplicative.toAdd (T ⟨_, hg⟩))) = _
    rw [h, toAdd_ofAdd, hΨ]
    rfl

end QuotientTransport

section Models

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]

/- KP Corollary 2.10.10 over `𝒪_K`: the identity of `H` extends to a model homomorphism
`M → N` when `M` is smooth and `M(𝒪_K) ⊆ N(𝒪_K)`. -/
omit [IsAffineHom H.X.hom] in
private theorem unramifiedModel_exists_hom
    {M N : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H}
    (hM : M.IsSmooth) (h : M.integralPoints ≤ N.integralPoints) : Nonempty (M.Hom N (𝟙 H)) :=
  exists_hom_of_map_integralPoints_le (M := N) (n := 𝟙 H)
    IntegralModel.smoothHomExtension F hM rfl (by
      rintro _ ⟨x, hx, rfl⟩
      simpa only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id] using h hx)

private theorem unramifiedModel_lieLattice_le
    {M N : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H}
    (hM : M.IsSmooth) (h : M.integralPoints ≤ N.integralPoints) :
    M.lieLattice ≤ N.lieLattice :=
  (unramifiedModel_exists_hom hM h).some.lieLattice_le_of_id

private theorem unramifiedModel_lieLattice_eq
    {M N : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H}
    (hM : M.IsSmooth) (hN : N.IsSmooth) (h : M.integralPoints = N.integralPoints) :
    M.lieLattice = N.lieLattice :=
  le_antisymm (unramifiedModel_lieLattice_le hM h.le) (unramifiedModel_lieLattice_le hN h.ge)

/- The level-`k` Lie lattice `𝔪^k • Lie(M)` of a smooth model is the Lie lattice of every smooth
model whose integral points are the level-`k` congruence subgroup of `M`: by KP Lemma
A.5.13(4) it is the Lie lattice of the congruence model, which is smooth. -/
private theorem lieLatticeAt_eq_lieLattice_of_integralPoints
    (h𝔩 : CongruenceModelLieLatticeStatement.{u})
    {M N : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H}
    (hM : M.IsSmooth) (hN : N.IsSmooth) (k : ℕ+)
    (h : N.integralPoints = M.congruenceSubgroupAt k) :
    M.lieLatticeAt k = N.lieLattice := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (fixedFieldIntegers F)
  have hC : (M.congruenceModel hπ (k : ℕ)).IsSmooth :=
    (IntegralModel.dilatationStructure.2 _ _ H M π hπ hM k).1
  exact (h𝔩 _ _ H M π hπ k).symm.trans
    (unramifiedModel_lieLattice_eq hC hN ((M.integralPoints_congruenceModel hπ k).trans h.symm))

end Models

section UnramifiedConjugation

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]

/- The integral points of `M ⊗ 𝒪_K` are stable under `Aut(K/F)`: conjugating the coefficients
of an integral section conjugates its value. -/
omit [IsAffineHom G.X.hom] in
private theorem baseChangeUnramified_integralPoints_conjugate_mem
    (M : IntegralModel ↥𝒪[F] F G) (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
    {g : rationalPoints (baseChanged F (inertiaFixedField F) G)}
    (hg : g ∈ (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).integralPoints) :
    rationalConjugate F (inertiaFixedField F) G σ g ∈ (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).integralPoints := by
  obtain ⟨x, hx⟩ := hg
  subst hx
  exact ⟨M.coefficientConjugateSection (fixedFieldIntegers F) (inertiaFixedField F)
      (fixedFieldIntegerAlgAut F σ) x,
    M.integralPointMap_coefficientConjugateSection (fixedFieldIntegers F) (inertiaFixedField F)
      (fixedFieldIntegerAlgAut F σ) σ (integerConjugation_commutes σ) x⟩

/- The Lie lattice of `M ⊗ 𝒪_K` is stable under the coefficient action of `Aut(K/F)`. -/
private theorem baseChangeUnramified_lieLattice_conjugate_mem
    (M : IntegralModel ↥𝒪[F] F G) (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
    {X : GenericLie (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)}
    (hX : X ∈ (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLattice) :
    (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)).symm
      (Lie.baseChangeGaloisEquiv F (inertiaFixedField F) G σ
        (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G) X)) ∈
      (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLattice := by
  obtain ⟨Y, hY⟩ := hX
  subst hY
  exact ⟨M.coefficientConjugateLie (fixedFieldIntegers F) (inertiaFixedField F)
      (fixedFieldIntegerAlgAut F σ) Y,
    M.lieMap_coefficientConjugateLie (fixedFieldIntegers F) (inertiaFixedField F)
      (fixedFieldIntegerAlgAut F σ) σ (integerConjugation_commutes σ) Y⟩

/- The stability of `Lie(M ⊗ 𝒪_K)` under `Aut(K/F)`, for a lattice given as equal to it. -/
private theorem lieLattice_conjugate_mem_of_eq (M : IntegralModel ↥𝒪[F] F G)
    {L : Submodule (fixedFieldIntegers F)
      (GenericLie (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G))}
    (hL : L = (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLattice)
    (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
    {X : GenericLie (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)}
    (hX : X ∈ L) :
    (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)).symm
      (Lie.baseChangeGaloisEquiv F (inertiaFixedField F) G σ
        (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G) X)) ∈
      L := by
  subst hL
  exact baseChangeUnramified_lieLattice_conjugate_mem M σ hX

/- The coefficient action of `σ ∈ Aut(K/F)` on `Lie(G_K)` is additive. -/
set_option synthInstance.maxHeartbeats 120000 in
private theorem baseChangeGaloisLie_sub (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
    (u v : GenericLie (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)) :
    (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)).symm ((Lie.baseChangeGaloisEquiv F (inertiaFixedField F) G σ) ((GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)) (u - v))) =
      (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)).symm ((Lie.baseChangeGaloisEquiv F (inertiaFixedField F) G σ) ((GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)) u)) - (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)).symm ((Lie.baseChangeGaloisEquiv F (inertiaFixedField F) G σ) ((GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)) v)) := by
  have h1 : (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)) (u - v) = (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)) u - (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)) v := (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)).toLinearMap.map_sub u v
  have h2 : (Lie.baseChangeGaloisEquiv F (inertiaFixedField F) G σ) ((GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)) u - (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)) v) = (Lie.baseChangeGaloisEquiv F (inertiaFixedField F) G σ) ((GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)) u) - (Lie.baseChangeGaloisEquiv F (inertiaFixedField F) G σ) ((GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)) v) :=
    (Lie.baseChangeGaloisEquiv F (inertiaFixedField F) G σ).toLinearMap.map_sub _ _
  have h3 : (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)).symm ((Lie.baseChangeGaloisEquiv F (inertiaFixedField F) G σ) ((GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)) u) - (Lie.baseChangeGaloisEquiv F (inertiaFixedField F) G σ) ((GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)) v)) =
      (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)).symm ((Lie.baseChangeGaloisEquiv F (inertiaFixedField F) G σ) ((GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)) u)) - (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)).symm ((Lie.baseChangeGaloisEquiv F (inertiaFixedField F) G σ) ((GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)) v)) :=
    (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)).symm.toLinearMap.map_sub _ _
  exact (congrArg (fun z => (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)).symm ((Lie.baseChangeGaloisEquiv F (inertiaFixedField F) G σ) z)) h1).trans
    ((congrArg (fun z => (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)).symm z) h2).trans h3)

end UnramifiedConjugation

/- The congruence–Lie homomorphism of KP Proposition A.5.19 for `M ⊗ 𝒪_K` at the levels
`k ≤ 2k`, projected to the quotient of the level-`k` lattice of `M ⊗ 𝒪_K` by its intersection
with the level-`k` lattice of `M' ⊗ 𝒪_K`. -/
set_option hygiene false in
local notation "integerShiftHom" ishM:max ishM':max ishS:max ishK:max ishL:max =>
  truncatedCongruenceLieHom
    (M := IntegralModel.baseChange ishM' (fixedFieldIntegers F) (inertiaFixedField F))
    (N := IntegralModel.baseChange ishM (fixedFieldIntegers F) (inertiaFixedField F))
    (baseChangeUnramified_isSmooth ishM ishS)
    (integerShift_le_two_mul ishK) (integerShift_two_mul_coe_le ishK) ishL

section IntegerShift

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]

omit [IsAffineHom G.X.hom] in
private theorem baseChangeUnramified_isSmooth (M : IntegralModel ↥𝒪[F] F G) (hM : M.IsSmooth) :
    (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).IsSmooth :=
  M.isSmooth_baseChange (fixedFieldIntegers F) (inertiaFixedField F) hM

set_option maxRecDepth 2000 in
set_option maxHeartbeats 400000 in
private theorem integerShiftHom_surjective (M M' : IntegralModel ↥𝒪[F] F G)
    (hM : M.IsSmooth) (k : ℕ+)
    (hL : (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt (2 * k) ≤
      (M'.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt k) :
    Function.Surjective (integerShiftHom M M' hM k hL) := by
  exact truncatedCongruenceLieSurjectivity (fixedFieldIntegers F) (inertiaFixedField F) _
    (M'.baseChange (fixedFieldIntegers F) (inertiaFixedField F)) (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F))
    (baseChangeUnramified_isSmooth M hM) k (2 * k)
    (integerShift_le_two_mul k) (integerShift_two_mul_coe_le k) hL

set_option maxRecDepth 2000 in
private theorem integerShiftHom_ker (M M' : IntegralModel ↥𝒪[F] F G)
    (hM : M.IsSmooth) (hM' : M'.IsSmooth) (k : ℕ+)
    (hL : (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt (2 * k) ≤
      (M'.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt k)
    (hP : (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupAt (2 * k) ≤
      (M'.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupAt k)
    (hI : (M'.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).integralPoints ≤ (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).integralPoints) :
    (integerShiftHom M M' hM k hL).ker =
      ((M'.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupAt k).subgroupOf
        ((M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupAt k) := by
  have hQ' : (M'.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).IsSmooth :=
    M'.isSmooth_baseChange (fixedFieldIntegers F) (inertiaFixedField F) hM'
  obtain ⟨φ⟩ := unramifiedModel_exists_hom hQ' hI
  exact truncatedCongruenceLieProperties.2.1 (fixedFieldIntegers F) (inertiaFixedField F) _
    (M'.baseChange (fixedFieldIntegers F) (inertiaFixedField F)) (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)) φ hQ'
    (baseChangeUnramified_isSmooth M hM) k (2 * k)
    (integerShift_le_two_mul k) (integerShift_two_mul_coe_le k) hL hP

/- The projected map sends the class of a representative of the A.5.19 value to the class of
the same representative. -/
set_option maxRecDepth 2000 in
private theorem integerShiftHom_of_congruenceLieHom (M M' : IntegralModel ↥𝒪[F] F G)
    (hM : M.IsSmooth) (k : ℕ+)
    (hL : (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt (2 * k) ≤
      (M'.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt k)
    (g : (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupAt k)
    (Y : (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt k)
    (h : (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceLieHom
        (baseChangeUnramified_isSmooth M hM)
        (integerShift_le_two_mul k) (integerShift_two_mul_coe_le k) g =
      Multiplicative.ofAdd (Submodule.Quotient.mk Y)) :
    (integerShiftHom M M' hM k hL) g = Multiplicative.ofAdd (Submodule.Quotient.mk Y) := by
  apply Multiplicative.toAdd.injective
  refine (truncatedCongruenceLieHom_apply
    (baseChangeUnramified_isSmooth M hM)
    (integerShift_le_two_mul k) (integerShift_two_mul_coe_le k) hL g).trans ?_
  refine (congrArg (fun q => Submodule.factor (Submodule.comap_mono hL)
    (Multiplicative.toAdd q)) h).trans ?_
  exact Submodule.factor_mk _ Y

/- The `k`-th power of the maximal ideal of `𝒪_K` is generated by the `k`-th power of a
uniformizer of `F`, which is fixed by `Aut(K/F)`. -/
private theorem exists_fixed_maximalIdeal_pow_generator (k : ℕ+) :
    ∃ a : (IsLocalRing.maximalIdeal (fixedFieldIntegers F) ^ (k : ℕ) :
        Ideal (fixedFieldIntegers F)),
      (IsLocalRing.maximalIdeal (fixedFieldIntegers F) ^ (k : ℕ) :
        Ideal (fixedFieldIntegers F)) = Ideal.span {a.val} ∧
      ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F,
        fixedFieldIntegerAlgAut F σ a.val = a.val := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible ↥𝒪[F]
  let b := integerToFixedField F π
  have hSpan : IsLocalRing.maximalIdeal (fixedFieldIntegers F) ^ (k : ℕ) =
      Ideal.span {b ^ (k : ℕ)} := by
    rw [UnramifiedCompletion.maximalIdeal_before_eq_span_uniformizer F hπ,
      Ideal.span_singleton_pow]
  refine ⟨⟨b ^ (k : ℕ), by rw [hSpan]; exact Ideal.subset_span (by simp)⟩, hSpan, ?_⟩
  intro σ
  change fixedFieldIntegerAlgAut F σ (b ^ (k : ℕ)) = b ^ (k : ℕ)
  rw [map_pow, show fixedFieldIntegerAlgAut F σ b = b from (fixedFieldIntegerAlgAut F σ).commutes π]

set_option maxRecDepth 2000 in
/- The kernel element of `M ⊗ 𝒪_K` representing the conjugate of a level-`k` congruence point is
the coefficient conjugate of the kernel element representing the point. -/
omit [IsAffineHom G.X.hom] in
private theorem congruenceSubgroupEquiv_symm_conjugate (M : IntegralModel ↥𝒪[F] F G) (k : ℕ+)
    (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
    (g : (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupAt k)
    (hσg : rationalConjugate F (inertiaFixedField F) G σ g ∈
      (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupAt k) :
    (((M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupEquiv k).symm ⟨_, hσg⟩).val =
      M.coefficientConjugateSection (fixedFieldIntegers F) (inertiaFixedField F)
        (fixedFieldIntegerAlgAut F σ)
        (((M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupEquiv k).symm g).val := by
  let w := ((M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupEquiv k).symm g
  let w' := ((M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupEquiv k).symm ⟨_, hσg⟩
  have hw : (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupEquiv k w = g :=
    MulEquiv.apply_symm_apply _ g
  have hw' : (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupEquiv k w' = ⟨_, hσg⟩ :=
    MulEquiv.apply_symm_apply _ _
  have h1 : (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).integralPointMap w'.val =
      rationalConjugate F (inertiaFixedField F) G σ g.val :=
    congrArg Subtype.val hw'
  have h2 : (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).integralPointMap w.val = g.val := congrArg Subtype.val hw
  have hh := M.integralPointMap_coefficientConjugateSection (fixedFieldIntegers F)
    (inertiaFixedField F) (fixedFieldIntegerAlgAut F σ) σ (integerConjugation_commutes σ) w.val
  apply (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).integralPointMap_injective
  refine h1.trans ?_
  refine Eq.trans ?_ hh.symm
  exact congrArg (rationalConjugate F (inertiaFixedField F) G σ) h2.symm

set_option maxRecDepth 2000 in
set_option maxHeartbeats 400000 in
/- Galois equivariance of the projected map, when the level-`k` congruence subgroup of
`M ⊗ 𝒪_K` and the level-`k` lattices of `M ⊗ 𝒪_K` and `M' ⊗ 𝒪_K` are stable under `Aut(K/F)`:
the A.5.19 values of a point and of its conjugate have conjugate representatives. -/
private theorem integerShiftHom_galois (M M' : IntegralModel ↥𝒪[F] F G)
    (hM : M.IsSmooth) (k : ℕ+)
    (hL : (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt (2 * k) ≤ (M'.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt k)
    (hC : ∀ (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
      (g : rationalPoints (baseChanged F (inertiaFixedField F) G)),
      g ∈ (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupAt k →
        rationalConjugate F (inertiaFixedField F) G σ g ∈ (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupAt k)
    (hA : ∀ (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
      (X : GenericLie (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)),
      X ∈ (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt k →
        (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)).symm
          (Lie.baseChangeGaloisEquiv F (inertiaFixedField F) G σ
            (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)
              X)) ∈ (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt k)
    (hB : ∀ (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
      (X : GenericLie (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)),
      X ∈ (M'.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt k →
        (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)).symm
          (Lie.baseChangeGaloisEquiv F (inertiaFixedField F) G σ
            (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)
              X)) ∈ (M'.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt k)
    (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
    (g : (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupAt k)
    (X : (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt k)
    (hgX : (integerShiftHom M M' hM k hL) g = Multiplicative.ofAdd (Submodule.Quotient.mk X)) :
    ∃ (hg : rationalConjugate F (inertiaFixedField F) G σ g ∈ (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupAt k)
      (hX : (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)).symm
          (Lie.baseChangeGaloisEquiv F (inertiaFixedField F) G σ
            (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)
              X)) ∈ (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt k),
      (integerShiftHom M M' hM k hL) ⟨_, hg⟩ =
        Multiplicative.ofAdd (Submodule.Quotient.mk ⟨_, hX⟩) := by
  have hσg := hC σ g.val g.property
  refine ⟨hσg, hA σ X.val X.property, ?_⟩
  let w := ((M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupEquiv k).symm g
  let w' := ((M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupEquiv k).symm ⟨_, hσg⟩
  have hw : (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupEquiv k w = g :=
    MulEquiv.apply_symm_apply _ g
  have hw' : (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupEquiv k w' = ⟨_, hσg⟩ :=
    MulEquiv.apply_symm_apply _ _
  have hxσ := congruenceSubgroupEquiv_symm_conjugate M k σ g hσg
  refine Exists.elim (exists_fixed_maximalIdeal_pow_generator (F := F) k) (fun a ha => ?_)
  have hrep := congruenceLieHom_coefficientConjugate_representatives M (fixedFieldIntegers F)
    (inertiaFixedField F) (fixedFieldIntegerAlgAut F σ) (baseChangeUnramified_isSmooth M hM) σ
    (integerConjugation_commutes σ) (integerShift_le_two_mul k)
    (integerShift_two_mul_coe_le k) a ha.1 (ha.2 σ) w w' hxσ
  refine Exists.elim hrep (fun Y hY => Exists.elim hY (fun Y' hYY => ?_))
  have hTg := integerShiftHom_of_congruenceLieHom M M' hM k hL _ Y hYY.2.1
  have hTg' := integerShiftHom_of_congruenceLieHom M M' hM k hL _ Y' hYY.2.2
  have hgX' : (integerShiftHom M M' hM k hL) ((M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupEquiv k w) =
      Multiplicative.ofAdd (Submodule.Quotient.mk X) :=
    (congrArg (fun g => (integerShiftHom M M' hM k hL) g) hw).trans hgX
  have hdiff0 : Y - X ∈ ((M'.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt k).comap ((M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt k).subtype :=
    (Submodule.Quotient.eq _).mp (Multiplicative.ofAdd.injective (hTg.symm.trans hgX'))
  have hdiff : Y.val - X.val ∈ (M'.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt k := hdiff0
  have hdiff' : Y'.val - (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)).symm ((Lie.baseChangeGaloisEquiv F (inertiaFixedField F) G σ) ((GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)) X.val)) ∈ (M'.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt k := by
    have h0 := hB σ _ hdiff
    have hs := baseChangeGaloisLie_sub σ Y.val X.val
    have hs' := hs.trans (congrArg (fun z => z - (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)).symm ((Lie.baseChangeGaloisEquiv F (inertiaFixedField F) G σ) ((GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)) X.val))) hYY.1.symm)
    exact (congrArg (fun z => z ∈ (M'.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt k) hs').mp h0
  have hq : (Submodule.Quotient.mk Y' : ((M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt k) ⧸
        ((M'.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt k).comap ((M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt k).subtype) =
      Submodule.Quotient.mk ⟨_, hA σ X.val X.property⟩ :=
    (Submodule.Quotient.eq _).mpr hdiff'
  exact (congrArg (fun g => (integerShiftHom M M' hM k hL) g) hw').symm.trans
    (hTg'.trans (congrArg Multiplicative.ofAdd hq))

set_option maxRecDepth 2000 in
set_option maxHeartbeats 400000 in
/- The integer-shift isomorphism for the models `M` and `M'`, for groups and lattices given as
equal to the level-`k` congruence subgroups of `M ⊗ 𝒪_K`, `M' ⊗ 𝒪_K` and the level-`k` lattices of
`M ⊗ 𝒪_K`, `M' ⊗ 𝒪_K`. -/
private theorem integerShift_exists_quotientHom (M M' : IntegralModel ↥𝒪[F] F G)
    (hM : M.IsSmooth) (hM' : M'.IsSmooth) (k : ℕ+)
    (hL : (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt (2 * k) ≤
      (M'.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt k)
    (hP : (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupAt (2 * k) ≤
      (M'.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupAt k)
    (hI : (M'.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).integralPoints ≤
      (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).integralPoints)
    (hCσ : ∀ (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
      (g : rationalPoints (baseChanged F (inertiaFixedField F) G)),
      g ∈ (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupAt k →
        rationalConjugate F (inertiaFixedField F) G σ g ∈ (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupAt k)
    (hAσ : ∀ (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
      (X : GenericLie (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)),
      X ∈ (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt k →
        (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)).symm
          (Lie.baseChangeGaloisEquiv F (inertiaFixedField F) G σ
            (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)
              X)) ∈ (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt k)
    (hBσ : ∀ (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
      (X : GenericLie (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)),
      X ∈ (M'.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt k →
        (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)).symm
          (Lie.baseChangeGaloisEquiv F (inertiaFixedField F) G σ
            (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)
              X)) ∈ (M'.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt k)
    {Zr Zs : Subgroup (rationalPoints (baseChanged F (inertiaFixedField F) G))}
    {Lr Ls : AddSubgroup
      (GenericLie (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G))}
    (hC : (M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupAt k = Zr)
    (hD : (M'.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).congruenceSubgroupAt k = Zs)
    (hA : ((M.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt k).toAddSubgroup = Lr)
    (hB : ((M'.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).lieLatticeAt k).toAddSubgroup = Ls) :
    ∃ φ : Zr →* Multiplicative (Lr ⧸ Ls.addSubgroupOf Lr),
      Function.Surjective φ ∧ φ.ker = Zs.subgroupOf Zr ∧
      ∀ (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F) (g : Zr) (X : Lr),
        φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
        ∃ (hg : rationalConjugate F (inertiaFixedField F) G σ g ∈ Zr)
          (hX : (GenericLie.equiv (fixedFieldIntegers F)
              (baseChanged F (inertiaFixedField F) G)).symm
            (Lie.baseChangeGaloisEquiv F (inertiaFixedField F) G σ
              (GenericLie.equiv (fixedFieldIntegers F)
                (baseChanged F (inertiaFixedField F) G) X)) ∈ Lr),
          φ ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩) :=
  exists_quotientHom_of_eq
    (fun σ g => rationalConjugate F (inertiaFixedField F) G σ g)
    (fun σ X => (GenericLie.equiv (fixedFieldIntegers F)
        (baseChanged F (inertiaFixedField F) G)).symm
      (Lie.baseChangeGaloisEquiv F (inertiaFixedField F) G σ
        (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G) X)))
    hC hD hA hB (integerShiftHom M M' hM k hL)
    (integerShiftHom_surjective M M' hM k hL)
    (integerShiftHom_ker M M' hM hM' k hL hP hI)
    (fun σ g X h => integerShiftHom_galois M M' hM k hL hCσ hAσ hBσ σ g X h)

end IntegerShift

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] (P : ParahoricBuildingData G) (hZ : CentralizerModelStatement.{u})

attribute [local instance] ParahoricBuildingData.centralizerAffineHom

private theorem unramifiedModel_isSmooth (t : ℝ≥0) :
    ((P.centralizerModel hZ t).baseChange (fixedFieldIntegers F) (inertiaFixedField F)).IsSmooth :=
  baseChangeUnramified_isSmooth _ (P.centralizerModel_isSmooth hZ t)

private theorem unramifiedModel_integralPoints (t : ℝ≥0) :
    ((P.centralizerModel hZ t).baseChange (fixedFieldIntegers F)
      (inertiaFixedField F)).integralPoints = P.unramifiedCentralizerMoyPrasad t :=
  P.centralizerModel_unramifiedIntegralPoints hZ t

set_option maxHeartbeats 400000 in
private theorem integerShift_moyPrasad_antitone {r s : ℝ≥0} (hrs : r ≤ s) :
    P.unramifiedCentralizerMoyPrasad s ≤ P.unramifiedCentralizerMoyPrasad r :=
  BruhatTits.IntegralModels.minimalCongruentMoyPrasad_antitone
    P.centralizerUnramifiedApartmentLift.2.buildingData
    P.centralizerUnramifiedApartmentLift.2.centralizer_isTorus
    (P.centralizerUnramifiedApartmentLift.2.e P.centralizerBuildingPoint) hrs

private theorem unramifiedModel_lieLattice_antitone {r s : ℝ≥0} (hrs : r ≤ s) :
    ((P.centralizerModel hZ s).baseChange (fixedFieldIntegers F)
        (inertiaFixedField F)).lieLattice ≤
      ((P.centralizerModel hZ r).baseChange (fixedFieldIntegers F)
        (inertiaFixedField F)).lieLattice :=
  unramifiedModel_lieLattice_le (P.unramifiedModel_isSmooth hZ s) (by
    rw [P.unramifiedModel_integralPoints hZ s, P.unramifiedModel_integralPoints hZ r]
    exact P.integerShift_moyPrasad_antitone hrs)

set_option maxHeartbeats 400000 in
/- The level-`k` congruence subgroup of `𝒵_t ⊗ 𝒪_K` is `Z(K)_{x₀,t+k}`. -/
private theorem unramifiedModel_congruenceSubgroupAt (t : ℝ≥0) (k : ℕ+) :
    ((P.centralizerModel hZ t).baseChange (fixedFieldIntegers F)
        (inertiaFixedField F)).congruenceSubgroupAt k =
      P.unramifiedCentralizerMoyPrasad (t + ((k : ℕ) : ℝ≥0)) :=
  unramifiedMoyPrasadCongruence F _ P.centralizerUnramifiedApartmentLift.2.buildingData
    P.centralizerUnramifiedApartmentLift.2.centralizer_isTorus
    (P.centralizerUnramifiedApartmentLift.2.e P.centralizerBuildingPoint) t
    ((P.centralizerModel hZ t).baseChange (fixedFieldIntegers F) (inertiaFixedField F))
    (P.unramifiedModel_isSmooth hZ t) (P.unramifiedModel_integralPoints hZ t) k

/- The level-`k` Lie lattice of `𝒵_t ⊗ 𝒪_K` is `Lie(𝒵_{t+k} ⊗ 𝒪_K)`. -/
private theorem unramifiedModel_lieLatticeAt (h𝔩 : CongruenceModelLieLatticeStatement.{u})
    (t : ℝ≥0) (k : ℕ+) :
    ((P.centralizerModel hZ t).baseChange (fixedFieldIntegers F)
        (inertiaFixedField F)).lieLatticeAt k =
      ((P.centralizerModel hZ (t + ((k : ℕ) : ℝ≥0))).baseChange (fixedFieldIntegers F)
        (inertiaFixedField F)).lieLattice :=
  lieLatticeAt_eq_lieLattice_of_integralPoints h𝔩 (P.unramifiedModel_isSmooth hZ t)
    (P.unramifiedModel_isSmooth hZ _) k
    ((P.unramifiedModel_integralPoints hZ _).trans
      (P.unramifiedModel_congruenceSubgroupAt hZ t k).symm)

include hZ in
/- `Z(K)_{x₀,t}` is stable under `Aut(K/F)`: it is the group of integral points of
`𝒵_t ⊗ 𝒪_K`. -/
private theorem unramifiedCentralizerMoyPrasad_conjugate_mem (t : ℝ≥0)
    (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
    {g : rationalPoints (baseChanged F (inertiaFixedField F) P.centralizer.Z)}
    (hg : g ∈ P.unramifiedCentralizerMoyPrasad t) :
    rationalConjugate F (inertiaFixedField F) P.centralizer.Z σ g ∈
      P.unramifiedCentralizerMoyPrasad t := by
  rw [← P.unramifiedModel_integralPoints hZ t] at hg ⊢
  exact baseChangeUnramified_integralPoints_conjugate_mem _ σ hg

/- The level-`k` congruence subgroup of `𝒵_t ⊗ 𝒪_K` is `Z(K)_{x₀,s}` for `s = t + k`. -/
private theorem unramifiedModel_congruenceSubgroupAt_of_add_eq {t s : ℝ≥0} {k : ℕ+}
    (h : t + ((k : ℕ) : ℝ≥0) = s) :
    ((P.centralizerModel hZ t).baseChange (fixedFieldIntegers F)
        (inertiaFixedField F)).congruenceSubgroupAt k = P.unramifiedCentralizerMoyPrasad s :=
  (P.unramifiedModel_congruenceSubgroupAt hZ t k).trans
    (congrArg P.unramifiedCentralizerMoyPrasad h)

/- The level-`k` Lie lattice of `𝒵_t ⊗ 𝒪_K` is `𝔷(K)_s` for `s = t + k`. -/
private theorem unramifiedModel_lieLatticeAt_of_add_eq {t s : ℝ≥0} {k : ℕ+}
    (h : t + ((k : ℕ) : ℝ≥0) = s) :
    (((P.centralizerModel hZ t).baseChange (fixedFieldIntegers F)
        (inertiaFixedField F)).lieLatticeAt k).toAddSubgroup = P.unramifiedCentralizerLie hZ s :=
  (congrArg Submodule.toAddSubgroup
    (P.unramifiedModel_lieLatticeAt hZ congruenceModelLieLattice t k)).trans
    (congrArg (P.unramifiedCentralizerLie hZ) h)

private theorem unramifiedModel_lieLatticeAt_mono {t t' : ℝ≥0} {k k' : ℕ+}
    (h : t' + ((k' : ℕ) : ℝ≥0) ≤ t + ((k : ℕ) : ℝ≥0)) :
    ((P.centralizerModel hZ t).baseChange (fixedFieldIntegers F)
        (inertiaFixedField F)).lieLatticeAt k ≤
      ((P.centralizerModel hZ t').baseChange (fixedFieldIntegers F)
        (inertiaFixedField F)).lieLatticeAt k' := by
  rw [P.unramifiedModel_lieLatticeAt hZ congruenceModelLieLattice,
    P.unramifiedModel_lieLatticeAt hZ congruenceModelLieLattice]
  exact P.unramifiedModel_lieLattice_antitone hZ h

set_option maxHeartbeats 400000 in
private theorem unramifiedModel_congruenceSubgroupAt_mono {t t' : ℝ≥0} {k k' : ℕ+}
    (h : t' + ((k' : ℕ) : ℝ≥0) ≤ t + ((k : ℕ) : ℝ≥0)) :
    ((P.centralizerModel hZ t).baseChange (fixedFieldIntegers F)
        (inertiaFixedField F)).congruenceSubgroupAt k ≤
      ((P.centralizerModel hZ t').baseChange (fixedFieldIntegers F)
        (inertiaFixedField F)).congruenceSubgroupAt k' := by
  rw [P.unramifiedModel_congruenceSubgroupAt hZ, P.unramifiedModel_congruenceSubgroupAt hZ]
  exact P.integerShift_moyPrasad_antitone h

private theorem unramifiedModel_integralPoints_antitone {t t' : ℝ≥0} (h : t ≤ t') :
    ((P.centralizerModel hZ t').baseChange (fixedFieldIntegers F)
        (inertiaFixedField F)).integralPoints ≤
      ((P.centralizerModel hZ t).baseChange (fixedFieldIntegers F)
        (inertiaFixedField F)).integralPoints := by
  rw [P.unramifiedModel_integralPoints hZ, P.unramifiedModel_integralPoints hZ]
  exact P.integerShift_moyPrasad_antitone h

/- The level-`k` congruence subgroup of `𝒵_t ⊗ 𝒪_K` is stable under `Aut(K/F)`. -/
private theorem unramifiedModel_congruenceSubgroupAt_conjugate_mem (t : ℝ≥0) (k : ℕ+)
    (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
    (g : rationalPoints (baseChanged F (inertiaFixedField F) P.centralizer.Z))
    (hg : g ∈ ((P.centralizerModel hZ t).baseChange (fixedFieldIntegers F)
        (inertiaFixedField F)).congruenceSubgroupAt k) :
    rationalConjugate F (inertiaFixedField F) P.centralizer.Z σ g ∈
      ((P.centralizerModel hZ t).baseChange (fixedFieldIntegers F)
        (inertiaFixedField F)).congruenceSubgroupAt k := by
  rw [P.unramifiedModel_congruenceSubgroupAt hZ] at hg ⊢
  exact P.unramifiedCentralizerMoyPrasad_conjugate_mem hZ _ σ hg

/- The level-`k` Lie lattice of `𝒵_t ⊗ 𝒪_K` is stable under `Aut(K/F)`. -/
private theorem unramifiedModel_lieLatticeAt_conjugate_mem (t : ℝ≥0) (k : ℕ+)
    (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
    (X : GenericLie (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) P.centralizer.Z))
    (hX : X ∈ ((P.centralizerModel hZ t).baseChange (fixedFieldIntegers F)
        (inertiaFixedField F)).lieLatticeAt k) :
    (GenericLie.equiv (fixedFieldIntegers F)
        (baseChanged F (inertiaFixedField F) P.centralizer.Z)).symm
      (Lie.baseChangeGaloisEquiv F (inertiaFixedField F) P.centralizer.Z σ
        (GenericLie.equiv (fixedFieldIntegers F)
          (baseChanged F (inertiaFixedField F) P.centralizer.Z) X)) ∈
      ((P.centralizerModel hZ t).baseChange (fixedFieldIntegers F)
        (inertiaFixedField F)).lieLatticeAt k :=
  lieLattice_conjugate_mem_of_eq _
    (P.unramifiedModel_lieLatticeAt hZ congruenceModelLieLattice t k) σ hX

end ParahoricBuildingData

attribute [local instance] ParahoricBuildingData.centralizerAffineHom

set_option maxHeartbeats 400000 in
/-- **KP Theorem 13.5.1 (1) under condition (2), for `Z` over `F^ur`.** For `r = r₀ + n` with
`0 ≤ r₀ < 1`, `n` a positive integer and `r ≤ s ≤ r₀ + 2n`, the Galois-equivariant isomorphism
`Z(K)_{x₀,r} / Z(K)_{x₀,s} ≅ 𝔷(K)_r / 𝔷(K)_s` exists. It is the congruence–Lie homomorphism
of KP Proposition A.5.19 for `𝒵_{r₀} ⊗ 𝒪_K` at the levels `n ≤ 2n`, read modulo the
level-`n` lattice of `𝒵_{s-n} ⊗ 𝒪_K`. -/
theorem minimalCongruentCentralizerUnramifiedIntegerShiftCase :
    MinimalCongruentCentralizerUnramifiedIntegerShiftCaseStatement.{u} := by
  intro F _ _ _ _ G _ P hZ r s _ hrs hcase
  obtain ⟨r₀, n, -, hn, hrn, hsn⟩ := hcase
  obtain ⟨k, rfl⟩ : ∃ k : ℕ+, (k : ℕ) = n := ⟨⟨n, hn⟩, rfl⟩
  subst hrn
  have hks : (((k : ℕ) : ℝ≥0)) ≤ s := le_trans le_add_self hrs
  have hsk : s - ((k : ℕ) : ℝ≥0) + ((k : ℕ) : ℝ≥0) = s := tsub_add_cancel_of_le hks
  have hr₀ : r₀ ≤ s - ((k : ℕ) : ℝ≥0) := le_tsub_of_add_le_right hrs
  have h2k : s - ((k : ℕ) : ℝ≥0) + ((k : ℕ) : ℝ≥0) ≤ r₀ + (((2 * k : ℕ+) : ℕ) : ℝ≥0) := by
    rw [hsk, PNat.mul_coe, PNat.val_ofNat, Nat.cast_mul, Nat.cast_ofNat]
    exact hsn
  unfold MinimalCongruentCentralizerUnramifiedIsomorphismAt
  exact integerShift_exists_quotientHom (P.centralizerModel hZ r₀)
    (P.centralizerModel hZ (s - ((k : ℕ) : ℝ≥0))) (P.centralizerModel_isSmooth hZ r₀)
    (P.centralizerModel_isSmooth hZ _) k
    (P.unramifiedModel_lieLatticeAt_mono hZ h2k)
    (P.unramifiedModel_congruenceSubgroupAt_mono hZ h2k)
    (P.unramifiedModel_integralPoints_antitone hZ hr₀)
    (P.unramifiedModel_congruenceSubgroupAt_conjugate_mem hZ r₀ k)
    (P.unramifiedModel_lieLatticeAt_conjugate_mem hZ r₀ k)
    (P.unramifiedModel_lieLatticeAt_conjugate_mem hZ _ k)
    (P.unramifiedModel_congruenceSubgroupAt_of_add_eq hZ rfl)
    (P.unramifiedModel_congruenceSubgroupAt_of_add_eq hZ hsk)
    (P.unramifiedModel_lieLatticeAt_of_add_eq hZ rfl)
    (P.unramifiedModel_lieLatticeAt_of_add_eq hZ hsk)

end Langlands.Geometry.Building
