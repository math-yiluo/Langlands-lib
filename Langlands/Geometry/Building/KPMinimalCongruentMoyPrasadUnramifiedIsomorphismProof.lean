import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadIsomorphism
import Langlands.Geometry.Building.KPMoyPrasadEquivariantFamilyProof
import Langlands.Geometry.Building.KPMoyPrasadCongruenceExistenceProof
import Langlands.Geometry.Building.KPMoyPrasadCongruenceEquivarianceProof
import Langlands.Geometry.Building.KPMoyPrasadProductExistenceProof
import Langlands.Geometry.Building.KPMoyPrasadProductEquivarianceProof
import Langlands.Geometry.Building.KPMoyPrasadProductGaloisProof
import Langlands.Geometry.Building.KPMoyPrasadUnramifiedLiftTransportProof
import Langlands.Geometry.Building.KPUnramifiedMoyPrasadOrderedFactorsProof
import Langlands.Geometry.Building.KPMoyPrasadRestrictionAssemblyProof
import Langlands.Geometry.Building.KPUnramifiedMoyPrasadLieGradingProof
import Langlands.Geometry.Building.KPMoyPrasadRootComparisonProof
import Langlands.Geometry.Building.KPUnramifiedMoyPrasadAssemblyProof
import Langlands.Geometry.Building.KPUnramifiedRootBlockGaloisProof
import Langlands.Geometry.Building.KPUnramifiedCentralizerTorusGaloisProof

/-! # KP Theorem 13.5.1 (1) for the ambient group over `F` and over `F^ur`

This module proves `MinimalCongruentMoyPrasadUnramifiedIsomorphismStatement`. In
alternatives (1) and (2) of KP §13.5 the comparison is read off the equivariant family
`moyPrasadEquivariantFamily` at the chosen apartment lift. In alternative (3) the torus and
root-block comparisons over `K = F^ur` are assembled at the chosen lift, and the assembled
homomorphism, which commutes with `Aut(K/F)`, descends to `F`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

open MoyPrasadPieceAssembly (exists_ofAdd_mk_eq)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

/-! ### The shape of the statement and the descent of classes -/

section Abstract

variable {Γ₀ Γ M₀ M : Type*} [Group Γ₀] [Group Γ] [AddCommGroup M₀] [AddCommGroup M]
  {J₀ : ℝ≥0 → Subgroup Γ₀} {J : ℝ≥0 → Subgroup Γ} {A₀ : ℝ≥0 → AddSubgroup M₀}
  {A : ℝ≥0 → AddSubgroup M} {f : Γ₀ →* Γ} {d : M₀ →+ M}

/-- The conclusion of the statement from the inclusions, two quotient homomorphisms and their
square, after replacing the upstairs lattices `V t` by equal lattices `A t`. -/
private theorem unramifiedIsomorphism_of_parts {V : ℝ≥0 → AddSubgroup M} {r s : ℝ≥0}
    (hVA : ∀ t, V t = A t)
    (hf : ∀ t, ∀ g ∈ J₀ t, f g ∈ J t) (hd : ∀ t, ∀ X ∈ A₀ t, d X ∈ A t)
    (φK : MoyPrasadHom (J r) (V r) (V s)) (φ : MoyPrasadHom (J₀ r) (A₀ r) (A₀ s))
    (hKsurj : Function.Surjective φK) (hKker : φK.ker = (J s).subgroupOf (J r))
    (hsurj : Function.Surjective φ) (hker : φ.ker = (J₀ s).subgroupOf (J₀ r))
    (hcomm : MoyPrasadHom.Commutes f d φ φK) :
    (∀ t, ∀ g ∈ J₀ t, f g ∈ J t) ∧ (∀ t, ∀ X ∈ A₀ t, d X ∈ A t) ∧
      ∃ (φK : J r →* Multiplicative (A r ⧸ (A s).addSubgroupOf (A r)))
        (φ : J₀ r →* Multiplicative (A₀ r ⧸ (A₀ s).addSubgroupOf (A₀ r))),
        Function.Surjective φK ∧ φK.ker = (J s).subgroupOf (J r) ∧
        Function.Surjective φ ∧ φ.ker = (J₀ s).subgroupOf (J₀ r) ∧
        ∀ (g : J₀ r) (g' : J r), (g' : Γ) = f g →
          ∀ (X : A₀ r) (Y : A r), (Y : M) = d X →
            φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
              φK g' = Multiplicative.ofAdd (QuotientAddGroup.mk Y) := by
  obtain rfl : V = A := funext hVA
  exact ⟨hf, hd, φK, φ, hKsurj, hKker, hsurj, hker, hcomm⟩

variable {B : AddSubgroup M} {A₀' B₀ : AddSubgroup M₀} {A' : AddSubgroup M}
  {J₀' J₀'' : Subgroup Γ₀} {J' J'' : Subgroup Γ}

private theorem ofAdd_mk_eq_iff_sub_mem (X Y : A') :
    Multiplicative.ofAdd (QuotientAddGroup.mk X : A' ⧸ B.addSubgroupOf A') =
      Multiplicative.ofAdd (QuotientAddGroup.mk Y) ↔ (X : M) - Y ∈ B := by
  rw [Multiplicative.ofAdd.injective.eq_iff, ← sub_eq_zero, ← QuotientAddGroup.mk_sub,
    QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub]

/-- Two representatives have the same class downstairs once their images have the same class
upstairs, when the depth-`s` lattice is reflected. -/
private theorem mk_eq_of_mk_map_eq (hd : ∀ X ∈ A₀', d X ∈ A')
    (hB : ∀ X ∈ A₀', d X ∈ B ↔ X ∈ B₀) (X Y : A₀')
    (hXY : (QuotientAddGroup.mk ⟨d X, hd X X.2⟩ : A' ⧸ B.addSubgroupOf A') =
      QuotientAddGroup.mk ⟨d Y, hd Y Y.2⟩) :
    (QuotientAddGroup.mk X : A₀' ⧸ B₀.addSubgroupOf A₀') = QuotientAddGroup.mk Y := by
  rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_addSubgroupOf] at hXY ⊢
  rw [AddSubgroup.coe_sub]
  refine (hB _ (A₀'.sub_mem X.2 Y.2)).1 ?_
  rw [map_sub]
  exact hXY

/-- A homomorphism upstairs whose values on extended points are classes of extended
representatives descends to a homomorphism with the same square. -/
private theorem exists_commutes_of_lift (hf : ∀ g ∈ J₀', f g ∈ J') (hd : ∀ X ∈ A₀', d X ∈ A')
    (hB : ∀ X ∈ A₀', d X ∈ B ↔ X ∈ B₀) (φK : MoyPrasadHom J' A' B)
    (hlift : ∀ g : J₀', ∃ Y : A₀', φK ⟨f g, hf g g.2⟩ =
      Multiplicative.ofAdd (QuotientAddGroup.mk ⟨d Y, hd Y Y.2⟩)) :
    ∃ φ : MoyPrasadHom J₀' A₀' B₀, MoyPrasadHom.Commutes f d φ φK := by
  classical
  choose Y hY using hlift
  have hclass (g : J₀') (X : A₀') (hX : φK ⟨f g, hf g g.2⟩ =
      Multiplicative.ofAdd (QuotientAddGroup.mk ⟨d X, hd X X.2⟩)) :
      (QuotientAddGroup.mk X : A₀' ⧸ B₀.addSubgroupOf A₀') = QuotientAddGroup.mk (Y g) :=
    mk_eq_of_mk_map_eq hd hB X (Y g) (Multiplicative.ofAdd.injective (hX.symm.trans (hY g)))
  refine ⟨MonoidHom.mk' (fun g => Multiplicative.ofAdd (QuotientAddGroup.mk (Y g))) ?_, ?_⟩
  · intro g₁ g₂
    have hX : φK ⟨f (g₁ * g₂ : J₀'), hf _ (g₁ * g₂).2⟩ = Multiplicative.ofAdd
        (QuotientAddGroup.mk ⟨d (Y g₁ + Y g₂ : A₀'), hd _ (Y g₁ + Y g₂).2⟩) := by
      have he : (⟨f (g₁ * g₂ : J₀'), hf _ (g₁ * g₂).2⟩ : J') =
          ⟨f g₁, hf g₁ g₁.2⟩ * ⟨f g₂, hf g₂ g₂.2⟩ :=
        Subtype.ext (by simp only [Subgroup.coe_mul, map_mul])
      rw [he, map_mul, hY, hY, ← ofAdd_add, ← QuotientAddGroup.mk_add]
      exact congrArg (fun Z : A' => Multiplicative.ofAdd (QuotientAddGroup.mk Z :
        A' ⧸ B.addSubgroupOf A')) (Subtype.ext (by simp only [AddSubgroup.coe_add, map_add]))
    change Multiplicative.ofAdd (QuotientAddGroup.mk (Y (g₁ * g₂))) =
      Multiplicative.ofAdd (QuotientAddGroup.mk (Y g₁)) *
        Multiplicative.ofAdd (QuotientAddGroup.mk (Y g₂))
    rw [← hclass _ _ hX, ← ofAdd_add, ← QuotientAddGroup.mk_add]
  · intro g g' hg X Z hZ hX
    obtain rfl : g' = ⟨f g, hf g g.2⟩ := Subtype.ext hg
    rw [hY g]
    change Multiplicative.ofAdd (QuotientAddGroup.mk (Y g)) =
      Multiplicative.ofAdd (QuotientAddGroup.mk X) at hX
    have h1 := Multiplicative.ofAdd.injective hX
    rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub] at h1
    apply congrArg Multiplicative.ofAdd
    rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub, hZ]
    change d (Y g) - d X ∈ B
    rw [← map_sub]
    exact (hB _ (A₀'.sub_mem (Y g).2 X.2)).2 h1

/-- Surjectivity descends when every extended class is a value on an extended point. -/
private theorem surjective_of_commutes (hf : ∀ g ∈ J₀', f g ∈ J') (hd : ∀ X ∈ A₀', d X ∈ A')
    (hB : ∀ X ∈ A₀', d X ∈ B ↔ X ∈ B₀) {φK : MoyPrasadHom J' A' B}
    {φ : MoyPrasadHom J₀' A₀' B₀} (hφ : MoyPrasadHom.Commutes f d φ φK)
    (hsurj : ∀ Y : A₀', ∃ g : J₀', φK ⟨f g, hf g g.2⟩ =
      Multiplicative.ofAdd (QuotientAddGroup.mk ⟨d Y, hd Y Y.2⟩)) :
    Function.Surjective φ := by
  intro y
  obtain ⟨Y, rfl⟩ := exists_ofAdd_mk_eq _ y
  obtain ⟨g, hg⟩ := hsurj Y
  refine ⟨g, ?_⟩
  obtain ⟨X, hX⟩ := exists_ofAdd_mk_eq _ (φ g)
  have h1 := hφ g ⟨f g, hf g g.2⟩ rfl X ⟨d X, hd X X.2⟩ rfl hX
  rw [hX]
  exact congrArg Multiplicative.ofAdd
    (mk_eq_of_mk_map_eq hd hB X Y (Multiplicative.ofAdd.injective (h1.symm.trans hg)))

/-- The kernel descends when the depth-`s` group and lattice are reflected. -/
private theorem ker_eq_of_commutes (hf : ∀ g ∈ J₀', f g ∈ J') (hd : ∀ X ∈ A₀', d X ∈ A')
    (hB : ∀ X ∈ A₀', d X ∈ B ↔ X ∈ B₀) (hfs : ∀ g ∈ J₀', f g ∈ J'' ↔ g ∈ J₀'')
    {φK : MoyPrasadHom J' A' B} {φ : MoyPrasadHom J₀' A₀' B₀}
    (hφ : MoyPrasadHom.Commutes f d φ φK) (hker : φK.ker = J''.subgroupOf J') :
    φ.ker = J₀''.subgroupOf J₀' := by
  ext g
  obtain ⟨X, hX⟩ := exists_ofAdd_mk_eq _ (φ g)
  have h1 := hφ g ⟨f g, hf g g.2⟩ rfl X ⟨d X, hd X X.2⟩ rfl hX
  have hK : (⟨f g, hf g g.2⟩ : J') ∈ φK.ker ↔ f g ∈ J'' := by
    rw [hker, Subgroup.mem_subgroupOf]
  rw [MonoidHom.mem_ker, hX, ofAdd_eq_one, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_addSubgroupOf, Subgroup.mem_subgroupOf, ← hfs g g.2, ← hK,
    MonoidHom.mem_ker, h1, ofAdd_eq_one, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_addSubgroupOf]
  exact (hB X X.2).symm

end Abstract

/-! ### Alternative (3): assembly at the chosen lift and descent -/

private local instance baseChangedAffineHom {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged k K G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap k K))
  infer_instance

/-- The coefficient action of `σ` on the Lie algebra of the base change, as an additive map. -/
private def lieAction {k K : Type u} [Field k] [Field K] [Algebra k K]
    (R : Type u) [CommRing R] [Algebra R K]
    (H : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom H.X.hom]
    (σ : K ≃ₐ[k] K) : GenericLie R (baseChanged k K H) →+ GenericLie R (baseChanged k K H) :=
  let e := (GenericLie.equiv R (baseChanged k K H)).toAddEquiv
  (e.trans ((Lie.baseChangeGaloisEquiv k K H σ).toAddEquiv.trans e.symm)).toAddMonoidHom

private theorem galoisCompatibility_congr {A V N : Type*} {S T : Type*}
    [SetLike S A] [SetLike T V] {U : S} {W : T}
    (φ : U → N) (q : W → N) {g g' : A} {X X' : V}
    (eg : g = g') (eX : X = X')
    (h : ∃ (hg : g ∈ U) (hX : X ∈ W), φ ⟨g, hg⟩ = q ⟨X, hX⟩) :
    ∃ (hg : g' ∈ U) (hX : X' ∈ W), φ ⟨g', hg⟩ = q ⟨X', hX⟩ := by
  subst g'
  subst X'
  exact h

section LocalField

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "K" => (inertiaFixedField F)
local notation "O" => (fixedFieldIntegers F)

omit [IsAffineHom G.X.hom] in
private theorem baseChangeUnramified_smooth
    {M : IntegralModel ↥𝒪[F] F G} (hM : M.IsSmooth) : M.baseChangeUnramified.IsSmooth := by
  let : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
    Valuation.HasExtension.instAlgebraInteger
      (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
  let : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) K :=
    Valuation.HasExtension.instIsScalarTowerInteger
      (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
  exact M.isSmooth_baseChange (fixedFieldIntegers F) K hM

private theorem lieAction_apply (H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom H.X.hom] (σ : K ≃ₐ[F] K)
    (X : GenericLie (fixedFieldIntegers F) (baseChanged F K H)) :
    lieAction (fixedFieldIntegers F) H σ X = genericLieGaloisConjugate H σ X := rfl

variable (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
  (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder) (x : P.Apartment)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- In alternative (3), assembling the Galois-compatible torus and root-block comparisons at
the chosen lift gives a surjection `G(K)_{x,r} → 𝔤(K)_{x,r}/𝔤(K)_{x,s}` with kernel
`G(K)_{x,s}` commuting with `Aut(K/F)`, for the Lie lattices of the base-changed models. -/
private theorem exists_assembled_unramified
    (hFactors : UnramifiedMoyPrasadOrderedFactorsStatement.{u})
    (hGrading : UnramifiedMoyPrasadLieGradingStatement.{u})
    (hRoot : UnramifiedRootBlockGaloisStatement.{u})
    (hTorus : UnramifiedCentralizerTorusGaloisStatement.{u})
    (hAssembly : UnramifiedMoyPrasadAssemblyStatement.{u})
    {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s) (hs2 : s ≤ 2 * r) (hs1 : s ≤ r + 1) :
    ∃ φ : P.unramifiedApartmentLift.2.buildingData.minimalCongruentMoyPrasad
          P.unramifiedApartmentLift.2.centralizer_isTorus (P.unramifiedApartmentLift.2.e x) r →*
        Multiplicative ((P.moyPrasadModel hG hP h x r).baseChangeUnramified.lieLattice.toAddSubgroup ⧸
          (P.moyPrasadModel hG hP h x s).baseChangeUnramified.lieLattice.toAddSubgroup.addSubgroupOf
            (P.moyPrasadModel hG hP h x r).baseChangeUnramified.lieLattice.toAddSubgroup),
      Function.Surjective φ ∧
      φ.ker = (P.unramifiedApartmentLift.2.buildingData.minimalCongruentMoyPrasad
          P.unramifiedApartmentLift.2.centralizer_isTorus (P.unramifiedApartmentLift.2.e x) s).subgroupOf
        (P.unramifiedApartmentLift.2.buildingData.minimalCongruentMoyPrasad
          P.unramifiedApartmentLift.2.centralizer_isTorus (P.unramifiedApartmentLift.2.e x) r) ∧
      ∀ (σ : K ≃ₐ[F] K)
        (g : P.unramifiedApartmentLift.2.buildingData.minimalCongruentMoyPrasad
          P.unramifiedApartmentLift.2.centralizer_isTorus (P.unramifiedApartmentLift.2.e x) r)
        (X : (P.moyPrasadModel hG hP h x r).baseChangeUnramified.lieLattice.toAddSubgroup),
        φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
        ∃ (hg : rationalConjugate F K G σ g ∈
            P.unramifiedApartmentLift.2.buildingData.minimalCongruentMoyPrasad
              P.unramifiedApartmentLift.2.centralizer_isTorus (P.unramifiedApartmentLift.2.e x) r)
          (hX : genericLieGaloisConjugate G σ X ∈
            (P.moyPrasadModel hG hP h x r).baseChangeUnramified.lieLattice.toAddSubgroup),
          φ ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩) := by
  let L := P.unramifiedApartmentLift.2
  let Mr := (P.moyPrasadModel hG hP h x r).baseChangeUnramified
  let Ms := (P.moyPrasadModel hG hP h x s).baseChangeUnramified
  have hMr : Mr.IsSmooth := baseChangeUnramified_smooth (P.moyPrasadModel_isSmooth hG hP h x r)
  have hMs : Ms.IsSmooth := baseChangeUnramified_smooth (P.moyPrasadModel_isSmooth hG hP h x s)
  have hpr := P.moyPrasadModel_unramifiedIntegralPoints hG hP h x r
  have hps := P.moyPrasadModel_unramifiedIntegralPoints hG hP h x s
  have hTorusMap := @hTorus F _ _ _ _ G _ P P.unramifiedApartmentLift.1 L r s hr hrs hs2
    (Or.inr hs1)
  have hRootMaps := @hRoot F _ _ _ _ G _ P P.unramifiedApartmentLift.1 L x
    r s hr hrs hs2 Mr Ms hMr hMs hpr hps
  -- Specialize assembly in stages to limit elaboration of the dependent types.
  have assembleOverField := @hAssembly hFactors hGrading F _ _ _ _
  have assembleAtLift := @assembleOverField _ _ L.buildingData L.centralizer_isTorus
    (L.e x) r s hr hrs hs2
  have assembleForModels := assembleAtLift Mr Ms hMr hMs hpr hps
  have assembleWithActions := assembleForModels (K ≃ₐ[F] K)
    (fun σ => (rationalConjugate F K G σ).toMonoidHom)
    (lieAction (fixedFieldIntegers F) G)
  have assembleWithTorus := assembleWithActions (by
    obtain ⟨φ, hsurj, hker, hgal⟩ := hTorusMap
    with_reducible
      refine ⟨φ, ?_⟩
      refine ⟨hsurj, ?_⟩
      refine ⟨hker, ?_⟩
      intro σ g X h
      exact galoisCompatibility_congr
        (U := L.buildingData.torusImageWith
          (L.buildingData.minimalCongruentTorusFiltration L.centralizer_isTorus) r)
        (W := (L.buildingData.minimalCongruentTorusLie L.centralizer_isTorus r).toAddSubgroup)
        (⇑φ) (fun Y => Multiplicative.ofAdd (QuotientAddGroup.mk Y))
        (congrFun (MulEquiv.coe_toMonoidHom (rationalConjugate F K G σ)) _).symm
        (lieAction_apply G σ X).symm (hgal σ g X h))
  have hAssembled := assembleWithTorus (by
    obtain ⟨φ, hφ, hgal⟩ := hRootMaps
    with_reducible
      refine ⟨φ, hφ, ?_⟩
      intro σ a g X h
      refine Exists.imp ?_ (hgal σ a g X h)
      intro b hb
      exact galoisCompatibility_congr
        (U := L.buildingData.rootBlockSubgroup (L.e x) r b.1)
        (W := (Mr.lieLattice ⊓ L.buildingData.rootLieSpace b.1).toAddSubgroup)
        (⇑(φ b)) (fun Y => Multiplicative.ofAdd (QuotientAddGroup.mk Y))
        (congrFun (MulEquiv.coe_toMonoidHom (rationalConjugate F K G σ)) _).symm
        (lieAction_apply G σ X).symm hb)
  obtain ⟨φ, hsurj, hker, hgal⟩ := hAssembled
  with_reducible
    refine ⟨φ, hsurj, hker, ?_⟩
    intro σ g X h
    exact galoisCompatibility_congr
      (U := L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) r)
      (W := Mr.lieLattice.toAddSubgroup)
      (⇑φ) (fun Y => Multiplicative.ofAdd (QuotientAddGroup.mk Y))
      (congrFun (MulEquiv.coe_toMonoidHom (rationalConjugate F K G σ)) _)
      (lieAction_apply G σ X) (hgal σ g X h)

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Descent through the chosen lift: a surjection upstairs with the depth-`s` kernel that
commutes with `Aut(K/F)` restricts to a surjection over `F` with the depth-`s` kernel and the
same square on representatives. -/
private theorem exists_base_of_galoisCompatible {r s : ℝ≥0} (hrs : r ≤ s)
    (φK : P.unramifiedApartmentLift.2.buildingData.minimalCongruentMoyPrasad
          P.unramifiedApartmentLift.2.centralizer_isTorus (P.unramifiedApartmentLift.2.e x) r →*
        Multiplicative ((P.moyPrasadModel hG hP h x r).baseChangeUnramified.lieLattice.toAddSubgroup ⧸
          (P.moyPrasadModel hG hP h x s).baseChangeUnramified.lieLattice.toAddSubgroup.addSubgroupOf
            (P.moyPrasadModel hG hP h x r).baseChangeUnramified.lieLattice.toAddSubgroup))
    (hsurj : Function.Surjective φK)
    (hker : φK.ker = (P.unramifiedApartmentLift.2.buildingData.minimalCongruentMoyPrasad
          P.unramifiedApartmentLift.2.centralizer_isTorus (P.unramifiedApartmentLift.2.e x) s).subgroupOf
        (P.unramifiedApartmentLift.2.buildingData.minimalCongruentMoyPrasad
          P.unramifiedApartmentLift.2.centralizer_isTorus (P.unramifiedApartmentLift.2.e x) r))
    (hgal : ∀ (σ : K ≃ₐ[F] K)
        (g : P.unramifiedApartmentLift.2.buildingData.minimalCongruentMoyPrasad
          P.unramifiedApartmentLift.2.centralizer_isTorus (P.unramifiedApartmentLift.2.e x) r)
        (X : (P.moyPrasadModel hG hP h x r).baseChangeUnramified.lieLattice.toAddSubgroup),
        φK g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
        ∃ (hg : rationalConjugate F K G σ g ∈
            P.unramifiedApartmentLift.2.buildingData.minimalCongruentMoyPrasad
              P.unramifiedApartmentLift.2.centralizer_isTorus (P.unramifiedApartmentLift.2.e x) r)
          (hX : genericLieGaloisConjugate G σ X ∈
            (P.moyPrasadModel hG hP h x r).baseChangeUnramified.lieLattice.toAddSubgroup),
          φK ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩)) :
    ∃ φ : P.BaseMoyPrasadHom hG hP h x r s,
      Function.Surjective φ ∧
      φ.ker = (P.minimalCongruentMoyPrasad h x s).subgroupOf (P.minimalCongruentMoyPrasad h x r) ∧
      MoyPrasadHom.Commutes (rationalExtend F K G)
        (GenericLie.baseChangeMap ↥𝒪[F] O K G) φ φK := by
  let L := P.unramifiedApartmentLift.2
  let J := L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x)
  let W (v : ℝ≥0) := (P.moyPrasadModel hG hP h x v).baseChangeUnramified.lieLattice
  let f := rationalExtend F K G
  let d := GenericLie.baseChangeMap ↥𝒪[F] O K G
  have hJ (v : ℝ≥0) (g : rationalPoints G) :
      f g ∈ J v ↔ g ∈ P.minimalCongruentMoyPrasad h x v :=
    P.rationalExtend_mem_moyPrasad_inLift_iff hG hP h x moyPrasadUnramifiedLiftTransport L v g
  have hW (v : ℝ≥0) (X : GenericLie ↥𝒪[F] G) :
      d X ∈ W v ↔ X ∈ P.moyPrasadLie hG hP h x v :=
    (P.moyPrasadModel hG hP h x v).baseChangeMap_mem_lieLattice_baseChangeUnramified_iff X
  have hfJ (v : ℝ≥0) (g : rationalPoints G) (hg : g ∈ P.minimalCongruentMoyPrasad h x v) :
      f g ∈ J v := (hJ v g).2 hg
  have hdW (v : ℝ≥0) (X : GenericLie ↥𝒪[F] G) (hX : X ∈ P.moyPrasadLie hG hP h x v) :
      d X ∈ W v := (hW v X).2 hX
  have hB (X : GenericLie ↥𝒪[F] G) (_ : X ∈ (P.moyPrasadLie hG hP h x r).toAddSubgroup) :
      d X ∈ (W s).toAddSubgroup ↔ X ∈ (P.moyPrasadLie hG hP h x s).toAddSubgroup :=
    hW s X
  have hfs (g : rationalPoints G) (_ : g ∈ P.minimalCongruentMoyPrasad h x r) :
      f g ∈ J s ↔ g ∈ P.minimalCongruentMoyPrasad h x s := hJ s g
  have hWs : W s ≤ W r :=
    (P.moyPrasadModelHom hG hP h x hrs).baseChangeUnramifiedId.lieLattice_le_of_id
  let : LocallyOfFiniteType G.X.hom := by
    let : Smooth G.X.hom := P.isConnectedReductive.smooth
    infer_instance
  -- Values on extended points are classes of extended representatives.
  have hlift (g : P.minimalCongruentMoyPrasad h x r) :
      ∃ Y : (P.moyPrasadLie hG hP h x r).toAddSubgroup, φK ⟨f g, hfJ r g g.2⟩ =
        Multiplicative.ofAdd (QuotientAddGroup.mk ⟨d Y, hdW r Y Y.2⟩) := by
    let gK : J r := ⟨f g, hfJ r g g.2⟩
    obtain ⟨X, hX⟩ := exists_ofAdd_mk_eq _ (φK gK)
    have hconj (σ : K ≃ₐ[F] K) :
        (genericLieGaloisConjugate G σ X : GenericLie O (baseChanged F K G)) - X ∈ W s := by
      obtain ⟨hg', hX', he⟩ := hgal σ gK X hX
      have hfix : (⟨rationalConjugate F K G σ gK, hg'⟩ : J r) = gK :=
        Subtype.ext (rationalConjugate_rationalExtend F K G σ g)
      rw [hfix, hX] at he
      exact (ofAdd_mk_eq_iff_sub_mem (B := (W s).toAddSubgroup) ⟨_, hX'⟩ X).1 he.symm
    obtain ⟨Y, hY⟩ := exists_baseChange_sub_mem_of_conjugate_sub_mem_unramified G (W s) X hconj
    have hYr : d Y ∈ W r := by
      have h1 := (W r).add_mem (hWs hY) X.2
      rwa [sub_add_cancel] at h1
    refine ⟨⟨Y, (hW r Y).1 hYr⟩, ?_⟩
    rw [hX]
    apply Eq.symm
    exact (ofAdd_mk_eq_iff_sub_mem (B := (W s).toAddSubgroup) ⟨d Y, hYr⟩ X).2 hY
  -- Every extended class is a value on an extended point.
  have hsurjDesc (Y : (P.moyPrasadLie hG hP h x r).toAddSubgroup) :
      ∃ g : P.minimalCongruentMoyPrasad h x r, φK ⟨f g, hfJ r g g.2⟩ =
        Multiplicative.ofAdd (QuotientAddGroup.mk ⟨d Y, hdW r Y Y.2⟩) := by
    obtain ⟨gK, hgK⟩ := hsurj (Multiplicative.ofAdd (QuotientAddGroup.mk ⟨d Y, hdW r Y Y.2⟩))
    have hcoset (σ : K ≃ₐ[F] K) :
        (gK : rationalPoints (baseChanged F K G))⁻¹ * rationalConjugate F K G σ gK ∈ J s := by
      obtain ⟨hg', hX', he⟩ := hgal σ gK ⟨d Y, hdW r Y Y.2⟩ hgK
      have he' : φK ⟨_, hg'⟩ = φK gK := by
        rw [he, hgK]
        exact congrArg (fun Z : (W r).toAddSubgroup => Multiplicative.ofAdd
          (QuotientAddGroup.mk Z : _ ⧸ (W s).toAddSubgroup.addSubgroupOf (W r).toAddSubgroup))
          (Subtype.ext (genericLieGaloisConjugate_baseChangeMap G σ Y))
      have hk : gK⁻¹ * ⟨_, hg'⟩ ∈ φK.ker := by
        rw [MonoidHom.mem_ker, φK.map_mul, φK.map_inv, he', inv_mul_cancel]
      rw [hker, Subgroup.mem_subgroupOf] at hk
      exact hk
    let Ms := P.moyPrasadModel hG hP h x s
    have hMs : Ms.baseChangeUnramified.integralPoints = J s :=
      P.moyPrasadModel_unramifiedIntegralPoints hG hP h x s
    have hconn : ConnectedSpace
        ((GroupScheme.baseChange (Spec.algebraMap 𝒪[F] 𝓀[F])).obj Ms.group).X.left := by
      change ConnectedSpace Ms.specialFibre.X.left
      exact Ms.hasConnectedSpecialFibre_of_geometricallyConnected
        (Ms.hasGeometricallyConnectedSpecialFibre_of_geometricallyConnected
          (P.moyPrasadModel_hasGeometricallyConnectedFibres hG hP h x s))
    obtain ⟨k, hk, g₀, hg₀⟩ := Ms.hasRationalCosetRepresentatives_baseChangeUnramified
      (P.moyPrasadModel_isSmooth hG hP h x s) hconn gK (by rw [hMs]; exact hcoset)
    have hks : k ∈ J s := hMs ▸ hk
    have hkr : k ∈ J r := BruhatTits.IntegralModels.minimalCongruentMoyPrasad_antitone
      L.buildingData L.centralizer_isTorus (L.e x) hrs hks
    have hg₀r : f g₀ ∈ J r := by
      change rationalExtend F K G g₀ ∈ J r
      rw [hg₀]
      exact (J r).mul_mem gK.2 hkr
    have hg₀mem : g₀ ∈ P.minimalCongruentMoyPrasad h x r := (hJ r g₀).1 hg₀r
    refine ⟨⟨g₀, hg₀mem⟩, ?_⟩
    have he : (⟨f g₀, hfJ r g₀ hg₀mem⟩ : J r) = gK * ⟨k, hkr⟩ := Subtype.ext hg₀
    have hk1 : φK ⟨k, hkr⟩ = 1 := by
      have hmem : (⟨k, hkr⟩ : J r) ∈ φK.ker := by
        rw [hker, Subgroup.mem_subgroupOf]
        exact hks
      exact hmem
    rw [he, φK.map_mul, hgK, hk1, mul_one]
  obtain ⟨φ, hφ⟩ := exists_commutes_of_lift (fun g hg => hfJ r g hg) (fun X hX => hdW r X hX)
    hB φK hlift
  exact ⟨φ, surjective_of_commutes (fun g hg => hfJ r g hg) (fun X hX => hdW r X hX) hB hφ
      hsurjDesc,
    ker_eq_of_commutes (fun g hg => hfJ r g hg) (fun X hX => hdW r X hX) hB hfs hφ hker, hφ⟩

/-! ### Alternatives (1) and (2): the equivariant family at the chosen lift -/

/-- The six inputs of `moyPrasadEquivariantFamily`, from their published proofs. -/
private theorem equivariantFamily :
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
      (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)
      (r s : ℝ≥0), 0 < r → r ≤ s →
      ((HasWeaklyInducedMaximallySplitTorus F G ∧ s ≤ 2 * r) ∨ MoyPrasadCongruenceRange r s) →
      ∃ φ : ∀ x : P.Apartment, P.BaseMoyPrasadHom hG hP h x r s,
        (∀ x : P.Apartment,
          Function.Surjective (φ x) ∧
          (φ x).ker = (P.minimalCongruentMoyPrasad h x s).subgroupOf
            (P.minimalCongruentMoyPrasad h x r) ∧
          P.HasUnramifiedMoyPrasadComparison hG hP h x (t := P.unramifiedApartmentLift.1)
            P.unramifiedApartmentLift.2 (r := r) (s := s) (φ x)) ∧
        ∀ (θ : G ≅ G) (x x' : P.Apartment), P.AutomorphismMapsPoint θ x x' →
          P.MoyPrasadEquivariantAt hG hP h θ x x' r s (φ x) (φ x') := by
  have hProduct := moyPrasadProductExistence.{u} unramifiedMoyPrasadOrderedFactors
    unramifiedMoyPrasadRestrictionAssembly unramifiedMoyPrasadLieGrading
    unramifiedMoyPrasadRootComparison
  exact moyPrasadEquivariantFamily.{u} moyPrasadCongruenceExistence
    moyPrasadCongruenceEquivariance hProduct.1
    (hProduct.2 moyPrasadUnramifiedLiftTransport unramifiedMoyPrasadProductEquivariance
      unramifiedMoyPrasadProductGalois)
    moyPrasadProductEquivariance.2.2 moyPrasadUnramifiedLiftTransport

/-- In alternatives (1) and (2), the equivariant family gives a surjection with the depth-`s`
kernel and a comparison at the chosen lift. -/
private theorem exists_comparison {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s)
    (hcase : (HasWeaklyInducedMaximallySplitTorus F G ∧ s ≤ 2 * r) ∨
      MoyPrasadCongruenceRange r s) :
    ∃ φ : P.BaseMoyPrasadHom hG hP h x r s,
      Function.Surjective φ ∧
      φ.ker = (P.minimalCongruentMoyPrasad h x s).subgroupOf (P.minimalCongruentMoyPrasad h x r) ∧
      P.HasUnramifiedMoyPrasadComparison hG hP h x (t := P.unramifiedApartmentLift.1)
        P.unramifiedApartmentLift.2 (r := r) (s := s) φ := by
  obtain ⟨φ, hφ, -⟩ := equivariantFamily F G P hG hP h r s hr hrs hcase
  exact ⟨φ x, hφ x⟩

set_option maxHeartbeats 3000000 in
/-- The conclusion of the statement from a surjection with the depth-`s` kernel and a
comparison at the chosen lift. -/
private theorem isomorphism_of_comparison {r s : ℝ≥0} (φ : P.BaseMoyPrasadHom hG hP h x r s)
    (hsurj : Function.Surjective φ)
    (hker : φ.ker = (P.minimalCongruentMoyPrasad h x s).subgroupOf
      (P.minimalCongruentMoyPrasad h x r))
    (C : P.UnramifiedMoyPrasadComparison hG hP h x (t := P.unramifiedApartmentLift.1)
      P.unramifiedApartmentLift.2 (r := r) (s := s) φ) :
    let GK : ℝ≥0 → Subgroup (rationalPoints (baseChanged F (inertiaFixedField F) G)) :=
      fun t => P.unramifiedApartmentLift.2.buildingData.minimalCongruentMoyPrasad
        P.unramifiedApartmentLift.2.centralizer_isTorus (P.unramifiedApartmentLift.2.e x) t
    let gK : ℝ≥0 → AddSubgroup (GenericLie (fixedFieldIntegers F)
        (baseChanged F (inertiaFixedField F) G)) :=
      fun t => (P.moyPrasadModel hG hP h x t).baseChangeUnramified.lieLattice.toAddSubgroup
    let gF : ℝ≥0 → AddSubgroup (GenericLie ↥𝒪[F] G) :=
      fun t => (P.moyPrasadLie hG hP h x t).toAddSubgroup
    (∀ (t : ℝ≥0), ∀ g ∈ P.minimalCongruentMoyPrasad h x t,
      rationalExtend F (inertiaFixedField F) G g ∈ GK t) ∧
    (∀ (t : ℝ≥0), ∀ X ∈ gF t,
      GenericLie.baseChangeMap ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) G X ∈
        gK t) ∧
    ∃ (φK : GK r →* Multiplicative (gK r ⧸ (gK s).addSubgroupOf (gK r)))
      (φ : P.minimalCongruentMoyPrasad h x r →* Multiplicative (gF r ⧸ (gF s).addSubgroupOf (gF r))),
      Function.Surjective φK ∧ φK.ker = (GK s).subgroupOf (GK r) ∧
      Function.Surjective φ ∧
      φ.ker = (P.minimalCongruentMoyPrasad h x s).subgroupOf (P.minimalCongruentMoyPrasad h x r) ∧
      ∀ (g : P.minimalCongruentMoyPrasad h x r) (g' : GK r),
        (g' : rationalPoints (baseChanged F (inertiaFixedField F) G)) =
          rationalExtend F (inertiaFixedField F) G g →
        ∀ (X : gF r) (Y : gK r),
          (Y : GenericLie (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)) =
            GenericLie.baseChangeMap ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) G X →
          φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
            φK g' = Multiplicative.ofAdd (QuotientAddGroup.mk Y) := by
  intro GK gK gF
  refine unramifiedIsomorphism_of_parts
    (V := fun t => (P.unramifiedApartmentLift.2.buildingData.moyPrasadDepthLie
      P.unramifiedApartmentLift.2.centralizer_isTorus (P.unramifiedApartmentLift.2.e x) t).toAddSubgroup)
    ?_ ?_ ?_ C.hom φ ?_ ?_ hsurj hker ?_
  · exact fun t => congrArg Submodule.toAddSubgroup (C.lieLattices_eq t)
  · exact fun t g hg => (P.rationalExtend_mem_moyPrasad_inLift_iff hG hP h x
      moyPrasadUnramifiedLiftTransport P.unramifiedApartmentLift.2 t g).2 hg
  · exact fun t X hX =>
      ((P.moyPrasadModel hG hP h x t).baseChangeMap_mem_lieLattice_baseChangeUnramified_iff X).2 hX
  · exact C.isQuotientHom.1
  · exact C.isQuotientHom.2
  · exact C.isCompatible.2.2

set_option maxHeartbeats 3000000 in
/-- The conclusion of the statement in alternatives (1) and (2), from the equivariant family. -/
private theorem isomorphism_of_family {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s)
    (hcase : (HasWeaklyInducedMaximallySplitTorus F G ∧ s ≤ 2 * r) ∨
      MoyPrasadCongruenceRange r s) :
    let GK : ℝ≥0 → Subgroup (rationalPoints (baseChanged F (inertiaFixedField F) G)) :=
      fun t => P.unramifiedApartmentLift.2.buildingData.minimalCongruentMoyPrasad
        P.unramifiedApartmentLift.2.centralizer_isTorus (P.unramifiedApartmentLift.2.e x) t
    let gK : ℝ≥0 → AddSubgroup (GenericLie (fixedFieldIntegers F)
        (baseChanged F (inertiaFixedField F) G)) :=
      fun t => (P.moyPrasadModel hG hP h x t).baseChangeUnramified.lieLattice.toAddSubgroup
    let gF : ℝ≥0 → AddSubgroup (GenericLie ↥𝒪[F] G) :=
      fun t => (P.moyPrasadLie hG hP h x t).toAddSubgroup
    (∀ (t : ℝ≥0), ∀ g ∈ P.minimalCongruentMoyPrasad h x t,
      rationalExtend F (inertiaFixedField F) G g ∈ GK t) ∧
    (∀ (t : ℝ≥0), ∀ X ∈ gF t,
      GenericLie.baseChangeMap ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) G X ∈
        gK t) ∧
    ∃ (φK : GK r →* Multiplicative (gK r ⧸ (gK s).addSubgroupOf (gK r)))
      (φ : P.minimalCongruentMoyPrasad h x r →* Multiplicative (gF r ⧸ (gF s).addSubgroupOf (gF r))),
      Function.Surjective φK ∧ φK.ker = (GK s).subgroupOf (GK r) ∧
      Function.Surjective φ ∧
      φ.ker = (P.minimalCongruentMoyPrasad h x s).subgroupOf (P.minimalCongruentMoyPrasad h x r) ∧
      ∀ (g : P.minimalCongruentMoyPrasad h x r) (g' : GK r),
        (g' : rationalPoints (baseChanged F (inertiaFixedField F) G)) =
          rationalExtend F (inertiaFixedField F) G g →
        ∀ (X : gF r) (Y : gK r),
          (Y : GenericLie (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)) =
            GenericLie.baseChangeMap ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) G X →
          φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
            φK g' = Multiplicative.ofAdd (QuotientAddGroup.mk Y) := by
  obtain ⟨φ, hsurj, hker, ⟨C⟩⟩ := exists_comparison P hG hP h x hr hrs hcase
  exact isomorphism_of_comparison P hG hP h x φ hsurj hker C

set_option maxHeartbeats 3000000 in
/-- The conclusion of the statement in alternative (3), from the assembled comparison over `K`
and its descent to `F`. -/
private theorem isomorphism_of_assembly {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s)
    (hs2 : s ≤ 2 * r) (hs1 : 2 * r ≤ r + 1) :
    let GK : ℝ≥0 → Subgroup (rationalPoints (baseChanged F (inertiaFixedField F) G)) :=
      fun t => P.unramifiedApartmentLift.2.buildingData.minimalCongruentMoyPrasad
        P.unramifiedApartmentLift.2.centralizer_isTorus (P.unramifiedApartmentLift.2.e x) t
    let gK : ℝ≥0 → AddSubgroup (GenericLie (fixedFieldIntegers F)
        (baseChanged F (inertiaFixedField F) G)) :=
      fun t => (P.moyPrasadModel hG hP h x t).baseChangeUnramified.lieLattice.toAddSubgroup
    let gF : ℝ≥0 → AddSubgroup (GenericLie ↥𝒪[F] G) :=
      fun t => (P.moyPrasadLie hG hP h x t).toAddSubgroup
    (∀ (t : ℝ≥0), ∀ g ∈ P.minimalCongruentMoyPrasad h x t,
      rationalExtend F (inertiaFixedField F) G g ∈ GK t) ∧
    (∀ (t : ℝ≥0), ∀ X ∈ gF t,
      GenericLie.baseChangeMap ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) G X ∈
        gK t) ∧
    ∃ (φK : GK r →* Multiplicative (gK r ⧸ (gK s).addSubgroupOf (gK r)))
      (φ : P.minimalCongruentMoyPrasad h x r →* Multiplicative (gF r ⧸ (gF s).addSubgroupOf (gF r))),
      Function.Surjective φK ∧ φK.ker = (GK s).subgroupOf (GK r) ∧
      Function.Surjective φ ∧
      φ.ker = (P.minimalCongruentMoyPrasad h x s).subgroupOf (P.minimalCongruentMoyPrasad h x r) ∧
      ∀ (g : P.minimalCongruentMoyPrasad h x r) (g' : GK r),
        (g' : rationalPoints (baseChanged F (inertiaFixedField F) G)) =
          rationalExtend F (inertiaFixedField F) G g →
        ∀ (X : gF r) (Y : gK r),
          (Y : GenericLie (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)) =
            GenericLie.baseChangeMap ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) G X →
          φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
            φK g' = Multiplicative.ofAdd (QuotientAddGroup.mk Y) := by
  intro GK gK gF
  have hfJ (t : ℝ≥0) (g : rationalPoints G) (hg : g ∈ P.minimalCongruentMoyPrasad h x t) :
      rationalExtend F (inertiaFixedField F) G g ∈ GK t :=
    (P.rationalExtend_mem_moyPrasad_inLift_iff hG hP h x moyPrasadUnramifiedLiftTransport
      P.unramifiedApartmentLift.2 t g).2 hg
  have hdW (t : ℝ≥0) (X : GenericLie ↥𝒪[F] G) (hX : X ∈ gF t) :
      GenericLie.baseChangeMap ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) G X ∈ gK t :=
    ((P.moyPrasadModel hG hP h x t).baseChangeMap_mem_lieLattice_baseChangeUnramified_iff X).2 hX
  obtain ⟨φK, hKsurj, hKker, hgal⟩ := exists_assembled_unramified P hG hP h x
    unramifiedMoyPrasadOrderedFactors unramifiedMoyPrasadLieGrading unramifiedRootBlockGalois
    unramifiedCentralizerTorusGalois unramifiedMoyPrasadAssemblyStatement hr hrs hs2
    (hs2.trans hs1)
  obtain ⟨φ, hsurj, hker, hcomm⟩ :=
    exists_base_of_galoisCompatible P hG hP h x hrs φK hKsurj hKker hgal
  exact unramifiedIsomorphism_of_parts (V := gK) (fun _ => rfl) hfJ hdW φK φ hKsurj hKker
    hsurj hker hcomm

end LocalField

set_option maxHeartbeats 12000000 in
/-- **KP Theorem 13.5.1 (1) with its compatibility with `F^ur`** for the constructed groups
`P_{x,r}` and lattices `𝔤_{x,r}`. In alternatives (1) and (2) the comparison and its upstairs
counterpart come from `moyPrasadEquivariantFamily` at the chosen apartment lift. In
alternative (3) the upstairs comparison is assembled from the torus and root-block comparisons
and descends to `F`. -/
theorem minimalCongruentMoyPrasadUnramifiedIsomorphism :
    MinimalCongruentMoyPrasadUnramifiedIsomorphismStatement.{u} := by
  intro F _ _ _ _ G _ P hG hP h x r s hr hrs halt
  rcases halt with hWeak | hRange | ⟨hs2, hs1⟩
  · exact isomorphism_of_family P hG hP h x hr hrs (Or.inl hWeak)
  · exact isomorphism_of_family P hG hP h x hr hrs (Or.inr hRange)
  · exact isomorphism_of_assembly P hG hP h x hr hrs hs2 hs1

end Langlands.Geometry.Building
