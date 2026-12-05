import Langlands.Geometry.Building.KPMinimalCongruentCentralizerUnramifiedCases
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadIsomorphism
import Langlands.Geometry.Building.MoyPrasadQuotientDescent
import Langlands.Geometry.Building.UnramifiedLieCosetDescent
import Langlands.Geometry.Building.RootBuildingGaloisFieldExtension
import Langlands.GroupScheme.IntegralModel.LieLatticeDescentStatement
import Langlands.GroupScheme.UnramifiedIntegralCosetDescentRational
import Langlands.BruhatTits.IntegralModels.UnramifiedSpecialFibreKernel
import Langlands.BruhatTits.IntegralModels.MinimalCongruentCell

/-! # The centralizer Moy–Prasad isomorphism by Galois descent from `F^ur`

Let `P` be a parahoric building datum of `G` over a nonarchimedean local field `F`, `Z = Z_G(S)`
the centralizer of its maximal split torus and `K` the maximal unramified extension of `F`. The
proof of KP Theorem 13.5.1 (printed pp. 475–476) descends the isomorphism of filtration
quotients by taking fixed points. This module applies the same argument to the centralizer
quotients, starting from a `Gal(K/F)`-equivariant isomorphism
`Z(K)_{x₀,r} / Z(K)_{x₀,s} ≅ 𝔷(K)_r / 𝔷(K)_s`. On the group side a rational coset
representative comes from the smooth model form of KP Lemma 8.1.4. On the Lie side the
representative comes from additive coset descent.

* `IntegralModel.baseChangeUnramified_lieLattice_le_of_unramified`: the Lie lattices over the
  integers of `K` of smooth models over `𝒪[F]` are ordered like their integral points over the
  integers of `K`;
* `IntegralModel.baseChangeMap_mem_baseChangeUnramified_lieLattice_iff_of_descent`: given
  `IntegralModel.LieLatticeDescentStatement`, `Lie(𝒢)` is the inverse image of `Lie(𝒢_{𝒪_K})`
  under `Lie(G) → Lie(G_K)`;
* `ParahoricBuildingData.centralizerModelLie_eq_comap`: hence `𝔷_t` is the inverse image of
  `𝔷(K)_t`, as `Z(F)_t` is the inverse image of `Z(K)_{x₀,t}` by definition;
* `minimalCongruentCentralizerIsomorphism_of_unramified`: the equivariant statement over `K`,
  `MinimalCongruentCentralizerUnramifiedIsomorphismStatement`, together with
  `IntegralModel.LieLatticeDescentStatement`, implies `MinimalCongruentCentralizerIsomorphismStatement`.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands

section Models

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]

private local instance : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

private local instance : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

private local instance : IsAffineHom (baseChanged F (inertiaFixedField F) G).X.hom := by
  change IsAffineHom
    (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F (inertiaFixedField F)))
  infer_instance

namespace GroupScheme.IntegralModel

/-- **A consequence of KP Corollary 2.10.10 for Lie lattices over `𝒪_K`.** If `M` is a smooth
model of `G` over `𝒪[F]` whose integral points over the integers of `K = F^ur` lie in those of
`N`, then the Lie lattice of the base change of `M` to the integers of `K` lies in that of `N`. -/
theorem baseChangeUnramified_lieLattice_le_of_unramified {M N : IntegralModel ↥𝒪[F] F G}
    (hM : M.IsSmooth)
    (h : M.baseChangeUnramified.integralPoints ≤ N.baseChangeUnramified.integralPoints) :
    M.baseChangeUnramified.lieLattice ≤ N.baseChangeUnramified.lieLattice := by
  obtain ⟨φ⟩ := unramifiedSmoothHomExtension F G G (𝟙 G) M N hM (fun g hg => by
    rw [CategoryTheory.Functor.map_id]
    have hid : rationalPoints.map (𝟙 (baseChanged F (inertiaFixedField F) G)) g = g := by
      simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
    rw [hid]
    exact h hg)
  exact φ.baseChangeUnramifiedId.lieLattice_le_of_id

/-- Unramified descent of Lie lattices from `LieLatticeDescentStatement`: for a model `𝒢` of
`G` over `𝒪[F]` and `X ∈ Lie(G)`, the base change of `X` lies in the Lie lattice of the base
change of `𝒢` to the integers of `K = F^ur` if and only if `X ∈ Lie(𝒢)`. -/
theorem baseChangeMap_mem_baseChangeUnramified_lieLattice_iff_of_descent
    (hL : LieLatticeDescentStatement.{u}) (M : IntegralModel ↥𝒪[F] F G)
    (X : GenericLie ↥𝒪[F] G) :
    GenericLie.baseChangeMap ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) G X ∈
        M.baseChangeUnramified.lieLattice ↔ X ∈ M.lieLattice :=
  ⟨hL ↥𝒪[F] F G M (fixedFieldIntegers F) (inertiaFixedField F)
      (fun x => (unramifiedIntegerRange_intersection x).mp) X,
    M.baseChangeMap_mem_lieLattice (fixedFieldIntegers F) (inertiaFixedField F)⟩

end GroupScheme.IntegralModel

end Models

namespace Geometry.Building

/-- **Descent of a quotient isomorphism.** Use `hasMoyPrasadQuotientIso_comap_of_fixedRepresentatives`
with `Q = g₁ / g₂` and `q` the quotient map. A surjective `φ : H₁ → g₁ / g₂` with kernel `H₂`
that commutes with `act` and `actV` induces `i⁻¹(H₁) / i⁻¹(H₂) ≅ κ⁻¹(g₁) / κ⁻¹(g₂)` when every
fixed class has a representative in the image of `i`, respectively `κ`. -/
theorem hasMoyPrasadQuotientIso_comap_of_fixedQuotientRepresentatives
    {Γ G G' V V' : Type*} [Group G] [Group G'] [AddCommGroup V] [AddCommGroup V']
    {H₁ H₂ : Subgroup G} {g₁ g₂ : AddSubgroup V}
    (act : Γ → G → G) (actV : Γ → V → V)
    (φ : H₁ →* Multiplicative (g₁ ⧸ g₂.addSubgroupOf g₁)) (hφ : Function.Surjective φ)
    (hker : φ.ker = H₂.subgroupOf H₁)
    (hequiv : ∀ (σ : Γ) (g : H₁) (X : g₁),
      φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
      ∃ (hg : act σ g ∈ H₁) (hX : actV σ X ∈ g₁),
        φ ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩))
    (i : G' →* G) (κ : V' →+ V)
    (hi : ∀ σ x, act σ (i x) = i x) (hκ : ∀ σ X, actV σ (κ X) = κ X)
    (hH : H₂ ≤ H₁) (hg : g₂ ≤ g₁)
    (hP : ∀ g ∈ H₁, (∀ σ, g⁻¹ * act σ g ∈ H₂) → ∃ h ∈ H₂, g * h ∈ i.range)
    (hL : ∀ X ∈ g₁, (∀ σ, actV σ X - X ∈ g₂) → ∃ Y ∈ g₂, X + Y ∈ κ.range) :
    HasMoyPrasadQuotientIso (H₁.comap i) (H₂.comap i) (g₁.comap κ) (g₂.comap κ) :=
  hasMoyPrasadQuotientIso_comap_of_fixedRepresentatives hH hg act actV i κ hi hκ φ hφ hker
    (QuotientAddGroup.mk' _) (QuotientAddGroup.mk'_surjective _)
    (fun X => by
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_addSubgroupOf])
    hequiv hP hL

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] (P : ParahoricBuildingData G)

attribute [local instance] ParahoricBuildingData.centralizerAffineHom

/-- The centralizer `Z = Z_G(S)` is locally of finite type over `F`: it is a closed subgroup of
the smooth group `G`. -/
theorem centralizer_locallyOfFiniteType : LocallyOfFiniteType P.centralizer.Z.X.hom := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  have : IsClosedImmersion P.centralizer.j.hom.hom.left := P.centralizer.isClosedSubgroup
  rw [← P.centralizer.j.hom.hom.w]
  infer_instance

/-- `Z(F)_t` is the inverse image of `Z(K)_{x₀,t}` under `Z(F) → Z(K)`; this is the definition
of `minimalCongruentCentralizerPoints`. -/
theorem minimalCongruentCentralizerPoints_eq_comap (t : ℝ≥0) :
    P.minimalCongruentCentralizerPoints t =
      (P.unramifiedCentralizerMoyPrasad t).comap
        (rationalExtend F (inertiaFixedField F) P.centralizer.Z) :=
  rfl

set_option maxHeartbeats 400000 in
/-- `Z(K)_{x₀,s} ⊆ Z(K)_{x₀,r}` for `r ≤ s`: the Moy–Prasad groups of `Z_K` at `x₀` with the
minimal congruent torus filtration decrease (`minimalCongruentMoyPrasad_antitone`). -/
theorem unramifiedCentralizerMoyPrasad_antitone {r s : ℝ≥0} (hrs : r ≤ s) :
    P.unramifiedCentralizerMoyPrasad s ≤ P.unramifiedCentralizerMoyPrasad r :=
  BruhatTits.IntegralModels.minimalCongruentMoyPrasad_antitone
    P.centralizerUnramifiedApartmentLift.2.buildingData
    P.centralizerUnramifiedApartmentLift.2.centralizer_isTorus
    (P.centralizerUnramifiedApartmentLift.2.e P.centralizerBuildingPoint) hrs

section Unramified

variable (hZ : CentralizerModelStatement.{u})

/-- Given unramified descent of Lie lattices, `𝔷_t = Lie(𝒵_t)` is the inverse image of
`𝔷(K)_t = Lie(𝒵_t ⊗ 𝒪_K)` under the base change map `Lie(Z) → Lie(Z_K)`. -/
theorem centralizerModelLie_eq_comap (hL : IntegralModel.LieLatticeDescentStatement.{u})
    (t : ℝ≥0) :
    (P.centralizerModelLie hZ t).toAddSubgroup =
      (P.unramifiedCentralizerLie hZ t).comap
        (GenericLie.baseChangeMap ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F)
          P.centralizer.Z) := by
  ext X
  exact (IntegralModel.baseChangeMap_mem_baseChangeUnramified_lieLattice_iff_of_descent hL
    (P.centralizerModel hZ t) X).symm

set_option maxHeartbeats 600000 in
/-- `𝔷(K)_s ⊆ 𝔷(K)_r` for `r ≤ s`: by `baseChangeUnramified_lieLattice_le_of_unramified`,
since the integral points of the smooth models `𝒵_t` over the integers of `K` decrease. -/
theorem unramifiedCentralizerLie_antitone {r s : ℝ≥0} (hrs : r ≤ s) :
    P.unramifiedCentralizerLie hZ s ≤ P.unramifiedCentralizerLie hZ r := by
  have hPoints (t : ℝ≥0) : (P.centralizerModel hZ t).baseChangeUnramified.integralPoints =
      P.unramifiedCentralizerMoyPrasad t := P.centralizerModel_unramifiedIntegralPoints hZ t
  have h : (P.centralizerModel hZ s).baseChangeUnramified.lieLattice ≤
      (P.centralizerModel hZ r).baseChangeUnramified.lieLattice := by
    apply IntegralModel.baseChangeUnramified_lieLattice_le_of_unramified
      (P.centralizerModel_isSmooth hZ s)
    rw [hPoints s, hPoints r]
    exact P.unramifiedCentralizerMoyPrasad_antitone hrs
  exact fun X hX => (Submodule.mem_toAddSubgroup _).mpr (h ((Submodule.mem_toAddSubgroup _).mp hX))

/-- The special fibre of `𝒵_t` over the residue field of `F` is connected, since `𝒵_t` has
geometrically connected fibres. -/
theorem centralizerModel_connectedSpace_specialFibre (t : ℝ≥0) :
    ConnectedSpace ((GroupScheme.baseChange (Spec.algebraMap 𝒪[F] 𝓀[F])).obj
      (P.centralizerModel hZ t).group).X.left := by
  have h := (P.centralizerModel hZ t).hasConnectedSpecialFibre_of_geometricallyConnected
    ((P.centralizerModel hZ t).hasGeometricallyConnectedSpecialFibre_of_geometricallyConnected
      (hZ F G P t).choose_spec.2.1)
  have he : Spec.algebraMap 𝒪[F] 𝓀[F] = IntegralModel.residueBaseMap 𝒪[F] := by
    simp only [Spec.algebraMap, IntegralModel.residueBaseMap,
      IsLocalRing.ResidueField.algebraMap_eq]
  rw [he]
  exact h

set_option maxHeartbeats 600000 in
include hZ in
/-- **Rational coset representatives for `Z(K)_{x₀,s}` from KP Lemma 8.1.4.** If `g ∈ Z(K)`
satisfies `g⁻¹ σ(g) ∈ Z(K)_{x₀,s}` for every `σ ∈ Aut(K/F)`, then `g h` is in the image of
`Z(F) → Z(K)` for some `h ∈ Z(K)_{x₀,s}`. -/
theorem exists_mem_unramifiedCentralizerMoyPrasad_mul_mem_range (s : ℝ≥0)
    (g : rationalPoints (baseChanged F (inertiaFixedField F) P.centralizer.Z))
    (hg : ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F,
      g⁻¹ * rationalConjugate F (inertiaFixedField F) P.centralizer.Z σ g ∈
        P.unramifiedCentralizerMoyPrasad s) :
    ∃ h ∈ P.unramifiedCentralizerMoyPrasad s,
      g * h ∈ (rationalExtend F (inertiaFixedField F) P.centralizer.Z).range := by
  have hPoints (t : ℝ≥0) : (P.centralizerModel hZ t).baseChangeUnramified.integralPoints =
      P.unramifiedCentralizerMoyPrasad t := P.centralizerModel_unramifiedIntegralPoints hZ t
  have : LocallyOfFiniteType P.centralizer.Z.X.hom := P.centralizer_locallyOfFiniteType
  have h := IntegralModel.exists_mem_baseChangeUnramified_integralPoints_mul_mem_range
    (P.centralizerModel hZ s) (P.centralizerModel_isSmooth hZ s)
    (P.centralizerModel_connectedSpace_specialFibre hZ s) g (fun σ => by
      rw [hPoints s]
      exact hg σ)
  rw [hPoints s] at h
  exact h

/-- Fixed classes of `𝔷(K)_r / 𝔷(K)_s` contain base changes of elements of `Lie(Z)`: if
`σ(X) - X ∈ 𝔷(K)_s` for every `σ ∈ Aut(K/F)`, then `X + Y` lies in the image of
`Lie(Z) → Lie(Z_K)` for some `Y ∈ 𝔷(K)_s`. -/
theorem exists_mem_unramifiedCentralizerLie_add_mem_range (s : ℝ≥0)
    (X : GenericLie (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) P.centralizer.Z))
    (hX : ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F,
      unramifiedGenericLieConjugate F P.centralizer.Z σ X - X ∈ P.unramifiedCentralizerLie hZ s) :
    ∃ Y ∈ P.unramifiedCentralizerLie hZ s,
      X + Y ∈ (GenericLie.baseChangeMap ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F)
        P.centralizer.Z).range := by
  have : LocallyOfFiniteType P.centralizer.Z.X.hom := P.centralizer_locallyOfFiniteType
  refine Exists.elim
    (IntegralModel.exists_mem_baseChangeUnramified_lieLattice_add_eq_baseChangeMap
      (P.centralizerModel hZ s) X (fun σ => (Submodule.mem_toAddSubgroup _).mp (hX σ))) ?_
  intro Y hY
  exact ⟨Y, (Submodule.mem_toAddSubgroup _).mpr hY.1,
    Exists.elim hY.2 fun W hW => AddMonoidHom.mem_range.mpr ⟨W, hW⟩⟩

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- `MinimalCongruentCentralizerUnramifiedIsomorphismStatement` for `P`, `r` and `s`, with its
`let`-bound data named: a surjective homomorphism `φ : Z(K)_{x₀,r} → 𝔷(K)_r / 𝔷(K)_s` with
kernel `Z(K)_{x₀,s}` commuting with every `σ ∈ Aut(K/F)`. -/
theorem exists_unramifiedCentralizerQuotientHom
    (hK : MinimalCongruentCentralizerUnramifiedIsomorphismStatement.{u}) {r s : ℝ≥0}
    (hr : 0 < r) (hrs : r ≤ s) (halt : MoyPrasadAlternative F G r s) :
    ∃ φ : P.unramifiedCentralizerMoyPrasad r →*
        Multiplicative (P.unramifiedCentralizerLie hZ r ⧸
          (P.unramifiedCentralizerLie hZ s).addSubgroupOf (P.unramifiedCentralizerLie hZ r)),
      Function.Surjective φ ∧
      φ.ker = (P.unramifiedCentralizerMoyPrasad s).subgroupOf
        (P.unramifiedCentralizerMoyPrasad r) ∧
      ∀ (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
        (g : P.unramifiedCentralizerMoyPrasad r) (X : P.unramifiedCentralizerLie hZ r),
        φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
        ∃ (hg : rationalConjugate F (inertiaFixedField F) P.centralizer.Z σ g ∈
            P.unramifiedCentralizerMoyPrasad r)
          (hX : unramifiedGenericLieConjugate F P.centralizer.Z σ X ∈
            P.unramifiedCentralizerLie hZ r),
          φ ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩) := by
  have h := hK F G P hZ r s hr hrs halt
  extract_lets ZK zK conjLie at h
  have eZ : ZK = P.unramifiedCentralizerMoyPrasad := rfl
  have ez : zK = P.unramifiedCentralizerLie hZ := rfl
  have ec : conjLie = fun σ X => unramifiedGenericLieConjugate F P.centralizer.Z σ X := rfl
  clear_value ZK conjLie
  -- restate `h` with the local definitions as free variables, so that `zK` can be generalized
  have h' : ∃ φ : ZK r →* Multiplicative (zK r ⧸ (zK s).addSubgroupOf (zK r)),
      Function.Surjective φ ∧ φ.ker = (ZK s).subgroupOf (ZK r) ∧
      ∀ (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F) (g : ZK r) (X : zK r),
        φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
        ∃ (hg : rationalConjugate F (inertiaFixedField F) P.centralizer.Z σ g ∈ ZK r)
          (hX : conjLie σ X ∈ zK r),
          φ ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩) := h
  clear h
  clear_value zK
  subst eZ ez ec
  with_reducible exact h'

end Unramified

end ParahoricBuildingData

attribute [local instance] ParahoricBuildingData.centralizerAffineHom

/-- The Galois-equivariant centralizer isomorphism over the maximal unramified extension descends
to the base field given descent of Lie lattices. -/
def MinimalCongruentCentralizerDescentStatement : Prop :=
  MinimalCongruentCentralizerUnramifiedIsomorphismStatement.{u} →
    IntegralModel.LieLatticeDescentStatement.{u} →
      MinimalCongruentCentralizerIsomorphismStatement.{u}

/-- **The centralizer component of KP Theorem 13.5.1 (1) by Galois descent.** The
`Aut(K/F)`-equivariant isomorphism `Z(K)_{x₀,r} / Z(K)_{x₀,s} ≅ 𝔷(K)_r / 𝔷(K)_s` over the
maximal unramified extension, together with unramified descent of Lie lattices, gives
`Z(F)_r / Z(F)_s ≅ 𝔷_r / 𝔷_s`. -/
theorem minimalCongruentCentralizerIsomorphism_of_unramified
    (hK : MinimalCongruentCentralizerUnramifiedIsomorphismStatement.{u})
    (hL : IntegralModel.LieLatticeDescentStatement.{u}) :
    MinimalCongruentCentralizerIsomorphismStatement.{u} := by
  intro F _ _ _ _ G _ P hZ r s hr hrs halt
  rw [P.minimalCongruentCentralizerPoints_eq_comap r]
  rw [P.minimalCongruentCentralizerPoints_eq_comap s]
  rw [P.centralizerModelLie_eq_comap hZ hL r]
  rw [P.centralizerModelLie_eq_comap hZ hL s]
  refine Exists.elim (P.exists_unramifiedCentralizerQuotientHom hZ hK hr hrs halt) ?_
  intro φ hφ
  exact hasMoyPrasadQuotientIso_comap_of_fixedQuotientRepresentatives
    (fun σ g => rationalConjugate F (inertiaFixedField F) P.centralizer.Z σ g)
    (fun σ X => unramifiedGenericLieConjugate F P.centralizer.Z σ X)
    φ hφ.1 hφ.2.1 hφ.2.2
    (rationalExtend F (inertiaFixedField F) P.centralizer.Z)
    (GenericLie.baseChangeMap ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F)
      P.centralizer.Z)
    (fun σ x => rationalConjugate_rationalExtend F (inertiaFixedField F) P.centralizer.Z σ x)
    (fun σ X => unramifiedGenericLieConjugate_baseChangeMap F P.centralizer.Z σ X)
    (P.unramifiedCentralizerMoyPrasad_antitone hrs)
    (P.unramifiedCentralizerLie_antitone hZ hrs)
    (fun g _ hg => P.exists_mem_unramifiedCentralizerMoyPrasad_mul_mem_range hZ s g hg)
    (fun X _ hX => P.exists_mem_unramifiedCentralizerLie_add_mem_range hZ s X hX)

end Geometry.Building

end Langlands
