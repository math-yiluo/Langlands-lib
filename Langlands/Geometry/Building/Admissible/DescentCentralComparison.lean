import Langlands.Geometry.Building.Admissible.DescentGaloisConjugate
import Langlands.Geometry.Building.KPCentralFactor
import Langlands.Geometry.Building.DescendedApartmentLinearPart
import Langlands.GroupScheme.Rational.AffineCharacterFiniteGaloisDescent
import Langlands.GroupScheme.Rational.NormKernelCocharacter
import Langlands.Representation.Plancherel.TorusNormKernel.NormCharacter
import Langlands.Geometry.Building.UnramifiedOmegaGaloisStable
import Langlands.Geometry.Building.IntegerValuationChamberBounded
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.BruhatTits.Cartan.CentralizerValuation
import Langlands.Geometry.Building.RootBuildingGaloisFieldExtension

/-!
# The central factors over a local field and over its maximal unramified extension

Let `F` be a nonarchimedean local field, `K = F^ur` and `G` a group over `F`. This file constructs
a real linear map `centralExtension` from the central factor `Hom(X^*_F(G), ℝ)` of `B̃(G)` to the
central factor `Hom(X^*_K(G_K), ℝ)` of `B̃(G_K)`. It is `G(F)`-equivariant
(`centralExtension_smul`) and its image is fixed by `Aut(K/F)`
(`centralGaloisMap_centralExtension`).

Every character `ψ` of `G_K` has a norm character `χ` of `G` with `ord_F χ(g) = n · ord_K ψ(g)` on
`G(F)` (`exists_normCharacter_order`). The map is the factorization of the evaluation of
characters of `G_K` on base-changed cocharacters of a split torus `S → G` through the
restriction evaluation `V(S) → Hom(X^*_F(G), ℝ)`, assumed surjective (`centralComparison`).
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building.UnramifiedCentral

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The order of the normalized valuation of `F^ur` is additive on finite products. -/
theorem order_prod {α : Type*} (s : Finset α) (f : α → (inertiaFixedField F)ˣ) :
    IntegerValuation.order (MaximalUnramified.valuation F) (∏ i ∈ s, f i) =
      ∑ i ∈ s, IntegerValuation.order (MaximalUnramified.valuation F) (f i) := by
  unfold IntegerValuation.order
  rw [map_prod, toAdd_prod, Int.cast_sum]

/-- The order on `F^ur` of the image of a norm from a finite Galois subextension `L/F` is
`[L : F]` times the order of the element itself. -/
theorem order_norm (L : FiniteGaloisIntermediateField F (inertiaFixedField F)) (w : Lˣ) :
    IntegerValuation.order (MaximalUnramified.valuation F)
        (Units.map (algebraMap F (inertiaFixedField F)).toMonoidHom
          (Units.map (Algebra.norm F : L →* F) w)) =
      Fintype.card (L ≃ₐ[F] L) * IntegerValuation.order (MaximalUnramified.valuation F)
        (Units.map (algebraMap L (inertiaFixedField F)).toMonoidHom w) := by
  classical
  set x : (inertiaFixedField F)ˣ := Units.map (algebraMap L (inertiaFixedField F)).toMonoidHom w
    with hx
  have hnorm : Units.map (algebraMap F (inertiaFixedField F)).toMonoidHom
      (Units.map (Algebra.norm F : L →* F) w) =
      ∏ σ : L ≃ₐ[F] L, Units.map (σ.liftNormal (inertiaFixedField F)).toMonoidHom x := by
    apply Units.ext
    rw [Units.coe_map, Units.coe_prod]
    simp only [RingHom.toMonoidHom_eq_coe, Units.coe_map, MonoidHom.coe_ofClass]
    rw [IsScalarTower.algebraMap_apply F L (inertiaFixedField F),
      Algebra.norm_eq_prod_automorphisms, map_prod]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [hx, Units.coe_map]
    exact (AlgEquiv.liftNormal_commutes σ (inertiaFixedField F) (w : L)).symm
  rw [hnorm, order_prod]
  simp only [MaximalUnramified.order_galois]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Norm characters.** For every rational character `ψ` of `G_K` over `K = F^ur` there are
an integer `n ≥ 1` and a rational character `χ` of `G` over `F` with
`ord_F χ(g) = n · ord_K ψ(g)` for all `g ∈ G(F)`: take a finite Galois subextension `L/F`
over which `ψ` is defined, `χ = N_{L/F} ∘ ψ` and `n = [L : F]`. -/
theorem exists_normCharacter_order {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] (ψ : rationalCharacters (baseChanged F (inertiaFixedField F) G)) :
    ∃ (n : ℕ) (χ : rationalCharacters G), 0 < n ∧ ∀ g : rationalPoints G,
      (((Plancherel.rationalCharacterValuation G g).toAdd χ : ℤ) : ℝ) =
        n * IntegerValuation.order (MaximalUnramified.valuation F)
          (rationalCharacterEval ψ (rationalExtend F (inertiaFixedField F) G g)) := by
  classical
  obtain ⟨L, ψL, hψL⟩ := AffineCharacterFiniteGalois.exists_finiteGalois_character G ψ
  refine ⟨Fintype.card (L ≃ₐ[F] L), Plancherel.TorusNormKernel.normCharacter ψL,
    Fintype.card_pos, fun g => ?_⟩
  have hnc : rationalCharacterEval (Plancherel.TorusNormKernel.normCharacter ψL) g =
      Units.map (Algebra.norm F : L →* F) (rationalCharacterEval ψL (rationalExtend F L G g)) :=
    Units.ext (Plancherel.TorusNormKernel.normCharacter_eval ψL g)
  have hxψ : Units.map (algebraMap L (inertiaFixedField F)).toMonoidHom
      (rationalCharacterEval ψL (rationalExtend F L G g)) =
      rationalCharacterEval ψ (rationalExtend F (inertiaFixedField F) G g) :=
    Units.ext (hψL g)
  have h := MaximalUnramified.order_base_eq_localFieldOrder F
    (rationalCharacterEval (Plancherel.TorusNormKernel.normCharacter ψL) g)
  rw [localFieldOrder] at h
  rw [Plancherel.rationalCharacterValuation_apply, ← h, hnc, ← hxψ]
  exact order_norm L _

section RestrictionEvaluation

variable {G : GroupScheme (Spec (CommRingCat.of F))}
  {S : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The base change `S_K → G_K` of a homomorphism `S → G` to `K = F^ur`. -/
abbrev torusBaseChange (i : S.toGrp ⟶ G) :
    ((CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj S).toGrp ⟶
      baseChanged F (inertiaFixedField F) G :=
  (GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map i

/-- The chosen uniformizer of `F` has order `1` in `F^ur`. -/
theorem order_uniformizerUnit :
    IntegerValuation.order (MaximalUnramified.valuation F)
      (Units.map (algebraMap F (inertiaFixedField F)).toMonoidHom
        (SplitTorusValuation.uniformizerUnit F)) = 1 := by
  rw [MaximalUnramified.order_base_eq_localFieldOrder F]
  simp [localFieldOrder, SplitTorusValuation.fieldOrderUnits_uniformizerUnit]

/-- If `ord_F χ(g) = n · ord_K ψ(g)` on `G(F)`, then for every cocharacter `c` of `S` the
pairings satisfy `⟨χ|_S, c⟩ = n · ⟨ψ|_{S_K}, c_K⟩`: evaluate at `g = i(c(ϖ))`. -/
theorem latticePairing_eq_mul (i : S.toGrp ⟶ G) (n : ℕ) (χ : rationalCharacters G)
    (ψ : rationalCharacters (baseChanged F (inertiaFixedField F) G))
    (h : ∀ g : rationalPoints G,
      (((Plancherel.rationalCharacterValuation G g).toAdd χ : ℤ) : ℝ) =
        n * IntegerValuation.order (MaximalUnramified.valuation F)
          (rationalCharacterEval ψ (rationalExtend F (inertiaFixedField F) G g)))
    (c : cocharacterLattice S) :
    (latticePairing S (torusCharacterRestrict i χ) c : ℝ) =
      n * (latticePairing _ (torusCharacterRestrict (torusBaseChange i) ψ)
        (cocharacterLattice.baseChange (algebraBaseMap F (inertiaFixedField F)) S c) : ℝ) := by
  have hF := h (rationalPoints.map i
    (CocharacterUniformizer.cocharacterPoints F S c (SplitTorusValuation.uniformizerUnit F)))
  rw [Plancherel.rationalCharacterValuation_apply, rationalCharacterEval_map_cocharacterPoints,
    map_zpow, toAdd_zpow, SplitTorusValuation.fieldOrderUnits_uniformizerUnit, smul_eq_mul,
    mul_one, rationalExtend_map, rationalExtend_cocharacterPoints] at hF
  rw [hF]
  congr 1
  have hK := rationalCharacterEval_map_cocharacterPoints (torusBaseChange i)
    (cocharacterLattice.baseChange (algebraBaseMap F (inertiaFixedField F)) S c)
    (Units.map (algebraMap F (inertiaFixedField F)).toMonoidHom
      (SplitTorusValuation.uniformizerUnit F)) ψ
  refine (congrArg (IntegerValuation.order (MaximalUnramified.valuation F)) hK).trans ?_
  rw [IntegerValuationBuildingData.order_zpow, order_uniformizerUnit, mul_one]

/-- **Restriction evaluations over `F` and over `F^ur`.** If `ord_F χ(g) = n · ord_K ψ(g)` on
`G(F)`, then evaluating `χ` on the restriction to a split torus `S → G` of `v ∈ V(S)` gives `n`
times the evaluation of `ψ` on the base change `v_K ∈ V(S_K)`. -/
theorem restrictionEvaluation_eq_mul (hS : IsSplitTorus S.toGrp) (i : S.toGrp ⟶ G) (n : ℕ)
    (χ : rationalCharacters G)
    (ψ : rationalCharacters (baseChanged F (inertiaFixedField F) G))
    (h : ∀ g : rationalPoints G,
      (((Plancherel.rationalCharacterValuation G g).toAdd χ : ℤ) : ℝ) =
        n * IntegerValuation.order (MaximalUnramified.valuation F)
          (rationalCharacterEval ψ (rationalExtend F (inertiaFixedField F) G g)))
    (v : V S) :
    BruhatTits.Cartan.restrictionEvaluation i v χ =
      n * BruhatTits.Cartan.restrictionEvaluation (torusBaseChange i)
        (splitCocharacterBaseChange (K := inertiaFixedField F) S hS v) ψ := by
  induction v using TensorProduct.inductionOn with
  | tmul r c =>
    rw [splitCocharacterBaseChange_tmul, BruhatTits.Cartan.restrictionEvaluation_apply,
      BruhatTits.Cartan.restrictionEvaluation_apply, eval_tmul, eval_tmul]
    change r * (latticePairing S (torusCharacterRestrict i χ) c : ℝ) =
      n * (r * (latticePairing _ (torusCharacterRestrict (torusBaseChange i) ψ)
        (cocharacterLattice.baseChange (algebraBaseMap F (inertiaFixedField F)) S c) : ℝ))
    rw [latticePairing_eq_mul i n χ ψ h c]
    ring
  | add x y hx hy =>
    rw [map_add, AddMonoidHom.add_apply, map_add, map_add, AddMonoidHom.add_apply, hx, hy,
      mul_add]

end RestrictionEvaluation

section Extension

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  (S : CommGroupScheme (Spec (CommRingCat.of F))) (hS : IsSplitTorus S.toGrp)
  (i : S.toGrp ⟶ G)

/-- Evaluation of the rational characters of `G_K` on the base change `v_K ∈ V(S_K)` of
`v ∈ V(S)`, restricted along `S_K → G_K`. -/
def baseChangeEvaluation :
    V S →ₗ[ℝ] (rationalCharacters (baseChanged F (inertiaFixedField F) G) →+ ℝ) :=
  (BruhatTits.Cartan.restrictionEvaluation (torusBaseChange i)).comp
    (splitCocharacterBaseChange (K := inertiaFixedField F) S hS).toLinearMap

omit [IsAffine G.X.left] in
theorem baseChangeEvaluation_apply (v : V S)
    (ψ : rationalCharacters (baseChanged F (inertiaFixedField F) G)) :
    baseChangeEvaluation S hS i v ψ =
      BruhatTits.Cartan.restrictionEvaluation (torusBaseChange i)
        (splitCocharacterBaseChange (K := inertiaFixedField F) S hS v) ψ :=
  rfl

/-- A vector of `V(S)` on which every rational character of `G` vanishes has base change on
which every rational character of `G_K` vanishes. -/
theorem ker_restrictionEvaluation_le :
    LinearMap.ker (BruhatTits.Cartan.restrictionEvaluation i) ≤
      LinearMap.ker (baseChangeEvaluation S hS i) := by
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  refine AddMonoidHom.ext fun ψ => ?_
  obtain ⟨n, χ, hn, h⟩ := exists_normCharacter_order ψ
  have hv' := restrictionEvaluation_eq_mul hS i n χ ψ h v
  rw [hv, AddMonoidHom.zero_apply, ← baseChangeEvaluation_apply] at hv'
  rw [AddMonoidHom.zero_apply]
  exact (mul_eq_zero.mp hv'.symm).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

variable (hsurj : Function.Surjective (BruhatTits.Cartan.restrictionEvaluation i))

/-- The comparison `Hom(X^*_F(G), ℝ) → Hom(X^*_K(G_K), ℝ)` of real character duals: the
factorization of `baseChangeEvaluation` through the surjection
`restrictionEvaluation : V(S) → Hom(X^*_F(G), ℝ)`. -/
def centralComparison :
    (rationalCharacters G →+ ℝ) →ₗ[ℝ]
      (rationalCharacters (baseChanged F (inertiaFixedField F) G) →+ ℝ) :=
  ((LinearMap.ker (BruhatTits.Cartan.restrictionEvaluation i)).liftQ
      (baseChangeEvaluation S hS i) (ker_restrictionEvaluation_le S hS i)).comp
    (LinearMap.quotKerEquivOfSurjective _ hsurj).symm.toLinearMap

theorem centralComparison_restrictionEvaluation (v : V S) :
    centralComparison S hS i hsurj (BruhatTits.Cartan.restrictionEvaluation i v) =
      baseChangeEvaluation S hS i v := by
  rw [centralComparison, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]

/-- **Characterization of the comparison.** If `ord_F χ(g) = n · ord_K ψ(g)` on `G(F)`, then
`n · c'(ψ) = c(χ)` for the image `c'` of `c`. -/
theorem mul_centralComparison (c : rationalCharacters G →+ ℝ) (n : ℕ)
    (χ : rationalCharacters G)
    (ψ : rationalCharacters (baseChanged F (inertiaFixedField F) G))
    (h : ∀ g : rationalPoints G,
      (((Plancherel.rationalCharacterValuation G g).toAdd χ : ℤ) : ℝ) =
        n * IntegerValuation.order (MaximalUnramified.valuation F)
          (rationalCharacterEval ψ (rationalExtend F (inertiaFixedField F) G g))) :
    n * centralComparison S hS i hsurj c ψ = c χ := by
  obtain ⟨v, rfl⟩ := hsurj c
  rw [centralComparison_restrictionEvaluation, baseChangeEvaluation_apply]
  exact (restrictionEvaluation_eq_mul hS i n χ ψ h v).symm

theorem centralComparison_eq_of_forall (c : rationalCharacters G →+ ℝ)
    (ψ : rationalCharacters (baseChanged F (inertiaFixedField F) G)) (a : ℝ)
    (hc : ∀ (n : ℕ) (χ : rationalCharacters G), 0 < n →
      (∀ g : rationalPoints G,
        (((Plancherel.rationalCharacterValuation G g).toAdd χ : ℤ) : ℝ) =
          n * IntegerValuation.order (MaximalUnramified.valuation F)
            (rationalCharacterEval ψ (rationalExtend F (inertiaFixedField F) G g))) →
      c χ = n * a) :
    centralComparison S hS i hsurj c ψ = a := by
  obtain ⟨n, χ, hn, h⟩ := exists_normCharacter_order ψ
  have h1 := mul_centralComparison S hS i hsurj c n χ ψ h
  rw [hc n χ hn h] at h1
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') h1

/-- The central factor of `B̃(G)` mapped to the central factor of `B̃(G_K)`. -/
def centralExtension :
    CentralFactor G →ₗ[ℝ] IntegerValuationBuildingData.EnlargedCentral
      (MaximalUnramified.valuation F) (baseChanged F (inertiaFixedField F) G) :=
  (IntegerValuationBuildingData.EnlargedCentral.equiv _ _).symm.toLinearMap ∘ₗ
    centralComparison S hS i hsurj ∘ₗ (CentralFactor.dualEquiv G).toLinearMap

theorem centralExtension_apply (c : CentralFactor G)
    (ψ : rationalCharacters (baseChanged F (inertiaFixedField F) G)) :
    IntegerValuationBuildingData.EnlargedCentral.equiv _ _ (centralExtension S hS i hsurj c) ψ =
      centralComparison S hS i hsurj (CentralFactor.dualEquiv G c) ψ :=
  rfl

/-- The central extension intertwines the actions of `g ∈ G(F)` and of `g ∈ G(K)`. -/
theorem centralExtension_smul (g : rationalPoints G) (c : CentralFactor G) :
    centralExtension S hS i hsurj (g • c) =
      rationalExtend F (inertiaFixedField F) G g • centralExtension S hS i hsurj c := by
  apply (IntegerValuationBuildingData.EnlargedCentral.equiv _ _).injective
  refine AddMonoidHom.ext fun ψ => ?_
  rw [IntegerValuationBuildingData.EnlargedCentral.smul_apply, centralExtension_apply,
    centralExtension_apply]
  apply centralComparison_eq_of_forall
  intro n χ _ h
  rw [CentralFactor.smul_apply, h g, mul_sub, mul_centralComparison S hS i hsurj _ n χ ψ h]

omit [IsAffine G.X.left] in
/-- Galois conjugate characters of `G_K` have the same orders on `G(F)`. -/
theorem order_rationalExtend_of_galois
    (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
    (χ ψ : rationalCharacters (baseChanged F (inertiaFixedField F) G))
    (hχ : rationalCharacters.galoisRepresentation F (inertiaFixedField F) G σ ψ = χ)
    (g : rationalPoints G) :
    IntegerValuation.order (MaximalUnramified.valuation F)
        (rationalCharacterEval χ (rationalExtend F (inertiaFixedField F) G g)) =
      IntegerValuation.order (MaximalUnramified.valuation F)
        (rationalCharacterEval ψ (rationalExtend F (inertiaFixedField F) G g)) := by
  have h1 := order_rationalCharacterEval_rationalConjugate_of_eq F (inertiaFixedField F) G
    (MaximalUnramified.valuation F) σ (MaximalUnramified.order_galois F σ)
    (rationalExtend F (inertiaFixedField F) G g) χ ψ hχ
  rwa [rationalConjugate_rationalExtend] at h1

/-- The image of the central extension is fixed by the Galois action on the central factor
of `B̃(G_K)`. -/
theorem centralGaloisMap_centralExtension
    (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F) (c : CentralFactor G) :
    centralGaloisMap F (inertiaFixedField F) G (MaximalUnramified.valuation F) σ
        (centralExtension S hS i hsurj c) = centralExtension S hS i hsurj c := by
  apply centralGaloisMap_ext
  intro ψ
  rw [centralGaloisMap_apply, centralExtension_apply, centralExtension_apply]
  generalize hψ' : rationalCharacters.galoisRepresentation F (inertiaFixedField F) G σ⁻¹ ψ = ψ'
  apply centralComparison_eq_of_forall
  intro n χ _ h
  rw [← mul_centralComparison S hS i hsurj _ n χ ψ fun g => ?_]
  rw [h g, order_rationalExtend_of_galois σ⁻¹ ψ' ψ hψ' g]

end Extension

end Langlands.Geometry.Building.UnramifiedCentral
