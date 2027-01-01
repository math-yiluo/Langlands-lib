import Langlands.Endoscopy.Weighted.AssociatedCocharacterWeights
import Langlands.Geometry.Building.KPMoyPrasadIsomorphismProof
import Langlands.Geometry.Building.KPLieFiltrationOnBuilding
import Langlands.Geometry.Building.NormalizerApartmentActionKernel
import Langlands.GroupScheme.Absolute.RegularCocharacterWeights
import Langlands.GroupScheme.SplitExistence.OppositeFactorPairs
import Langlands.GroupScheme.Rational.RootReflectionExistenceProof

/-! # Generation of apartment Lie lattices by weight vectors at odd residue characteristic -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Geometry.Building.MoyPrasadIsomorphism
open Langlands.Endoscopy.Weighted.GradedNilpotent
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Geometry.Building.ParahoricBuildingData

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {P : ParahoricBuildingData G}

/-- An involution in the split torus acts by a translation of order dividing two,
so it fixes the apartment pointwise. -/
private theorem torus_involution_fixes (P : ParahoricBuildingData G) (s : rationalPoints P.S.toGrp)
    (hs : s * s = 1) (x : P.Apartment) :
    rationalPoints.map P.i s • P.apartmentMap x = P.apartmentMap x := by
  have hc : rationalPoints.map P.i s ∈ centralizerPoints P.i := by
    rw [mem_centralizerPoints, rationalPoints.map_apply, ← innerIso_hom_comp,
      SplitExistence.innerIso_hom_eq_id_of_comm, Category.id_comp]
  let n : normalizerPoints P.i := ⟨_, centralizerPoints_le_normalizerPoints P.i hc⟩
  have hn : n * n = 1 := Subtype.ext (show rationalPoints.map P.i s * rationalPoints.map P.i s = 1
    by rw [← map_mul, hs, map_one])
  have ht := (P.translationAction_eq_one_iff_mem_centralizerPoints n).mpr hc
  let w := n • x -ᵥ x
  have hw : w +ᵥ x = n • x := vsub_vadd _ _
  have hw' : (w + w) +ᵥ x = (0 : TranslationSpace P.i) +ᵥ x := by
    calc
      _ = n • (w +ᵥ x) := by rw [add_vadd, KPApartmentData.smul_vadd, ht, hw]; rfl
      _ = _ := by rw [hw, ← mul_smul, hn, one_smul, zero_vadd]
  have hw0 : (2 : ℝ) • w = 0 := by rw [two_smul]; exact vadd_right_cancel x hw'
  have hz : w = 0 := by
    rw [← inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0) w, hw0, smul_zero]
  change n.val • P.apartmentMap x = _
  rw [P.normalizer_smul_apartmentMap, ← hw, hz, zero_vadd]

namespace LieFiltrationData

local notation "E" => GenericLie.equiv 𝒪[F] G

private theorem cocharacter_involution (P : ParahoricBuildingData G)
    (ν : cocharacterLattice P.S) (x : P.Apartment) :
    ∃ g : rationalPoints G, g • P.apartmentMap x = P.apartmentMap x ∧
      AffineWeil.sectionsCoeffEquiv F G g =
        cocharacterValue (CommGroupScheme.groupHom ν ≫ P.i) (-1) := by
  let φ := CommGroupScheme.groupHom ν
  let s := (AffineWeil.sectionsCoeffEquiv F P.S.toGrp).symm (cocharacterValue φ (-1))
  have hs : s * s = 1 := by
    dsimp only [s]
    rw [← map_mul, ← AssociatedConstruction.cocharacterValue_mul, neg_mul_neg, one_mul]
    have hφ : cocharacterValue φ 1 = 1 := by
      apply mul_left_cancel (a := cocharacterValue φ 1)
      rw [← AssociatedConstruction.cocharacterValue_mul, one_mul, mul_one]
    rw [hφ, map_one]
  let g := rationalPoints.map P.i s
  have hg : g • P.apartmentMap x = P.apartmentMap x := P.torus_involution_fixes s hs x
  have hg' : AffineWeil.sectionsCoeffEquiv F G g = cocharacterValue (φ ≫ P.i) (-1) := by
    dsimp only [g]
    rw [AffineWeil.sectionsCoeffEquiv_target]
    dsimp only [s]
    rw [MulEquiv.apply_symm_apply]
    exact Category.assoc _ _ _
  exact ⟨g, hg, hg'⟩

private theorem separating_coroot (a : characterLattice P.S) (ha : 2 • a ∈ relativeRoots P.i) :
    ∃ ν : cocharacterLattice P.S, latticePairing P.S a ν = 1 ∧ latticePairing P.S (2 • a) ν = 2 := by
  obtain ⟨Dr, -⟩ := relativeRootReflectionExistence F G P.isConnectedReductive P.S P.i
    P.isMaximalSplitTorus
  let ν := Dr.coroot ⟨_, ha⟩
  have h2a : latticePairing P.S (2 • a) ν = 2 := Dr.pair_self ⟨_, ha⟩
  have h1a : latticePairing P.S a ν = 1 := by
    rw [map_nsmul, LinearMap.smul_apply, two_nsmul] at h2a
    omega
  exact ⟨ν, h1a, h2a⟩

private theorem sign_on_weight (a : characterLattice P.S) (ν : cocharacterLattice P.S)
    {Y : Additive (lieKernel G F)} (hy : Y ∈ weightSpace P.i a) (i : ℤ) (hi : latticePairing P.S a ν = i) :
    adjoint G F (cocharacterValue (CommGroupScheme.groupHom ν ≫ P.i) (-1)) Y =
      (((-1 : Fˣ) ^ i : Fˣ) : F) • Y := by
  subst i
  exact AssociatedConstruction.adjoint_cocharacterValue
    (weightSpace_le_weightSpace_cocharacter ν P.i a hy) (-1)

private theorem signed_pair (a : characterLattice P.S) (ha : 2 • a ∈ relativeRoots P.i)
    {Y Z : Additive (lieKernel G F)} (hy : Y ∈ weightSpace P.i a)
    (hz : Z ∈ weightSpace P.i (2 • a)) (x : P.Apartment) :
    ∃ g : rationalPoints G, g • P.apartmentMap x = P.apartmentMap x ∧
      adjoint G F (AffineWeil.sectionsCoeffEquiv F G g) (Y + Z) = -Y + Z := by
  obtain ⟨ν, h1a, h2a⟩ := separating_coroot a ha
  obtain ⟨g, hg, he⟩ := cocharacter_involution P ν x
  refine ⟨g, hg, ?_⟩
  rw [he, map_add]
  refine congrArg₂ (· + ·) ((sign_on_weight a ν hy 1 h1a).trans ?_)
    ((sign_on_weight (2 • a) ν hz 2 h2a).trans ?_)
  · rw [zpow_one, Units.val_neg, Units.val_one, neg_one_smul]
  · have hpow : (-1 : Fˣ) ^ (2 : ℤ) = 1 := by rw [zpow_ofNat, sq, neg_mul_neg, one_mul]
    rw [hpow, Units.val_one, one_smul]

private theorem stable_at_fixed_point {L : P.LieFiltrationData} (hL : L.IsAdjointCompatible)
    (x : P.Apartment) (t : NNReal) (g : rationalPoints G)
    (hg : g • P.apartmentMap x = P.apartmentMap x) {X : GenericLie 𝒪[F] G}
    (hX : X ∈ L.lieFiltration x t) : GenericLie.adjoint 𝒪[F] g X ∈ L.lieFiltration x t := by
  have hstable : (L.lieFiltration x t).map (GenericLie.adjoint 𝒪[F] g) = L.lieFiltration x t := by
    rw [← lieFiltrationReal_coe, ← lieFiltrationOnBuilding_apartmentMap hL,
      map_adjoint_lieFiltrationOnBuilding, hg]
  exact hstable.le (Submodule.mem_map_of_mem hX)

/-- On the pair of weights `a, 2a`, the coroot of `2a` at `-1` changes the sign of
only the first summand. This separates the two components inside the lattice. -/
private theorem first_part_mem {L : P.LieFiltrationData} (hL : L.IsAdjointCompatible)
    (h2 : IsUnit (2 : 𝒪[F])) (x : P.Apartment) (t : NNReal)
    (a : characterLattice P.S) (ha : 2 • a ∈ relativeRoots P.i)
    {X : GenericLie 𝒪[F] G} (hX : X ∈ L.lieFiltration x t)
    {Y Z : Additive (lieKernel G F)} (hy : Y ∈ weightSpace P.i a)
    (hz : Z ∈ weightSpace P.i (2 • a)) (he : Y + Z = E X) : (E).symm Y ∈ L.lieFiltration x t := by
  obtain ⟨g, hg, hsign⟩ := signed_pair a ha hy hz x
  have hmem := stable_at_fixed_point hL x t g hg hX
  apply (Submodule.smul_mem_iff_of_isUnit _ h2).mp
  have heq : (2 : 𝒪[F]) • (E).symm Y = X - GenericLie.adjoint 𝒪[F] g X := by
    apply (E).injective
    rw [two_smul, map_add, LinearEquiv.apply_symm_apply, map_sub, GenericLie.adjoint_apply,
      LinearEquiv.apply_symm_apply, ← he, hsign]
    abel
  rw [heq]
  exact (L.lieFiltration x t).sub_mem hX hmem

/-- To contain the entire lattice at nonnegative depth it suffices to contain its
cocharacter weight vectors. This includes the zero weight and multipliable roots. -/
theorem lieFiltration_le_of_weight_vectors (hP : P.SatisfiesApartmentAxioms)
    {L : P.LieFiltrationData} (hL : L.IsAdjointCompatible) (h2 : IsUnit (2 : 𝒪[F]))
    {ν : cocharacterLattice P.S} (hν : IsGenericCocharacter P.i ν)
    (x : P.Apartment) (t : NNReal) (U : Submodule 𝒪[F] (GenericLie 𝒪[F] G))
    (hU : ∀ X ∈ L.lieFiltration x t, ∀ m : ℤ, E X ∈
      weightSpace (CommGroupScheme.groupHom ν ≫ P.i) (Gm.powerHom _ m) → X ∈ U) :
    L.lieFiltration x t ≤ U := by
  have hh : ∀ X ∈ L.lieFiltration x t, ∀ a : characterLattice P.S,
      E X ∈ weightSpace P.i a → X ∈ U := fun X hX a ha =>
    hU X hX _ (weightSpace_le_weightSpace_cocharacter ν P.i a ha)
  rw [L.lieFiltration_eq_sup_rootLie]
  refine sup_le ?_ (iSup_le fun a => ?_)
  · intro X hX
    apply hh X (L.centralizerLieImage_le_lieFiltration x t hX) 0
    obtain ⟨Z, _, rfl⟩ := hX
    change E (GenericLie.map 𝒪[F] P.centralizer.j Z) ∈ _
    rw [GenericLie.map_apply, LinearEquiv.apply_symm_apply]
    apply Lie.mem_weightSpace_zero_of_mem_torusCentralizer
    rw [← P.centralizer.isRepresentedBy.2]
    exact SubgroupFunctor.mem_range.2 ⟨(GenericLie.equiv 𝒪[F] P.centralizer.Z Z).toMul.val, rfl⟩
  · intro X hX
    have hm := L.rootLie_le_lieFiltration x a t hX
    have hw := rootBlockLie_mem_pairWeightSpace hP hν L x a.2 t
      (rootLie_le_rootBlockLie L x (α := a) (β := a) (Or.inl rfl) t hX)
    have hsup : E X ∈ weightSpace P.i a.val ⊔ weightSpace P.i (2 • a.val) := by
      refine (show (⨆ χ ∈ ({a.val, 2 • a.val} : Set (characterLattice P.S)), weightSpace P.i χ) ≤
          weightSpace P.i a.val ⊔ weightSpace P.i (2 • a.val) from ?_) hw
      refine iSup₂_le fun χ hχ => ?_
      rcases hχ with rfl | rfl
      · exact le_sup_left
      · exact le_sup_right
    obtain ⟨Y, hy, Z, hz, he⟩ := Submodule.mem_sup.mp hsup
    by_cases ha : 2 • a.val ∈ relativeRoots P.i
    · have hy' := first_part_mem hL h2 x t a.val ha hm hy hz he
      have hz' : E (X - (E).symm Y) = Z := by rw [map_sub, LinearEquiv.apply_symm_apply, ← he, add_sub_cancel_left]
      have h1 := hh _ hy' a.val (by rwa [LinearEquiv.apply_symm_apply])
      have h2' := hh _ ((L.lieFiltration x t).sub_mem hm hy') (2 • a.val) (by rwa [hz'])
      simpa only [sub_add_cancel] using U.add_mem h2' h1
    · have hbot : weightSpace P.i (2 • a.val) = ⊥ := by
        by_contra hb
        exact ha (mem_relativeRoots.mpr ⟨nsmul_ne_zero_of_isGeneric hν a.2 (by decide : 0 < 2), hb⟩)
      rw [hbot, Submodule.mem_bot] at hz
      rw [hz, add_zero] at he
      exact hh X hm a.val (he ▸ hy)

end LieFiltrationData
end Langlands.Geometry.Building.ParahoricBuildingData
