import Langlands.Geometry.Building.KPLieLatticePointSeparation
import Langlands.Geometry.Building.KPParahoricContractionProof
import Langlands.GroupScheme.GmBasePointCharacter
import Langlands.GroupScheme.Rational.GenericLieWeights
import Langlands.GroupScheme.Rational.RootRayFromFactorPairs
import Langlands.GroupScheme.Rational.LeviCocharacterLieWeightBasis

/-! # Generation of a Moy–Prasad Lie lattice by its relative weight vectors -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 120000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G} {L : P.LieFiltrationData}

/-- A torus involution fixes the reference apartment, since the translation
of its lift to the centralizer through the torus has order dividing two. -/
theorem IsAdjointCompatible.torus_involution (hL : L.IsAdjointCompatible)
    {t : rationalPoints P.S.toGrp} (ht : t * t = 1) (x : P.Apartment) (r : NNReal)
    {X : GenericLie 𝒪[F] G} (hX : X ∈ L.lieFiltration x r) :
    GenericLie.adjoint 𝒪[F] (rationalPoints.map P.i t) X ∈ L.lieFiltration x r := by
  let z := rationalPoints.map P.centralizer.s t
  have hz : z * z = 1 := by unfold z; rw [← map_mul, ht, map_one]
  have htr : (P.centralizer.translation z).toAdd = 0 := by
    have h := congrArg Multiplicative.toAdd (show P.centralizer.translation z *
        P.centralizer.translation z = 1 by rw [← map_mul, hz, map_one])
    have h' : (2 : ℝ) • (P.centralizer.translation z).toAdd = 0 := by
      rw [two_smul]
      exact h
    exact (smul_eq_zero.mp h').resolve_left two_ne_zero
  have hfix : P.centralizer.toNormalizer z • x = x := by
    rw [P.isOmegaCompatible.smul_eq_vadd, htr, Submodule.Quotient.mk_zero, zero_vadd]
  have he : (P.centralizer.toNormalizer z : rationalPoints G) = rationalPoints.map P.i t := by
    change rationalPoints.map P.centralizer.j (rationalPoints.map P.centralizer.s t) = _
    rw [← rationalPoints.map_comp_apply, P.centralizer.comp_eq]
  have hm := hL.normalizer (P.centralizer.toNormalizer z) x r
  rw [hfix, he] at hm
  exact hm.le (Submodule.mem_map_of_mem hX)

/-- Evaluation of a cocharacter at `-1` acts on the weight `b` by the parity
of its pairing with `b`. -/
theorem equiv_adjoint_neg_one (ν : cocharacterLattice P.S) {b : characterLattice P.S}
    {X : GenericLie 𝒪[F] G} (hX : GenericLie.equiv 𝒪[F] G X ∈ weightSpace P.i b) :
    GenericLie.equiv 𝒪[F] G (GenericLie.adjoint 𝒪[F]
      (rationalPoints.map P.i (rationalPoints.map (CommGroupScheme.groupHom ν)
        (gmBasePoint (-1 : Fˣ)))) X) =
      ((-1 : F) ^ latticePairing P.S b ν) • GenericLie.equiv 𝒪[F] G X := by
  have hweight : GenericLie.equiv 𝒪[F] G X ∈ weightSpace (CommGroupScheme.groupHom ν ≫ P.i)
      (Gm.powerHom (Spec (CommRingCat.of F)) (latticePairing P.S b ν)) := by
    have := weightSpace_le_comp ν P.i b hX
    rwa [latticePairing_apply, Gm.powerHom_gmEndEquiv]
  have h := mem_weightSpace.mp hweight F
    (AffineWeil.sectionsCoeffEquiv F _ (gmBasePoint (-1 : Fˣ)))
  have hid : Algebra.ofId (CommRingCat.of F) F = AlgHom.id (CommRingCat.of F) F :=
    AlgHom.ext fun _ => rfl
  rw [GenericLie.adjoint_apply, LinearEquiv.apply_symm_apply, ← rationalPoints.map_comp_apply,
    AffineWeil.sectionsCoeffEquiv_target, ← constantPoint_eq_sectionsCoeffEquiv]
  rw [hid, Lie.kernelCoefficientMap_id, ← constantPoint_eq_sectionsCoeffEquiv,
    characterValue_powerHom_constantPoint_gmBasePoint] at h
  simpa using h

open MoyPrasadIsomorphism

/-- In a multipliable block the coroot of the double pairs to one with the
short root. Its value at `-1` thus separates the two weights integrally. -/
theorem IsAdjointCompatible.split_pair (hL : L.IsAdjointCompatible) (h2 : IsUnit (2 : 𝒪[F]))
    (x : P.Apartment) (r : NNReal) {a : characterLattice P.S} (ha : a ∈ relativeRoots P.i)
    {X Y : GenericLie 𝒪[F] G} (hX : GenericLie.equiv 𝒪[F] G X ∈ weightSpace P.i a)
    (hY : GenericLie.equiv 𝒪[F] G Y ∈ weightSpace P.i (2 • a))
    (h : X + Y ∈ L.lieFiltration x r) : X ∈ L.lieFiltration x r := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  have hS : IsSplitTorus P.S.toGrp := P.isMaximalSplitTorus.isSplitSubtorus.1
  by_cases h2a : 2 • a ∈ relativeRoots P.i
  · let ν := P.hasOppositeFactorPairs.rootCoroot P.i hS ⟨2 • a, h2a⟩
    have hν : latticePairing P.S (2 • a) ν = 2 :=
      P.hasOppositeFactorPairs.rootCoroot_pairing P.i hS ⟨2 • a, h2a⟩
    have hν' : latticePairing P.S a ν = 1 := by
      rw [two_smul, map_add, LinearMap.add_apply] at hν
      omega
    let t := rationalPoints.map (CommGroupScheme.groupHom ν) (gmBasePoint (-1 : Fˣ))
    have ht : t * t = 1 := by
      unfold t gmBasePoint
      rw [← map_mul, ← map_mul, neg_mul_neg, one_mul, map_one, map_one]
    have hX' : GenericLie.adjoint 𝒪[F] (rationalPoints.map P.i t) X = -X := by
      apply (GenericLie.equiv 𝒪[F] G).injective
      rw [equiv_adjoint_neg_one ν hX, hν', zpow_one, neg_one_smul, map_neg]
    have hY' : GenericLie.adjoint 𝒪[F] (rationalPoints.map P.i t) Y = Y := by
      apply (GenericLie.equiv 𝒪[F] G).injective
      rw [equiv_adjoint_neg_one ν hY, hν]
      norm_num
    have hz := hL.torus_involution ht x r h
    rw [map_add, hX', hY'] at hz
    apply (Submodule.smul_mem_iff_of_isUnit _ h2).mp
    rw [two_smul, show X + X = X + Y - (-X + Y) by abel]
    exact sub_mem h hz
  · obtain ⟨ν, hν⟩ := hS.exists_genericCocharacter P.i
    have hb : weightSpace P.i (2 • a) = ⊥ := by
      by_contra hn
      exact h2a (mem_relativeRoots.mpr ⟨nsmul_ne_zero_of_isGeneric hν ha two_pos, hn⟩)
    rw [hb, Submodule.mem_bot] at hY
    have hy := (LinearEquiv.map_eq_zero_iff (GenericLie.equiv 𝒪[F] G)).mp hY
    rwa [hy, add_zero] at h

/-- To prove that an integral submodule contains a nonnegative-depth lattice,
it suffices to test its vectors of pure relative weight. -/
theorem IsAdjointCompatible.le_of_weight_vectors (hL : L.IsAdjointCompatible)
    (hP : P.SatisfiesApartmentAxioms) (h2 : IsUnit (2 : 𝒪[F])) (x : P.Apartment) (r : NNReal)
    (M : Submodule 𝒪[F] (GenericLie 𝒪[F] G))
    (hM : ∀ X ∈ L.lieFiltration x r, ∀ a : characterLattice P.S,
      GenericLie.equiv 𝒪[F] G X ∈ weightSpace P.i a → X ∈ M) :
    L.lieFiltration x r ≤ M := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  have hS : IsSplitTorus P.S.toGrp := P.isMaximalSplitTorus.isSplitSubtorus.1
  obtain ⟨ν, hν⟩ := hS.exists_genericCocharacter P.i
  rw [L.lieFiltration_eq_sup_rootLie]
  refine sup_le (fun Z hZ => hM _ (L.centralizerLieImage_le_lieFiltration x r hZ) 0 ?_)
    (iSup_le fun a Z hZ => ?_)
  · obtain ⟨Y, -, rfl⟩ := hZ
    exact equiv_map_centralizer_mem_weightSpace_zero Y
  · have hb : Z ∈ L.rootBlockLie x a r := Submodule.mem_sup_left hZ
    have hw := rootBlockLie_mem_pairWeightSpace hP hν L x a.property r hb
    rw [iSup_insert, iSup_singleton] at hw
    obtain ⟨X, hX, Y, hY, he⟩ := Submodule.mem_sup.mp hw
    let E := GenericLie.equiv 𝒪[F] G
    have hX' : E (E.symm X) ∈ weightSpace P.i a.val := by rwa [E.apply_symm_apply]
    have hY' : E (E.symm Y) ∈ weightSpace P.i (2 • a.val) := by rwa [E.apply_symm_apply]
    have he' : E.symm X + E.symm Y = Z := by rw [← map_add, he, E.symm_apply_apply]
    have hm : E.symm X + E.symm Y ∈ L.lieFiltration x r :=
      he'.symm ▸ L.rootLie_le_lieFiltration x a r hZ
    have hx := hL.split_pair h2 x r a.property hX' hY' hm
    have hy : E.symm Y ∈ L.lieFiltration x r := by
      simpa only [add_sub_cancel_left] using sub_mem hm hx
    rw [← he']
    exact M.add_mem (hM _ hx _ hX') (hM _ hy _ hY')

end Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData
