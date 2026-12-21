import Langlands.GroupScheme.HomScheme.HenselianSplitSourceLifting
import Langlands.GroupScheme.Torus.HenselianContainingSubgroup
import Langlands.GroupScheme.Torus.CentralRigidityReduction
import Langlands.GroupScheme.IntegralModel.GenericRigidity
import Langlands.GroupScheme.Lie.SmoothFibreRanks
import Langlands.GroupScheme.Lie.SmoothIsogenyDimension
import Langlands.GroupScheme.Reductive.TorusRestrictionIsogenyCriterion
import Langlands.GroupScheme.Reductive.FibrewiseIsogenyProof
import Langlands.GroupScheme.DvrCoverAssembly
import Langlands.AlgebraicGeometry.DvrSmoothFibers
import Langlands.CommutativeAlgebra.AlgClosedResidueDvrExtension
import Langlands.CommutativeAlgebra.StrictHenselianDvrExtension

/-! # Specialization of an isogeny of reductive models -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.GroupScheme

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

namespace IntegralIsogeny

variable {R : Type u} [CommRing R] [IsDomain R] [HenselianLocalRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
  (k : Type u) [Field k] [Algebra R k]
  {G H : GroupScheme (Spec (CommRingCat.of R))} (f : G ⟶ H)

omit [HenselianLocalRing R] in
/-- If an integral cocharacter vanishes on the generic fibre, it vanishes. -/
theorem cocharacter_zero [IsAffineHom G.X.hom]
    (z : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ G)
    (hz : (baseChange (Spec.algebraMap R K)).map z = 0) : z = 0 := by
  have : Smooth (Gm (Spec (CommRingCat.of R))).toGrp.X.hom := isSplitTorus_gm.smooth
  apply Grp.hom_ext
  apply Langlands.AbelianScheme.genericFibre_map_injective K
  exact congrArg (fun a => a.hom.hom) (hz.trans (CentralRigidity.baseChange_map_zero _).symm)

/-- A cocharacter killed on the special fibre lifts to an integral cocharacter
killed by the map. Generic finiteness then forces it to be trivial. -/
theorem special_cocharacter_zero (hk : Function.Surjective (algebraMap R k))
    (hG : IsReductive G) (hH : IsReductive H)
    (hf : IsIsogeny ((baseChange (Spec.algebraMap R K)).map f))
    (z : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ (baseChange (Spec.algebraMap R k)).obj G)
    (hz : z ≫ (baseChange (Spec.algebraMap R k)).map f = 0) : z = 0 := by
  have := hG.smooth
  have := hG.isAffineHom
  have := hH.isAffineHom
  obtain ⟨w, rfl⟩ := HomScheme.exists_cocharacter_baseChange_eq hk G z
  have he : (baseChange (Spec.algebraMap R k)).map (w ≫ f) =
      (baseChange (Spec.algebraMap R k)).map 0 := by
    rw [Functor.map_comp, CentralRigidity.baseChange_map_zero]
    apply (cancel_epi (Gm.baseChangeIso (Spec.algebraMap R k)).inv).mp
    rw [comp_zero, ← Category.assoc]
    exact hz
  obtain ⟨g,hg,-⟩ := exists_henselian_hom_conjugacy_of_residue_eq hk hH.smooth
    isSplitTorus_gm 0 (w ≫ f) he
  have hw : w ≫ f = 0 := by
    apply (cancel_mono (H.innerIso g).hom).mp
    rw [hg, zero_comp]
  let b := Spec.algebraMap R K
  have hT := isSplitTorus_gm.baseChange b
  have := hT.smooth
  have := hT.isAffineHom
  have := hT.connectedSpace
  have : IsFinite ((baseChange b).map f).hom.hom.left := hf.1
  have hw₀ : w = 0 := by
    apply cocharacter_zero K
    apply finiteHom_cancel ((baseChange b).map f)
    rw [← Functor.map_comp, hw, CentralRigidity.baseChange_map_zero, zero_comp]
  rw [hw₀, Dynamic.baseChangeCocharacter, CentralRigidity.baseChange_map_zero, comp_zero]

omit [HenselianLocalRing R] [IsFractionRing R K] in
private theorem dim_eq (A : GroupScheme (Spec (CommRingCat.of R)))
    [Smooth A.X.hom] [IsAffineHom A.X.hom] :
    Lie.dimension ((baseChange (Spec.algebraMap R K)).obj A) =
      Lie.dimension ((baseChange (Spec.algebraMap R k)).obj A) := by
  exact (Lie.dimension_baseChange_eq_rankAtStalk A K).trans
    (((Lie.isLocallyConstant_lieRank A).apply_eq_of_preconnectedSpace _ _).trans
      (Lie.dimension_baseChange_eq_rankAtStalk A k).symm)

/-- Finiteness of the special kernel and equality of Lie dimensions
make the special morphism an isogeny. -/
theorem special [IsAlgClosed k] (hk : Function.Surjective (algebraMap R k))
    (hG : IsReductive G) (hH : IsReductive H)
    (hf : IsIsogeny ((baseChange (Spec.algebraMap R K)).map f)) :
    IsIsogeny ((baseChange (Spec.algebraMap R k)).map f) := by
  have := hG.smooth
  have := hH.smooth
  have := hG.isAffineHom
  have := hH.isAffineHom
  let b := Spec.algebraMap R k
  have hG₀ := hG.isConnectedReductive_baseChange b
  have hH₀ := hH.isConnectedReductive_baseChange b
  have := hG₀.connectedSpace
  have := hH₀.connectedSpace
  have := hG₀.isAffineHom
  have := hH₀.isAffineHom
  have := hG₀.smooth
  have := hH₀.smooth
  let q := (baseChange b).map f
  have : IsFinite (kernel q).X.hom := kernel_isFinite_of_cocharacter_injective_algClosed
    hG₀ q (special_cocharacter_zero K k f hk hG hH hf)
  have : IsFinite q.hom.hom.left := isFinite_hom_of_finite_kernel q
  apply isIsogeny_of_isFinite_of_finrank_eq q
  exact (dim_eq K k G).symm.trans ((Lie.finrank_kernel_eq_of_isogeny _ hf).trans (dim_eq K k H))

open Langlands.AlgebraicGeometry

/-- Over a Henselian DVR with algebraically closed residue field it suffices
to check the two points of the spectrum. -/
theorem henselian [IsDiscreteValuationRing R] [IsAlgClosed (IsLocalRing.ResidueField R)]
    (hG : IsReductive G) (hH : IsReductive H)
    (hf : IsIsogeny ((baseChange (Spec.algebraMap R K)).map f)) : IsIsogeny f := by
  apply reductiveFibrewiseIsogeny _ G H hG hH f
  intro x
  rcases FlatReducedDvrConnectedness.point_eq_generic_or_closed R x with hx | hx
  · have hx' : x = genericPoint (Spec (CommRingCat.of R)) := by
      rw [genericPoint_eq_bot_of_affine]
      exact hx
    rw [hx']
    let e := fractionFieldGenericPointIso (CommRingCat.of R) K
    apply isogeny_of_fpqc_baseChange e.hom
    rw [isogeny_baseChange_comp_iff, fractionFieldGenericPointIso_hom_fromSpecResidueField]
    exact hf
  · subst x
    apply isogeny_of_fpqc_baseChange (closedPointResidueSpecIso R).hom
    rw [isogeny_baseChange_comp_iff, closedPointResidueSpecIso_hom_fromSpecResidueField]
    exact special K _ f IsLocalRing.residue_surjective hG hH hf

end IntegralIsogeny

open Langlands.CommutativeAlgebra

/-- A homomorphism of reductive groups over a DVR that is generically an
isogeny is itself an isogeny. -/
theorem isIsogeny_of_generic {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {G H : GroupScheme (Spec (CommRingCat.of R))} (f : G ⟶ H)
    (hG : IsReductive G) (hH : IsReductive H)
    (hf : IsIsogeny ((baseChange (Spec.algebraMap R K)).map f)) : IsIsogeny f := by
  let Ω := AlgebraicClosure (FractionRing R)
  have : FaithfulSMul R Ω := (faithfulSMul_iff_algebraMap_injective R Ω).mpr (by
    rw [IsScalarTower.algebraMap_eq R (FractionRing R) Ω]
    exact (algebraMap (FractionRing R) Ω).injective.comp (IsFractionRing.injective R _))
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨S, hS⟩ := FixedUniformizer.exists_maximal (Ω := Ω) ht
  have : IsDiscreteValuationRing S := FixedUniformizer.isDiscreteValuationRing ht.ne_zero hS.1
  have : HenselianLocalRing S := FixedUniformizer.henselianLocalRing hS
  have : IsAlgClosed (IsLocalRing.ResidueField S) := FixedUniformizer.isAlgClosed_residueField hS
  have : IsLocalHom (algebraMap R S) := FixedUniformizer.isLocalHom ht hS.1
  have : Module.Flat R S := inferInstance
  have : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let b := Spec.algebraMap R S
  have hb := (flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom (algebraMap R S))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have : Flat b := hb.1
  have : Surjective b := hb.2
  apply isogeny_of_fpqc_baseChange b
  apply IntegralIsogeny.henselian (FractionRing S) _ (hG.baseChange b) (hH.baseChange b)
  obtain ⟨a,ha⟩ := DvrCoverAssembly.exists_generic_factor (K := K) b
  rw [isogeny_baseChange_comp_iff, ← ha, ← isogeny_baseChange_comp_iff]
  exact hf.baseChange a

end Langlands.GroupScheme
