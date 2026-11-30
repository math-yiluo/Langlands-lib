import Langlands.GroupScheme.IntegralModel.CongruenceLieTruncationStatements
import Langlands.GroupScheme.IntegralModel.CongruenceLieSurjectivityProof
import Langlands.GroupScheme.IntegralModel.CongruenceLieUnramifiedProof
import Langlands.GroupScheme.IntegralModel.LieLatticeReduction

/-! # Proof of the two-model congruence–Lie comparison properties -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.LocalGalois.Separable

namespace Langlands.GroupScheme.IntegralModel

/-- The projected congruence–Lie homomorphism is surjective over a Henselian base. -/
theorem truncatedCongruenceLieSurjectivity : TruncatedCongruenceLieSurjectivityStatement.{u} := by
  intro R K _ _ _ _ _ _ G _ M N hN n m hnm hm hL q
  obtain ⟨y, hy⟩ := Submodule.factor_surjective (Submodule.comap_mono hL)
    (Multiplicative.toAdd q)
  obtain ⟨g, hg⟩ := N.congruenceLieHom_surjective hN hnm hm (Multiplicative.ofAdd y)
  refine ⟨g, Multiplicative.toAdd.injective ?_⟩
  rw [truncatedCongruenceLieHom_apply, hg]
  exact hy

/-- The kernel of the projected homomorphism is the level-`n` subgroup of the
denominator model, viewed inside the numerator model's level-`n` subgroup. -/
theorem truncatedCongruenceLieKernel : TruncatedCongruenceLieKernelStatement.{u} := by
  intro R K _ _ _ _ _ _ G _ M N φ hM hN n m hnm hm hL hP
  have lattice_le : M.lieLatticeAt n ≤ N.lieLatticeAt n := by
    refine Submodule.smul_mono le_rfl ?_
    intro X hX
    have h := φ.map_lieLattice_le (Submodule.mem_map_of_mem hX)
    rwa [GenericLie.map_id R] at h
  have point_val (x : M.congruenceSubgroupAt n) :
      (φ.congruenceSubgroupMap n x).val = x.val := by
    change rationalPoints.map (𝟙 G) x.val = x.val
    simp [rationalPoints.map]
  have compare (x : M.congruenceSubgroupAt n) (X : M.lieLatticeAt n)
      (hx : Multiplicative.toAdd (M.congruenceLieHom hM hnm hm x) = Submodule.Quotient.mk X) :
      Multiplicative.toAdd (N.congruenceLieHom hN hnm hm (φ.congruenceSubgroupMap n x)) =
        Submodule.Quotient.mk (Submodule.inclusion lattice_le X) := by
    calc
      _ = φ.congruenceLieQuotientMap n m (Multiplicative.toAdd (M.congruenceLieHom hM hnm hm x)) :=
        congrArg Multiplicative.toAdd
          (DFunLike.congr_fun (φ.congruenceLieHom_naturality hM hN hnm hm) x)
      _ = _ := by
        rw [hx]
        exact congrArg Submodule.Quotient.mk
          (Subtype.ext (GenericLie.map_id R (X : GenericLie R G)))
  have project_mk {g : N.congruenceSubgroupAt n} {X : N.lieLatticeAt n}
      (hg : Multiplicative.toAdd (N.congruenceLieHom hN hnm hm g) = Submodule.Quotient.mk X) :
      truncatedCongruenceLieHom hN hnm hm hL g = 1 ↔ (X : GenericLie R G) ∈ M.lieLatticeAt n := by
    rw [← Multiplicative.toAdd.injective.eq_iff, truncatedCongruenceLieHom_apply, hg]
    change (Submodule.Quotient.mk X : N.truncatedCongruenceLieQuotient M n) = 0 ↔ _
    exact Submodule.Quotient.mk_eq_zero _
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro hg
    obtain ⟨X, hX⟩ := Submodule.Quotient.mk_surjective _
      (Multiplicative.toAdd (N.congruenceLieHom hN hnm hm g))
    let Y : M.lieLatticeAt n := ⟨X.val, (project_mk hX.symm).mp hg⟩
    obtain ⟨x, hx⟩ := M.congruenceLieHom_surjective hM hnm hm
      (Multiplicative.ofAdd (Submodule.Quotient.mk Y : M.congruenceLieQuotient n m))
    have hsame : N.congruenceLieHom hN hnm hm g =
        N.congruenceLieHom hN hnm hm (φ.congruenceSubgroupMap n x) :=
      Multiplicative.toAdd.injective
        (hX.symm.trans (compare x Y (congrArg Multiplicative.toAdd hx)).symm)
    have hmem : g * (φ.congruenceSubgroupMap n x)⁻¹ ∈ (N.congruenceLieHom hN hnm hm).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hsame, mul_inv_cancel]
    rw [N.congruenceLieHom_ker hN hnm hm, Subgroup.mem_subgroupOf] at hmem
    have hdiff : g.val * x.val⁻¹ ∈ M.congruenceSubgroupAt n := by
      have h := hP hmem
      change g.val * (φ.congruenceSubgroupMap n x).val⁻¹ ∈ M.congruenceSubgroupAt n at h
      rwa [point_val] at h
    simpa only [inv_mul_cancel_right] using (M.congruenceSubgroupAt n).mul_mem hdiff x.property
  · intro hg
    let x : M.congruenceSubgroupAt n := ⟨g.val, hg⟩
    have hx : φ.congruenceSubgroupMap n x = g := Subtype.ext (point_val x)
    obtain ⟨X, hX⟩ := Submodule.Quotient.mk_surjective _
      (Multiplicative.toAdd (M.congruenceLieHom hM hnm hm x))
    rw [← hx]
    exact (project_mk (compare x X hX.symm)).mpr X.property

section MaximalUnramified

attribute [local instance] congruenceLieFixedFieldIntegerAlgebra
  congruenceLieFixedFieldScalarTower congruenceLieFixedFieldLocalHom
  congruenceLieBaseChangedAffineHom

set_option maxRecDepth 1200 in
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The projected congruence–Lie homomorphism commutes with extension to the
separable inertia fixed field. -/
theorem truncatedCongruenceLieUnramifiedCompatibility :
    TruncatedCongruenceLieUnramifiedCompatibilityStatement.{u} := by
  intro F _ _ _ _ G _ M N hN n m hnm hm hL hLK
  let project : Multiplicative (N.congruenceLieQuotient n m) →*
      Multiplicative (N.truncatedCongruenceLieQuotient M n) :=
    (Submodule.factor (Submodule.comap_mono hL)).toAddMonoidHom.toMultiplicative
  let projectK : Multiplicative (N.baseChangeUnramified.congruenceLieQuotient n m) →*
      Multiplicative (N.baseChangeUnramified.truncatedCongruenceLieQuotient M.baseChangeUnramified n) :=
    (Submodule.factor (Submodule.comap_mono hLK)).toAddMonoidHom.toMultiplicative
  let extend := (N.unramifiedCongruenceLieQuotientMap n m).toAddMonoidHom.toMultiplicative
  let extendTruncated :=
    (N.unramifiedTruncatedCongruenceLieQuotientMap M n).toAddMonoidHom.toMultiplicative
  have commuteOnQuotient (q : N.congruenceLieQuotient n m) :
      (projectK.comp extend) (Multiplicative.ofAdd q) =
        (extendTruncated.comp project) (Multiplicative.ofAdd q) :=
    Submodule.Quotient.induction_on _ q (fun _ => rfl)
  have commute : projectK.comp extend = extendTruncated.comp project :=
    MonoidHom.ext fun q => commuteOnQuotient (Multiplicative.toAdd q)
  let compare := N.congruenceLieHom hN hnm hm
  let compareK := N.baseChangeUnramified.congruenceLieHom
    (N.isSmooth_baseChange (fixedFieldIntegers F) (inertiaFixedField F) hN) hnm hm
  let extendPoints := N.unramifiedCongruenceSubgroupExtend n
  have naturality : compareK.comp extendPoints = extend.comp compare := by
    dsimp only [compareK, extendPoints, extend, compare]
    exact congruenceLieUnramifiedCompatibility F G N hN n m hnm hm
  change (projectK.comp compareK).comp extendPoints = extendTruncated.comp (project.comp compare)
  calc
    _ = projectK.comp (compareK.comp extendPoints) :=
      MonoidHom.comp_assoc extendPoints compareK projectK
    _ = projectK.comp (extend.comp compare) := congrArg projectK.comp naturality
    _ = (projectK.comp extend).comp compare := (MonoidHom.comp_assoc compare extend projectK).symm
    _ = (extendTruncated.comp project).comp compare := congrArg (fun f => f.comp compare) commute
    _ = _ := MonoidHom.comp_assoc compare project extendTruncated

end MaximalUnramified

/-- Surjectivity, the denominator subgroup kernel formula and compatibility with
maximal unramified base change for the two-model congruence–Lie comparison. -/
theorem truncatedCongruenceLieProperties : TruncatedCongruenceLiePropertiesStatement.{u} :=
  ⟨truncatedCongruenceLieSurjectivity, truncatedCongruenceLieKernel,
    truncatedCongruenceLieUnramifiedCompatibility⟩

end Langlands.GroupScheme.IntegralModel
