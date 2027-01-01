import Langlands.GroupScheme.Lie.CentralDerivedSum
import Langlands.GroupScheme.KottwitzKillingCentralizersStatement
import Langlands.GroupScheme.KottwitzKillingAssembly
import Langlands.GroupScheme.KottwitzKillingZeroWeight
import Langlands.GroupScheme.Lie.SemisimpleLieAlgebraCharZeroProof
import Langlands.GroupScheme.Lie.SubgroupTangent
import Langlands.GroupScheme.Lie.TorusCentralizer
import Mathlib.Algebra.Lie.CartanCriterion

/-! # From comparisons on covering factors to ambient Killing forms -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
namespace Langlands.GroupScheme
open KottwitzHilbert
open scoped Lie.FieldLie

namespace KillingCentralizers

variable {K : Type u} [Field K] [CharZero K]

/-- A semisimple Lie algebra is spanned by its brackets. Indeed the orthogonal
complement of the derived ideal is an abelian ideal. -/
theorem mem_bracket_span {A : Type u} [LieRing A] [LieAlgebra K A] [FiniteDimensional K A]
    [LieAlgebra.HasTrivialRadical K A] (x : A) :
    x ∈ Submodule.span K {⁅u, v⁆ | (u : A) (v : A)} := by
  let I := LieAlgebra.derivedSeries K A 1
  let J := LieIdeal.killingCompl K A I
  have hc : IsCompl I J := LieIdeal.isCompl_killingCompl I
  have : IsLieAbelian J := by
    rw [LieSubmodule.lie_abelian_iff_lie_self_eq_bot, LieSubmodule.lie_eq_bot_iff]
    intro u _ v hv
    have h : ⁅u, v⁆ ∈ I ⊓ J :=
      ⟨LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) (LieSubmodule.mem_top v), J.lie_mem hv⟩
    rwa [hc.inf_eq_bot, LieSubmodule.mem_bot] at h
  have hJ : J = ⊥ := LieAlgebra.IsKilling.ideal_eq_bot_of_isLieAbelian J
  have hI : I = ⊤ := by simpa only [hJ, sup_bot_eq] using hc.sup_eq_top
  rw [← LieAlgebra.coe_derivedSeries_one_eq]
  change x ∈ I
  rw [hI]
  exact LieSubmodule.mem_top _

open Lie.CentralDerived
variable {G M Z D : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom]
  {I : Type u} [Fintype I] (C : I → GroupScheme (Spec (CommRingCat.of K)))
  [∀ t, IsAffineHom (C t).X.hom]

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

/-- Projecting the bracket span of the whole covering group to one factor
and then mapping to the ambient Lie algebra gives the required span there. -/
theorem factor_span [IsAffineHom (pi C).X.hom] (h : IsSemisimple (pi C))
    (t : I) (f : C t ⟶ G) (x : Additive (lieKernel (C t) K)) :
    Lie.targetMapLinear f K x ∈ Submodule.span K
      {⁅Lie.targetMapLinear f K u, Lie.targetMapLinear f K v⁆ |
        (u : Additive (lieKernel (C t) K)) (v : Additive (lieKernel (C t) K))} := by
  have := h.isConnectedReductive.smooth
  have : LieAlgebra.HasTrivialRadical K (Additive (lieKernel (pi C) K)) :=
    Lie.semisimpleLieAlgebraCharZero K (pi C) h
  rw [← proj_self C t x]
  generalize Lie.targetMapLinear (piFactorInclusionHom C t) K x = y
  have hy := mem_bracket_span (K := K) y
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, b, rfl⟩ := hz
    rw [map_bracket, map_bracket]
    exact Submodule.subset_span ⟨_, _, rfl⟩
  | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul, map_smul]; exact Submodule.smul_mem _ c ha

variable {S : CommGroupScheme (Spec (CommRingCat.of K))}

omit [CharZero K] in
/-- The differential of a represented torus centralizer identifies its Lie
algebra with the ambient zero weight space. -/
theorem centralizer_equiv [IsAffineHom M.X.hom] [IsAffineHom S.toGrp.X.hom]
    (i : S.toGrp ⟶ G) (m : M ⟶ G) (hm : (torusCentralizer i).IsRepresentedBy m) :
    ∃ e : Additive (lieKernel M K) ≃ₗ[K] weightSpace i 0,
      ∀ x, (e x).val = Lie.targetMapLinear m K x := by
  have : Mono m.hom.hom := hm.1
  have he : LinearMap.range (Lie.targetMapLinear m K) = weightSpace i 0 := by
    rw [← (torusCentralizer i).lie_eq_range K m hm]
    apply Submodule.ext
    intro x
    exact Lie.mem_torusCentralizer_iff_mem_weightSpace_zero i x.toMul
  exact ⟨(LinearEquiv.ofInjective _ (Lie.targetMapLinear_injective m K)).trans
    (LinearEquiv.ofEq _ _ he), fun _ => rfl⟩

/-- The commuting summands of a centralizer, viewed inside the ambient Lie
algebra using the given homomorphisms. -/
theorem summands [IsAffineHom Z.X.hom] (i : S.toGrp ⟶ G) (m : M ⟶ G)
    (z : Z ⟶ M) (d : D ⟶ M) (p : pi C ⟶ D)
    (hS : IsSplitTorus S.toGrp) (hm : (torusCentralizer i).IsRepresentedBy m)
    (hz : IsSchemeTheoreticCenter z) (hp : IsSimplyConnectedDerivedCover d p) :
    let a := Lie.targetMapLinear (z ≫ m) K
    let f := fun t => Lie.targetMapLinear (piFactorInclusionHom C t ≫ p ≫ d ≫ m) K
    (∃ e : weightSpace i 0 ≃ₗ[K]
        (Additive (lieKernel Z K) × (∀ t, Additive (lieKernel (C t) K))),
      ∀ x, a (e x).1 + ∑ t, f t ((e x).2 t) = x.val) ∧
    (∀ t x, f t x ∈ Submodule.span K {⁅f t u, f t v⁆ |
      (u : Additive (lieKernel (C t) K)) (v : Additive (lieKernel (C t) K))}) ∧
    (∀ t x y, ⁅f t x, a y⁆ = 0) ∧
    (∀ t s, t ≠ s → ∀ x y, ⁅f t x, f s y⁆ = 0) := by
  have : IsAffineHom S.toGrp.X.hom := hS.isAffineHom
  have : IsAffineHom M.X.hom := hp.isConnectedReductive.isAffineHom
  have hC := hp.isSimplyConnectedCover.isSimplyConnected.isSemisimple
  have : IsAffineHom (pi C).X.hom := hC.isConnectedReductive.isAffineHom
  obtain ⟨⟨e, he⟩, _, hza, hcomm⟩ := Lie.centralDerivedSum C z d p hz hp
  obtain ⟨l, hl⟩ := centralizer_equiv i m hm
  have hf (t : I) (x : Additive (lieKernel (C t) K)) :
      Lie.targetMapLinear (piFactorInclusionHom C t ≫ p ≫ d ≫ m) K x =
        Lie.targetMapLinear m K (Lie.targetMapLinear (piFactorInclusionHom C t ≫ p ≫ d) K x) := by
    simpa only [Category.assoc] using map_comp (piFactorInclusionHom C t ≫ p ≫ d) m x
  refine ⟨⟨(e.trans l).symm, ?_⟩, fun t => factor_span C hC t _, ?_, ?_⟩
  · intro x
    obtain ⟨v, rfl⟩ := (e.trans l).surjective x
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply, hl, he, map_add, map_sum]
    simp only [hf, map_comp z m]
  · intro t x y
    rw [hf, map_comp z m, ← map_bracket, hza t x y, map_zero]
  · intro t s hts x y
    rw [hf, hf, ← map_bracket, hcomm t s hts x y, map_zero]

end KillingCentralizers

open KillingCentralizers

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
/-- Assemble trace comparisons of the covering factors using the actual
centralizer inclusions, then extend from the zero weights to the full spaces. -/
theorem kottwitzKillingCentralizers : KottwitzKillingCentralizersStatement.{u} := by
  intro K _ _ G H M N Z D E _ _ _ S T i j m n z w I _ C B _ _ d p e q r
    hG hH hd hS hT hm hn hz hw hp hq a b f g hcenter hfactors
  have := hG.smooth
  have := hH.smooth
  obtain ⟨⟨l, hl⟩, hfl, hzl, hcl⟩ := summands C i m z d p hS hm hz hp
  obtain ⟨⟨s, hs⟩, hfs, hzs, hcs⟩ := summands B j n w e q hT hn hw hq
  have hc := kottwitzKillingAssembly a b f g r hcenter hfactors hfl hfs hzl hzs hcl hcs
  apply kottwitzKillingZeroWeight hG hH hd hS hT i j
  simpa only [Function.comp_def, a, b, f, g, hl, hs] using hc.change l s

end Langlands.GroupScheme
