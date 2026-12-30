import Langlands.Endoscopy.Weighted.FacetSplitBoundExtension
import Langlands.Endoscopy.Weighted.FacetProjectionProof
import Langlands.Endoscopy.Weighted.FacetOriginPinning

/-! # Recovering chart root vectors from a labelled split torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj GeometricLie ValuativeRel

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 140000

attribute [local instance] rootsFinite

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {l : Type u} [Field l] [Algebra F l]

local notation "K" => SeparableClosure F

/-- The labelled torus over `l` agrees on its `l`-points with the geometric chart
torus, including the values of the characters indexed by `D.X`. -/
def Chart.MatchesTorus (C : Chart R P) (j : l →ₐ[F] K)
    {p : SplitPinning (baseChanged F l C.G)} (L : LeviCoordinates p D R) : Prop :=
  ∀ h : Lie.AffinePoints p.torus.toGrp l,
    ∃ h' : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K,
      Lie.affineMap C.G j (Lie.affineBaseChangeEquiv F l C.G l (h ≫ p.inclusion.hom.hom)) =
        C.point h' ∧ ∀ χ : D.X, j (Lie.characterValue (L.weight χ) h : l) =
          (Lie.characterValue (C.L.weight χ) h' : K)

namespace Chart.MatchesTorus

variable {p : SplitPinning (baseChanged F l C.G)}

private theorem separate (L : LeviCoordinates p D R) {χ ψ : D.X} (hne : χ ≠ ψ) :
    ∃ h : Lie.AffinePoints p.torus.toGrp l,
      (Lie.characterValue (L.weight χ) h : l) ≠ Lie.characterValue (L.weight ψ) h := by
  let : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  let : Infinite l := Infinite.of_injective _ (algebraMap F l).injective
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℤ (sub_ne_zero.mpr hne)
  obtain ⟨t, ht⟩ : ∃ t : lˣ, t ^ f χ ≠ t ^ f ψ := by
    by_contra! he
    exact hf (by rw [map_sub, FlagCore.eq_of_forall_zpow_eq he, sub_self])
  let φ : characterLattice p.torus →+ Additive lˣ :=
    { toFun := fun ξ => Additive.ofMul (t ^ f (L.weight.symm ξ))
      map_zero' := by simp
      map_add' := fun a b => by simp [zpow_add] }
  obtain ⟨h, hh⟩ := exists_torus_characterValue_eq p.isSplitTorus φ
  refine ⟨h, fun he => ht ?_⟩
  have h' := Units.ext he
  rw [hh, hh] at h'
  simpa [φ] using h'

private theorem compare {j : l →ₐ[F] K} {L : LeviCoordinates p D R}
    (hm : Chart.MatchesTorus C j L) (a : R)
    {v : Additive (lieKernel (baseChanged F l C.G) l)}
    (hv : v ∈ weightSpace p.inclusion (L.weight (D.datum.root a)))
    {H : ToralPoint D K} {z : R → K} (he : C.expand (H, z) = lieAlongEmbedding C.G j v)
    (h : Lie.AffinePoints p.torus.toGrp l) :
    (H, fun b : R => j (Lie.characterValue (L.weight (D.datum.root b)) h : l) * z b) =
      j (Lie.characterValue (L.weight (D.datum.root a)) h : l) • (H, z) := by
  obtain ⟨h', hh, hw⟩ := hm h
  have ha := mem_weightSpace.mp hv l h
  have hid : lieKernelMapLinear (baseChanged F l C.G) (Algebra.ofId (CommRingCat.of l) l) v =
      v := congrArg Additive.ofMul (lieKernelMap_id _ _)
  rw [hid] at ha
  apply C.expand.injective
  simp_rw [hw]
  rw [← C.adjoint_point_expand, map_smul, he, ← hh, ← hw, lieAlongEmbedding,
    ← adjoint_naturality, ← Lie.kernelBaseChangeLinearEquiv_adjoint, ha,
    map_smul, LinearMap.map_smulₛₗ]
  rfl

/-- Given rationality of the chart, comparison on the split torus points suffices
to descend every root vector into the prescribed root line. -/
theorem exists_root {j : l →ₐ[F] K} {L : LeviCoordinates p D R}
    (hm : Chart.MatchesTorus C j L) (hr : C.RationalOver j) (a : R) :
    ∃ v ∈ weightSpace p.inclusion (L.weight (D.datum.root a)),
      lieAlongEmbedding C.G j v = C.root a := by
  classical
  have hn : weightSpace p.inclusion (L.weight (D.datum.root a)) ≠ ⊥ := by
    have hd := SplitKillingForm.finrank_weightSpace_root p.isConnectedReductive
      p.isSplitTorus p.inclusion p.isMaximalTorus p.rootDatum p.isRootDatum (L.index.symm a)
    rw [← L.root, Equiv.apply_symm_apply] at hd
    intro h
    rw [h, finrank_bot] at hd
    exact zero_ne_one hd
  obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨X, z, he⟩ := hr.exists_coordinates v
  let H := j.toRingHom.toAddMonoidHom.toIntLinearMap.comp X
  have hH : H = 0 := by
    obtain ⟨h, hh⟩ := separate L (D.datum.ne_zero a)
    have h1 : j (Lie.characterValue (L.weight (D.datum.root a)) h : l) ≠ 1 := by
      rw [← map_one j]
      apply j.injective.ne
      simpa using hh
    have e := congrArg Prod.fst (hm.compare a hv he h)
    change H = _ • H at e
    exact (smul_eq_zero.mp (show (1 - j (Lie.characterValue (L.weight (D.datum.root a)) h : l)) •
      H = 0 by rw [sub_smul, one_smul, ← e, sub_self])).resolve_left (sub_ne_zero.mpr h1.symm)
  have hz (b : R) (hb : b ≠ a) : j (z b) = 0 := by
    obtain ⟨h, hh⟩ := separate L (χ := D.datum.root b) (ψ := D.datum.root a)
      (fun e => hb (Subtype.ext (D.datum.root.injective e)))
    have e := congrFun (congrArg Prod.snd (hm.compare a hv he h)) b
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul] at e
    exact Decidable.byContradiction fun h0 => hh (j.injective (mul_right_cancel₀ h0 e))
  have eq : lieAlongEmbedding C.G j v = j (z a) • C.root a := by
    rw [← he, show j.toRingHom.toAddMonoidHom.toIntLinearMap.comp X = 0 from hH, C.roots,
      Finset.sum_eq_single a]
    · rfl
    · intro b _ hb
      rw [hz b hb, zero_smul]
    · simp
  have ha : j (z a) ≠ 0 := by
    intro h
    apply hne
    apply lieAlongEmbedding_injective C.G j
    rw [eq, h, zero_smul, lieAlongEmbedding, LinearEquiv.map_zero, LinearMap.map_zero]
  refine ⟨(z a)⁻¹ • v, Submodule.smul_mem _ _ hv, ?_⟩
  have hs : lieAlongEmbedding C.G j ((z a)⁻¹ • v) =
      j ((z a)⁻¹) • lieAlongEmbedding C.G j v := by
    rw [lieAlongEmbedding, map_smul, LinearMap.map_smulₛₗ]
    rfl
  rw [hs, eq, smul_smul, map_inv₀, inv_mul_cancel₀ ha, one_smul]

end Chart.MatchesTorus
end Langlands.Endoscopy.Weighted.Facet
