import Langlands.Endoscopy.Weighted.FacetCoverRootPairs
import Langlands.GroupScheme.Rational.DerivedCoverNormalizerLift
import Langlands.GroupScheme.Torus.MaximalSplitComparison
import Langlands.GroupScheme.Rational.SplitTorusRationalDetection
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof

/-! # Normalizer words in normalized root pairs -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.CoverConstruction

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GeometricLie
open GroupScheme.LocalSplitCell GroupScheme.LinkedRootParametrization
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 14000

attribute [local instance] Facet.affineBaseChange

section Split
variable {E : Type u} [Field E] {G : GroupScheme (Spec (CommRingCat.of E))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

/-- One-sided containment on points suffices over an infinite field. -/
private theorem normalizes [Infinite E] (n : rationalPoints G)
    (hn : ∀ s, ∃ t, n * rationalPoints.map p.inclusion s * n⁻¹ = rationalPoints.map p.inclusion t) :
    n ∈ normalizerPoints p.inclusion := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  obtain ⟨l, hl⟩ := p.isSplitTorus.exists_factor_of_kpoints p.inclusion.hom.hom
      (p.inclusion ≫ (G.innerIso n).hom).hom.hom (by
    intro x
    obtain ⟨y, hy⟩ := hn x
    refine ⟨y, ?_⟩
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self]
    exact hy.symm)
  apply (p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus).mem_normalizerPoints_of_commute_conjugate n
  intro U x y
  rw [← hl, ← Category.assoc]
  have h := congrArg (fun w : U ⟶ p.torus.X => w ≫ p.inclusion.hom.hom)
    (Commute.all (x ≫ l) y).eq
  exact (commute_iff_eq _ _).mpr (by simpa only [MonObj.mul_comp] using h)

private def representative {a : p.rootIndex} (Y : Pair p a) : normalizerPoints p.inclusion :=
  ⟨word Y, Y.isOppositeFactorPair_xpPoint_one.2.2⟩

private theorem generate_split {I : Type i} (e : p.rootIndex ≃ I)
    (Y : ∀ a : I, Pair p (e.symm a)) (n : normalizerPoints p.inclusion) :
    ∃ l : List I, (n : rationalPoints G) * (l.map fun a => word (Y a)).prod⁻¹ ∈
      (rationalPoints.map p.inclusion).range := by
  have : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  let r (a : I) := representative p (Y a)
  have hw (a : I) : weylAction p.inclusion (r a) = p.rootDatum.reflection (e.symm a) :=
    p.oppositeFactorPair_weylAction (e.symm a) ((Y a).xpPoint_mem 1)
      ((Y a).xpPoint_ne_one one_ne_zero) (Y a).isOppositeFactorPair_xpPoint_one
  obtain ⟨himage, hker⟩ := Langlands.GroupScheme.weylGroup E G p.isConnectedReductive p.torus
    p.isSplitTorus p.inclusion p.isMaximalTorus p.rootIndex p.rootDatum p.isRootDatum
  have hmem : weylAction p.inclusion n ∈ weylImage p.inclusion := ⟨n, rfl⟩
  rw [himage] at hmem
  obtain ⟨w, hW, hwe⟩ := Subgroup.mem_map.mp hmem
  have hword : ∀ w ∈ p.rootDatum.weylGroup, ∃ l : List I,
      weylAction p.inclusion (l.map r).prod = RootPairing.Equiv.weightHom p.rootDatum w := by
    intro w hw'
    induction hw' using RootPairing.weylGroup.induction with
    | mem j =>
      refine ⟨[e j], ?_⟩
      rw [List.map_singleton, List.prod_singleton, hw, Equiv.symm_apply_apply]
      exact (RootPairing.Equiv.reflection_weightEquiv _ j).symm
    | one => exact ⟨[], by rw [List.map_nil, List.prod_nil, map_one, map_one]⟩
    | mul a b _ _ ia ib =>
      obtain ⟨l, hl⟩ := ia
      obtain ⟨m, hm⟩ := ib
      exact ⟨l ++ m, by rw [List.map_append, List.prod_append, map_mul, hl, hm, map_mul]⟩
  obtain ⟨l, hl⟩ := hword w hW
  refine ⟨l, ?_⟩
  have hk : n * (l.map r).prod⁻¹ ∈ (weylAction p.inclusion).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hl, hwe, mul_inv_cancel]
  rw [hker] at hk
  have hc := centralizerPoints_le_torusCentralizer p.inclusion
    (show ((n * (l.map r).prod⁻¹ : normalizerPoints p.inclusion) : rationalPoints G) ∈
      centralizerPoints p.inclusion from hk)
  rw [maximalTorusCentralizer E G p.isConnectedReductive p.torus p.inclusion p.isMaximalTorus] at hc
  change (normalizerPoints p.inclusion).subtype (n * (l.map r).prod⁻¹) ∈ _ at hc
  rw [map_mul, map_inv, map_list_prod, List.map_map] at hc
  exact hc

end Split

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} (C : Chart R P)

local notation "K" => SeparableClosure F
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

theorem chart_normalizes (n : rationalPoints ((BC).obj C.G))
    (hn : ∀ s, ∃ t, chartEquiv C n * C.point s * (chartEquiv C n)⁻¹ = C.point t) :
    n ∈ normalizerPoints C.p.toSplitPinning.inclusion := by
  apply normalizes C.p.toSplitPinning n
  intro s
  obtain ⟨t, ht⟩ := hn ((ringTestSelfIso K).hom ≫ s)
  refine ⟨(ringTestSelfIso K).inv ≫ t, (chartEquiv C).injective ?_⟩
  rw [map_mul, map_mul, map_inv, chartEquiv_torus, chartEquiv_torus, Iso.hom_inv_id_assoc, ht]

variable {C} {J : GroupScheme (Spec (CommRingCat.of F))}
  {f : J ⟶ C.G} {I₀ : Type i} {β : Module.Basis I₀ ℤ (Chart.corootModule R)}
  (S : System C f β)

namespace System

/-- The projection of the representative is the chosen rank-one word in the chart. -/
theorem rotation_image (a : R) :
    onPoints f (S.rep a (rotation K)) = chartEquiv C (word (S.line a)) := by
  simp only [rotation, word, map_mul, S.pos, S.neg]

include S in
theorem generate (z : GeometricLie.Points K J)
    (hz : ∀ h, ∃ h', onPoints f z * C.point h * (onPoints f z)⁻¹ = C.point h') :
    ∃ (x : I₀ → Kˣ) (l : List R), z = S.tor x * (l.map fun a => S.rep a (rotation K)).prod := by
  let n := (chartEquiv C).symm (onPoints f z)
  have hn := chart_normalizes C n (by rwa [show chartEquiv C n = _ from MulEquiv.apply_symm_apply _ _])
  obtain ⟨l, s, hs⟩ := generate_split C.p.toSplitPinning C.L.index S.line ⟨n, hn⟩
  let L := (l.map fun a => S.rep a (rotation K)).prod
  have hL : onPoints f L = chartEquiv C (l.map fun a => word (S.line a)).prod := by
    simp only [L, map_list_prod, List.map_map, Function.comp_def, S.rotation_image]
  have ht : onPoints f (z * L⁻¹) = chartEquiv C (rationalPoints.map C.p.toSplitPinning.inclusion s) := by
    rw [map_mul, map_inv, hL, hs, map_mul, map_inv]
    exact congrArg (fun u => u * _⁻¹) (MulEquiv.apply_symm_apply _ _).symm
  obtain ⟨x, hx⟩ := S.pre _ _ ht
  exact ⟨x, l, (mul_inv_eq_iff_eq_mul.mp hx)⟩

end System
end Langlands.Endoscopy.Weighted.Facet.CoverConstruction
