import Langlands.Endoscopy.Weighted.DynamicRadicalProof
import Langlands.Endoscopy.Weighted.ShiftCentralizerProof
import Langlands.Endoscopy.Weighted.TwistedHeight
import Langlands.Endoscopy.Weighted.UnitSpecialization
import Langlands.Endoscopy.Weighted.UniformOuterSupportProof
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProperReduction
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # The rational Levi chart for a central shift -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances
open Langlands.Endoscopy.Weighted.LogGerm
namespace Langlands.Endoscopy.Weighted.TwistedHeightData
open GMFamily Langlands.Endoscopy.Weighted.Unramified

universe t w
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {θ : G ≅ G} {U : TwistedUnit (rationalTwist θ)}
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E} {K : TwistedHeightData (rationalTwist θ) U M R a}

/-- Identify one chamber of the height data with a dynamic parabolic.
The cocharacter is fixed by the automorphism at the origin of the unit. -/
structure DynamicChart (K : TwistedHeightData (rationalTwist θ) U M R a) where
  cochar : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G
  fixed : cochar ≫ (adjointAt θ U.origin).hom = cochar
  j : rationalPoints M ≃ₜ* RationalPoint.levi cochar
  map : ∀ x, (j x).val = K.embedM x
  Q : Finset E
  chamber : Q ∈ parabolics R a
  radical : K.N Q = RationalPoint.unipotent cochar

/-- The twisted Levi over the chosen origin. -/
def incl (K : TwistedHeightData (rationalTwist θ) U M R a) (y : rationalPoints M) : rationalPoints G :=
  K.embedM y * U.origin

namespace DynamicChart
variable (P : K.DynamicChart)

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom] in
theorem left (g y : rationalPoints M) :
    K.incl ((TwistedSpace.ofAut K.θ).left g y) = (rationalTwist θ).left (P.j g).val (K.incl y) := by
  change K.embedM (g * y) * U.origin = (P.j g).val * (K.embedM y * U.origin)
  rw [P.map, map_mul, mul_assoc]

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom] in
theorem right (g y : rationalPoints M) :
    K.incl ((TwistedSpace.ofAut K.θ).right y g) = (rationalTwist θ).right (K.incl y) (P.j g).val := by
  change K.embedM (y * K.θ g) * U.origin = (K.embedM y * U.origin) * rationalPoints.mapEquiv θ (P.j g).val
  rw [P.map, map_mul, K.twist, mul_assoc, mul_assoc]
  exact congrArg (K.embedM y * ·) (DynamicRadicalProof.left_ad (rationalTwist θ) U.origin (K.embedM g))

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom] in
theorem centralizes {g : rationalPoints M} (hg : g ∈ Subgroup.center (rationalPoints M))
    (ht : K.θ g = g) (y : rationalPoints M) : (P.j g).val ∈ (rationalTwist θ).centralizer (K.incl y) := by
  have h : (TwistedSpace.ofAut K.θ).right y g = (TwistedSpace.ofAut K.θ).left g y := by
    change y * K.θ g = g * y
    rw [ht, Subgroup.mem_center_iff.mp hg y]
  change (P.j g).val⁻¹ * K.incl y * rationalPoints.mapEquiv θ (P.j g).val = K.incl y
  rw [mul_assoc]
  change (P.j g).val⁻¹ * ((rationalTwist θ).right (K.incl y) (P.j g).val) = K.incl y
  rw [← P.right, h, P.left]
  exact inv_mul_cancel_left _ _

omit [IsAffineHom G.X.hom] in
include P in
theorem topological : (TwistedSpace.ofAut K.θ).IsTopological := by
  let e := (rationalTwist θ).continuousAd (rationalTwist_isTopological θ) U.origin
  have hi : IsEmbedding K.embedM := by
    rw [show ⇑K.embedM = (fun x => (P.j x).val) from (funext P.map).symm]
    exact IsEmbedding.subtypeVal.comp P.j.toHomeomorph.isEmbedding
  apply TwistedSpace.ofAut_isTopological (θ := { toMulEquiv := K.θ, continuous_toFun := ?_, continuous_invFun := ?_ })
  · apply hi.continuous_iff.mpr
    have he : K.embedM ∘ K.θ = e ∘ K.embedM := funext K.twist
    change Continuous (K.embedM ∘ K.θ)
    rw [he]
    exact e.continuous.comp hi.continuous
  · apply hi.continuous_iff.mpr
    have he : K.embedM ∘ K.θ.symm = e.symm ∘ K.embedM := by
      funext y
      apply e.injective
      change (rationalTwist θ).ad U.origin (K.embedM (K.θ.symm y)) = e (e.symm (K.embedM y))
      rw [← K.twist, MulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]
    change Continuous (K.embedM ∘ K.θ.symm)
    rw [he]
    exact e.symm.continuous.comp hi.continuous

omit [LocallyOfFiniteType M.X.hom] in
theorem contraction : ∃ t, ContractingRadical (rationalTwist θ) K.incl (RationalPoint.unipotent P.cochar) t := by
  have had (g : rationalPoints G) : rationalPoints.map (adjointAt θ U.origin).hom g =
      (rationalTwist θ).ad U.origin g := by
    change rationalPoints.mapEquiv (adjointAt θ U.origin) g = _
    rw [mapEquiv_adjointAt_apply, mul_inv_eq_iff_eq_mul]
    exact (DynamicRadicalProof.left_ad (rationalTwist θ) U.origin g).symm
  obtain ⟨u, _, hu⟩ := dynamicContractionStatement F G P.cochar (rationalTwist θ) U.origin
    (adjointAt θ U.origin) K.incl P.j.toHomeomorph (rationalTwist_isTopological θ) had P.fixed
    (fun y => by rw [incl, ← P.map]; rfl)
  exact ⟨_, hu⟩

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom] in
theorem factor (g : rationalPoints G) : ∃ m ∈ RationalPoint.levi P.cochar,
    ∃ n ∈ RationalPoint.unipotent P.cochar, ∃ k ∈ U.K, g = m * n * k := by
  obtain ⟨m,n,hn,k,hk,hg⟩ := K.factor P.Q P.chamber g
  rw [← P.radical]
  refine ⟨_, (P.j m).property, _, K.normalizes P.Q P.chamber m⁻¹ n hn, k, hk, ?_⟩
  rw [hg, P.map, map_inv, inv_inv]
  group

variable {I : Type} [Fintype I] {S : Finset (I → ℤ)}

omit [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType G.X.hom] [Fintype I] in
/-- In this chart the shifted representative needs no change of Lie coordinates. -/
theorem representatives (b : Torus F I → rationalPoints M) :
    ShiftRepresentatives (Dynamic.centralizer P.cochar) (fun y => adjointAt θ (K.incl y))
      (fun h => G.innerIso (K.embedM (b h))) (fun h y => b h * y) := by
  intro y
  refine Eventually.of_forall fun h => ⟨LinearEquiv.refl F _, fun _ => Iff.rfl, fun X => ?_⟩
  have he : (adjointAt θ (K.incl (b h * y))).hom =
      (adjointAt θ (K.incl y)).hom ≫ (G.innerIso (K.embedM (b h))).hom := by
    rw [show K.incl (b h * y) = K.embedM (b h) * K.incl y by rw [incl, map_mul, mul_assoc, incl],
      adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, innerIso_mul_hom, Category.assoc]
  rw [he, Lie.targetMapLinear_comp]
  rfl

omit [LocallyOfFiniteType M.X.hom] in
/-- The nonzero weight tests bound the connected centralizer at the shifted
point. Constancy of equisingularity on each class gives radical isolation. -/
theorem isolation [CharZero F] {Y : Type t} (π : rationalPoints M → Y)
    (classes : ∀ x y, π x = π y →
      Equisingular (Dynamic.centralizer P.cochar) (adjointAt θ (K.incl x)) →
      Equisingular (Dynamic.centralizer P.cochar) (adjointAt θ (K.incl y)))
    (b : Torus F I → rationalPoints M)
    (weights : ShiftWeights (RingHom.id F) (Dynamic.centralizer P.cochar)
      (fun y => adjointAt θ (K.incl y)) (fun h => G.innerIso (K.embedM (b h))) S)
    (p : rationalPoints M) :
    ∀ᶠ h in 𝓝[positions F S] 1, IsolatedRadical (rationalTwist θ) K.incl
      (RationalPoint.unipotent P.cochar) π (π (b h * p)) := by
  have hc : (Dynamic.centralizer P.cochar).IsClosedRepresentable :=
    ⟨_, _, Dynamic.Affine.isRepresentedBy_centralizerHom P.cochar,
      Dynamic.Affine.isClosedSubgroup_centralizerHom P.cochar⟩
  have hs := shiftCentralizer F I F (RingHom.id F) G _ hc (rationalPoints M) S
    (fun y => adjointAt θ (K.incl y)) (fun h => G.innerIso (K.embedM (b h)))
    (fun h y => b h * y) weights (P.representatives b) p
  filter_upwards [mem_nhdsWithin_of_mem_nhds hs, self_mem_nhdsWithin] with h hh hpos
  apply dynamicIsolationStatement F G P.cochar (rationalTwist θ) K.incl π
  intro y hy
  refine ⟨adjointAt θ (K.incl y), classes _ _ hy.symm (hh hpos), ?_⟩
  intro g hg
  change rationalPoints.mapEquiv (adjointAt θ (K.incl y)) g = g
  change g⁻¹ * K.incl y * rationalPoints.mapEquiv θ g = K.incl y at hg
  rw [mul_assoc, inv_mul_eq_iff_eq_mul] at hg
  rw [mapEquiv_adjointAt_apply, hg, mul_inv_cancel_right]

end DynamicChart
end Langlands.Endoscopy.Weighted.TwistedHeightData
