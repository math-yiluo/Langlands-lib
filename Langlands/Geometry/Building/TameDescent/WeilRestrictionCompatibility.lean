import Langlands.Geometry.Building.TameDescent.WeilRestrictionCentralizer
import Langlands.Geometry.Building.TameDescent.WeilRestrictionNormalizer
import Langlands.Geometry.Building.TameDescent.WeilRestrictionRoots
import Langlands.Geometry.Building.TameDescent.WeilRestrictionRootGroups
import Langlands.Geometry.Building.TameDescent.WeilRestrictionChart

/-! # Valuation compatibility for Weil restriction -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 2048

private theorem RootValuationTransport.pullback_conj
    {k l : Type u} [Field k] [Field l]
    {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {T : CommGroupScheme (Spec (CommRingCat.of l))}
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
    {G : GroupScheme (Spec (CommRingCat.of l))} [IsAffineHom G.X.hom]
    {i : S.toGrp ⟶ H} {j : T.toGrp ⟶ G}
    [Mono i.hom.hom.left] [Mono j.hom.hom.left]
    (E : RootValuationTransport i j) (d : ℝ) (hd : 0 < d)
    {ψ : RootFunctionFamily T G} {a : characterLattice S}
    {g z : rationalPoints H} {z' : rationalPoints G} {r : ℝ}
    (hz : E.points z = z')
    (hψ : ψ (E.chars a) (z'⁻¹ * E.points g * z') =
      ψ (E.chars a) (E.points g) + ((d * r : ℝ) : WithTop ℝ)) :
    E.pullback d hd ψ a (z⁻¹ * g * z) = E.pullback d hd ψ a g + (r : WithTop ℝ) := by
  rw [pullback_apply, map_mul, map_mul, map_inv, hz, hψ, rootDepthDiv_add,
    rootDepthDiv_mul, pullback_apply]

variable (k l : Type u) [Field k] [Field l] [Algebra k l] [FiniteDimensional k l]
  (G : GroupScheme (Spec (CommRingCat.of l))) [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {S : CommGroupScheme (Spec (CommRingCat.of k))}
  (i : S.toGrp ⟶ weilRestriction k l G)

local notation "b" => baseMap k l
local notation "H" => weilRestriction k l G
local notation "Sₗ" => Functor.obj (CommGroupScheme.baseChange b) S
local notation "iₗ" => weilEvaluatedTorus k l G i

variable [mi : Mono i.hom.hom.left]
  [mj : Mono (weilEvaluatedTorus k l G (S := S) i).hom.hom.left] (hS : IsSplitTorus S.toGrp)

set_option maxHeartbeats 600000 in
/-- On an evaluated split torus, Weil evaluation gives the data needed to
transport a root valuation. -/
def weilRootValuationTransport : @RootValuationTransport k l _ _ S Sₗ H _ G _ i iₗ mi mj where
  points := weilRationalPointsEquiv k l G
  chars := characterLattice.baseChangeEquiv b S hS
  cochars := splitCocharacterBaseChange (K := l) S hS
  normalizer := weilNormalizerPointsEquiv k l G i hS
  normalizer_val := weilNormalizerPointsEquiv_val k l G i hS
  root_iff := mem_relativeRoots_weilEvaluatedTorus_iff k l G i hS
  rootGroup_iff := mem_rootGroupPoints_weilEvaluatedTorus_iff k l G i
  eval_eq := eval_splitCocharacterBaseChange (K := l) S hS
  weyl_eq := @weilCharacterBaseChange_weylAction k l _ _ _ _ G _ _ S i mi mj hS
  cochars_action := @weilCocharacterBaseChange_normalizerAction k l _ _ _ _ G _ _ S i mi mj hS

local notation "E" => weilRootValuationTransport k l G i hS

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [ValuativeRel l] [TopologicalSpace l] [IsNonarchimedeanLocalField l]
  {e : ℕ} (he : IsRamificationIndex k l e) (he₀ : 0 < (e : ℝ))

include he in
set_option maxHeartbeats 600000 in
/-- The rescaled valuation pullback satisfies V6 on the downstairs split torus. -/
theorem weilPullback_isSplitTorusCompatible {ψ : RootFunctionFamily Sₗ G}
    (hψ : IsSplitTorusCompatible (S := Sₗ) iₗ (localFieldOrder l) ψ) :
    IsSplitTorusCompatible (S := S) i (localFieldOrder k) ((E).pullback e he₀ ψ) := by
  intro a ha s u hu
  let t := rationalExtend k l S.toGrp s
  have hχ : (rationalCharacters.equivCharacterLattice Sₗ).symm ((E).chars a) =
      rationalCharacters.baseChange b ((rationalCharacters.equivCharacterLattice S).symm a) := rfl
  have horder : localFieldOrder l
      (rationalCharacterEval ((rationalCharacters.equivCharacterLattice Sₗ).symm ((E).chars a)) t) =
      (e : ℝ) * localFieldOrder k
        (rationalCharacterEval ((rationalCharacters.equivCharacterLattice S).symm a) s) := by
    rw [hχ]
    exact (congrArg (localFieldOrder l) (rationalCharacterEval_extend k l S.toGrp
      ((rationalCharacters.equivCharacterLattice S).symm a) s)).trans (he _)
  apply (E).pullback_conj e he₀ (weilRationalPointsEquiv_map_torus k l G i s)
  have h := hψ ((E).chars a) (((E).root_iff a).2 ha) t ((E).points u)
    (((E).rootGroup_iff a u).2 hu)
  rw [horder, neg_mul_eq_mul_neg] at h
  exact h

variable [IsGalois k l]
  (C : CentralizerDatum i) (D : CentralizerDatum (weilEvaluatedTorus k l G i))
  (hv : IsValuationExtension k l)

include he hv in
set_option maxHeartbeats 600000 in
/-- The rescaled valuation pullback satisfies V6 on the full downstairs
centralizer. The correction scales by the ramification index. -/
theorem weilPullback_isCentralizerCompatible {ψ : RootFunctionFamily Sₗ G}
    (hψ : IsCentralizerCompatible (S := Sₗ) iₗ D.j D.s D.bijective ψ) :
    IsCentralizerCompatible (S := S) i C.j C.s C.bijective ((E).pullback e he₀ ψ) := by
  intro a ha z u hu
  let z' := rationalPoints.map (weilCentralizerMap k l G C D) (rationalExtend k l C.Z z)
  have htr : (D.translation z').toAdd = (e : ℝ) • (E).cochars (C.translation z).toAdd :=
    (weilCentralizerMap_translation k l G C D hS hv he z).symm
  apply (E).pullback_conj e he₀ (weilCentralizerMap_rational k l G C D z).symm
  have h := hψ ((E).chars a) (((E).root_iff a).2 ha) z' ((E).points u)
    (((E).rootGroup_iff a u).2 hu)
  rw [show centralizerTranslation D.s D.bijective z' = D.translation z' from rfl,
    htr, map_smul, smul_eq_mul, (E).eval_eq] at h
  exact h

end Langlands.Geometry.Building
