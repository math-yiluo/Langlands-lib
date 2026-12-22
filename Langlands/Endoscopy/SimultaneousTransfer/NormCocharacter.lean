import Langlands.Endoscopy.SimultaneousTransfer.GeometricNorm
import Langlands.Endoscopy.SimultaneousTransfer.LeviSeparation
import Langlands.GroupScheme.Reductive.BasedAffineBorel
import Langlands.GroupScheme.Reductive.PinnedDynamicTransport
import Langlands.GroupScheme.Reductive.PinnedGeometricBorel
import Langlands.GroupScheme.FiniteOrderStableTorusReduction
import Langlands.GroupScheme.Cartan.ConjugacyDensityProof

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme BasedBorelExponent FiniteOrderStableTorusReduction

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace NormChart
variable {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}
  (N : NormChart α θ)

private theorem congr_sum (s : Finset N.P.rootIndex) (f : N.P.rootIndex → cocharacterLattice N.P.torus) :
    cocharacterLattice.congr N.a.torusIso (∑ i ∈ s, f i) =
      ∑ i ∈ s, cocharacterLattice.congr N.a.torusIso (f i) :=
  map_sum (cocharacterLattice.congr N.a.torusIso).toAddMonoidHom _ _

private theorem coroot_height (a : N.P.rootIndex) :
    N.P.base.flip.height (N.a.indexEquiv a) = N.P.base.flip.height a := by
  classical
  obtain ⟨c, -, -, hc⟩ := N.P.base.flip.exists_root_eq_sum_int a
  change N.P.rootDatum.coroot a = ∑ b ∈ N.P.base.support, c b • N.P.rootDatum.coroot b at hc
  have hroot : N.P.rootDatum.coroot (N.a.indexEquiv a) =
      ∑ b ∈ N.P.base.support, c (N.a.indexEquiv.symm b) • N.P.rootDatum.coroot b := by
    calc
      _ = cocharacterLattice.congr N.a.torusIso (N.P.rootDatum.coroot a) := (N.a.coroot_eq a).symm
      _ = ∑ b ∈ N.P.base.support, c b • N.P.rootDatum.coroot (N.a.indexEquiv b) := by
        have hz (n : ℤ) (x : cocharacterLattice N.P.torus) :
            cocharacterLattice.congr N.a.torusIso (n • x) =
              n • cocharacterLattice.congr N.a.torusIso x :=
          (cocharacterLattice.congr N.a.torusIso).toAddMonoidHom.map_zsmul n x
        rw [hc, N.congr_sum]
        exact Finset.sum_congr rfl fun b _ => by rw [hz, N.a.coroot_eq]
      _ = _ := Finset.sum_equiv N.a.indexEquiv N.a.simple_iff
        (fun b _ => by rw [Equiv.symm_apply_apply])
  rw [RootPairing.Base.height_eq_sum hroot, RootPairing.Base.height_eq_sum hc]
  exact (Finset.sum_equiv N.a.indexEquiv N.a.simple_iff
    (fun b _ => by rw [Equiv.symm_apply_apply])).symm

/-- The sum of the positive coroots in the source pinning. -/
def principal : cocharacterLattice N.P.torus := by
  letI := Fintype.ofFinite N.P.rootIndex
  exact positiveCorootSum N.P.rootDatum N.P.base

theorem principal_fixed : cocharacterLattice.congr N.a.torusIso N.principal = N.principal := by
  classical
  unfold principal positiveCorootSum Langlands.IntegralWeylVector.positiveRootSum
  rw [N.congr_sum]
  apply Finset.sum_equiv N.a.indexEquiv
  · intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, RootPairing.Base.isPos_iff]
    rw [N.coroot_height]
  · intro j _
    exact N.a.coroot_eq j

/-- The principal cocharacter has centralizer exactly the pinned torus. -/
theorem principal_centralizer :
    (Dynamic.centralizer (CommGroupScheme.groupHom N.principal ≫ N.P.inclusion)).IsRepresentedBy
      N.P.inclusion := by
  have hg : IsGenericCocharacter N.P.inclusion N.principal := by
    intro c hc
    obtain ⟨i, rfl⟩ : ∃ i, N.P.rootDatum.root i = c := by
      rw [← Set.mem_range, N.P.isRootDatum.2.1]
      exact hc
    let := Fintype.ofFinite N.P.rootIndex
    let := N.P.isReduced
    rw [← N.P.isRootDatum.1]
    exact pairing_root_positiveCorootSum_ne_zero N.P.rootDatum N.P.base i
  refine ⟨N.P.isMaximalTorus.2.1.mono_overHom, ?_⟩
  rw [genericCentralizer K G N.P.isConnectedReductive N.P.torus N.P.inclusion
    (N.P.isMaximalTorus.isMaximalSplitTorus N.P.isSplitTorus) _ hg,
    maximalTorusCentralizer K G N.P.isConnectedReductive N.P.torus N.P.inclusion N.P.isMaximalTorus]

theorem adjoint_translate (t : rationalPoints N.P.torus.toGrp) :
    (adjointAt α (N.sourceT t * N.e)).hom =
      N.a.groupIso.hom ≫ (G.innerIso (N.sourceT t)).hom := by
  rw [N.pinned, adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, innerIso_mul_hom,
    Category.assoc]

theorem torus_square (t : rationalPoints N.P.torus.toGrp) :
    N.P.inclusion ≫ (adjointAt α (N.sourceT t * N.e)).hom =
      CommGroupScheme.groupHom N.a.torusIso.hom ≫ N.P.inclusion := by
  rw [N.adjoint_translate, ← Category.assoc, N.a.square, Category.assoc,
    sourceT, rationalPoints.map_apply, ← innerIso_hom_comp, innerIso_hom_eq_id_of_comm,
    Category.id_comp]

/-- Translating the twisted origin by any point of the pinned torus
preserves the pinned Borel pair after extension of scalars. -/
theorem semisimple (t : rationalPoints N.P.torus.toGrp) :
    TwistedSemisimple α (N.sourceT t * N.e) := by
  let b := toAlgebraicClosure K
  let F := GroupScheme.baseChange b
  let T := (CommGroupScheme.baseChange b).obj N.P.torus
  let i := N.P.negativeBorelHom
  obtain ⟨j, hj⟩ := N.P.isBorelPair_negativeBorelHom.2.2
  let a := N.a.negativeBorelIso ≪≫ N.P.negativeBorel.innerIso (rationalPoints.map j t)
  let d := CartanConjugacyDensity.groupIso N.a.torusIso
  have hb : IsBorelSubgroup (F.map i) :=
    N.P.isBorelSubgroup_baseChange_negativeBorelHom (AlgebraicClosure K)
  have : Smooth G.X.hom := N.P.isConnectedReductive.smooth
  have ht : IsMaximalTorus (T := T) (F.map N.P.inclusion) :=
    (maximalTorusBaseChange K (AlgebraicClosure K) G N.P.torus N.P.inclusion
      N.P.isSplitTorus.isTorus N.P.isMaximalTorus.2.1).mp N.P.isMaximalTorus
  refine ⟨_, T, F.map i, F.map N.P.inclusion,
    ⟨hb, ht, F.map j, by rw [← Functor.map_comp, hj]⟩, F.mapIso a, F.mapIso d, ?_, ?_⟩
  · have he : i ≫ (adjointAt α (N.sourceT t * N.e)).hom = a.hom ≫ i := by
      dsimp only [a, i, Iso.trans_hom]
      rw [N.adjoint_translate, Category.assoc, innerIso_hom_comp, rationalPoints.map_apply j,
        Category.assoc, ← Grp.comp_hom_hom, hj, ← Category.assoc N.a.negativeBorelIso.hom,
        N.a.negativeBorelIso_hom_comp, Category.assoc]
      rfl
    exact (F.map_comp _ _).symm.trans ((congrArg F.map he).trans (F.map_comp _ _))
  · exact (F.map_comp _ _).symm.trans ((congrArg F.map (N.torus_square t)).trans (F.map_comp _ _))

open private genericFixed from Langlands.Endoscopy.SimultaneousTransfer.LeviSeparation

/-- On every translate of the principal one-parameter family the full
fixed subgroup lies in the torus off a finite set of parameters. -/
theorem generic_centralizer [CharZero K] (hα : FiniteGeometricOuterOrder α)
    (t : rationalPoints N.P.torus.toGrp) :
    ∀ᶠ z : rationalPoints (Gm (Spec (CommRingCat.of K))).toGrp in cofinite,
      endomorphismFixedSubgroup (adjointAt α
        (N.sourceT (rationalPoints.map (CommGroupScheme.groupHom N.principal) z * t) * N.e)).hom ≤
          SubgroupFunctor.range N.P.inclusion := by
  have : Smooth G.X.hom := N.P.isConnectedReductive.smooth
  let j := CommGroupScheme.groupHom N.principal
  have hχ : (j ≫ N.P.inclusion) ≫ (adjointAt α (N.sourceT t * N.e)).hom = j ≫ N.P.inclusion := by
    rw [Category.assoc, N.torus_square, ← N.a.square, ← Category.assoc]
    exact (N.a.cocharacter_comp N.principal).trans (by rw [N.principal_fixed])
  filter_upwards [genericFixed α hα (N.sourceT t * N.e) (j ≫ N.P.inclusion) hχ N.P.inclusion
    N.P.isMaximalTorus.2.1 N.principal_centralizer] with z hz
  rw [map_mul, mul_assoc]
  rw [rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc] at hz
  exact hz

end NormChart
end Langlands.Endoscopy.SimultaneousTransfer
