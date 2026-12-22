import Langlands.Endoscopy.SimultaneousTransfer.NormCocharacter
import Langlands.GroupScheme.Absolute.RationalSubgroupContainment
import Langlands.GroupScheme.Absolute.StronglyRegularGroupOpen
import Langlands.GroupScheme.Torus.DiagonalizableSmoothConnectedCriteriaProof
import Langlands.GroupScheme.Torus.MultiplicativeTypeSubgroups
import Langlands.GroupScheme.CommutativeSubquotients
import Langlands.GroupScheme.FixedActionEqualizer

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.MonoidalCategory AlgebraicGeometry Topology TopologicalSpace
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer.NormChart
open Langlands.GroupScheme FiniteOrderStableTorusReduction
open private exists_point_lift_in_open from Langlands.GroupScheme.Absolute.StronglyRegularGroupOpen

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}
  (N : NormChart α θ)

private theorem torus_of_connected {A T : GroupScheme (Spec (CommRingCat.of K))}
    [ConnectedSpace A.X.left] [Smooth A.X.hom] (j : A ⟶ T) (hj : IsClosedSubgroup j)
    (ht : IsSplitTorus T) : IsTorus A := by
  classical
  obtain ⟨Λ, _, _, ⟨e⟩⟩ := exists_diagonalizableIso_of_isClosedSubgroup_splitTorus ht j hj
  have : IsIso e.hom.hom.hom.left :=
    inferInstanceAs (IsIso (((Grp.forget (Over _)) ⋙ Over.forget _).map e.hom))
  have : IsIso e.inv.hom.hom.left :=
    inferInstanceAs (IsIso (((Grp.forget (Over _)) ⋙ Over.forget _).map e.inv))
  obtain ⟨p, hp⟩ := ExpChar.exists K
  have : Module.Free ℤ Λ := by
    apply (Diagonalizable.diagonalizableSmoothConnectedCriteria K p Λ).2.2.mp
    refine ⟨?_, e.hom.hom.hom.left.surjective.connectedSpace e.hom.hom.hom.left.continuous⟩
    rw [← Over.w e.inv.hom.hom]
    infer_instance
  have : Module.Finite ℤ Λ := Module.Finite.iff_addGroup_fg.mpr inferInstance
  exact IsTorus.of_iso e
    (Diagonalizable.isSplitTorus _ (Module.Free.chooseBasis ℤ Λ).equivFun.toAddEquiv).isTorus

/-- Containment of the geometric fixed points in the pinned torus gives
a regular model, even if the fixed group is disconnected. -/
theorem regular_of_fixed [CharZero K] [IsAlgClosed K] (t : rationalPoints N.P.torus.toGrp)
    (h : ∀ g : rationalPoints G, rationalPoints.map (adjointAt α (N.sourceT t * N.e)).hom g = g →
      ∃ s, N.sourceT s = g) : Nonempty (RegularModel α (N.sourceT t * N.e)) := by
  have : Smooth G.X.hom := N.P.isConnectedReductive.smooth
  obtain ⟨Z, i, hi, hc⟩ := endomorphismFixedSubgroup_isClosedRepresentable
    (adjointAt α (N.sourceT t * N.e)).hom
  have : IsAffineHom Z.X.hom := hc.isAffineHom
  have : LocallyOfFiniteType Z.X.hom := hc.locallyOfFiniteType
  have : Smooth Z.X.hom := affineCartierSmooth K Z inferInstance inferInstance
  have : IsReduced Z.X.left := AffineCartierSmoothProof.isReduced Z
  have hj := N.P.isMaximalTorus.2.1
  obtain ⟨a, ha⟩ := SubgroupFunctor.exists_factor_of_algClosed_points (i := i) hj (by
    intro g hg
    rw [hi.2, mem_endomorphismFixedSubgroup] at hg
    exact SubgroupFunctor.mem_range.mpr (h g hg))
  have : IsClosedImmersion N.P.inclusion.hom.hom.left := hj
  have ha' : IsClosedSubgroup a := by
    have : IsClosedImmersion (a.hom.hom.left ≫ N.P.inclusion.hom.hom.left) := by
      rw [← Over.comp_left, ← Grp.comp_hom_hom, ha]
      exact hc
    exact IsClosedImmersion.of_comp a.hom.hom.left N.P.inclusion.hom.hom.left
  have : Mono a.hom.hom := ha'.mono_overHom
  exact ⟨{ semisimple := N.semisimple t, Z := Z, i := i, represents := hi
           commutative := isCommMonObj_of_mono a
           torus := torus_of_connected _ ((IdentityComponent.isClosedSubgroup_identityComponentι Z).comp ha')
             N.P.isSplitTorus }⟩

local notation "P" => N.P.torus.X ⊗ G.X

private def action : P ⟶ G.X :=
  let t := fst N.P.torus.X G.X ≫ N.P.inclusion.hom.hom
  t * (snd N.P.torus.X G.X ≫ N.a.groupIso.hom.hom.hom) * t⁻¹

private theorem action_apply (p : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ P) :
    p ≫ N.action = rationalPoints.map
      (adjointAt α (N.sourceT (p ≫ fst N.P.torus.X G.X) * N.e)).hom (p ≫ snd N.P.torus.X G.X) := by
  rw [N.adjoint_translate, rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc,
    comp_innerIso_hom, constantPoint_base]
  simp only [action, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc]
  rfl

/-- Pairs consisting of a torus parameter and a fixed element of the
corresponding twisted adjoint automorphism. -/
def fixedPairs : Over (Spec (CommRingCat.of K)) :=
  equalizer N.action (snd N.P.torus.X G.X)

private def incl : N.fixedPairs ⟶ P := equalizer.ι _ _
private def parameter : N.fixedPairs ⟶ N.P.torus.X := N.incl ≫ fst _ _
private def element : N.fixedPairs ⟶ G.X := N.incl ≫ snd _ _

private theorem fixed (p : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ N.fixedPairs) :
    rationalPoints.map (adjointAt α (N.sourceT (p ≫ N.parameter) * N.e)).hom (p ≫ N.element) =
      p ≫ N.element := by
  rw [parameter, element, ← Category.assoc, ← Category.assoc, ← N.action_apply,
    Category.assoc, Category.assoc, incl, equalizer.condition]

variable [IsAlgClosed K]

private theorem lift_point {X Y : Over (Spec (CommRingCat.of K))} (f : X ⟶ Y)
    [LocallyOfFiniteType f.left] {U : Set X.left} (ho : IsOpen U)
    (y : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ Y)
    (hy : y.left (IsLocalRing.closedPoint K) ∈ f.left '' U) :
    ∃ x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ X, x ≫ f = y ∧
      x.left (IsLocalRing.closedPoint K) ∈ U := by
  obtain ⟨z, hz, hzu⟩ := exists_point_lift_in_open f.left U ho y.left hy
  have hb : z ≫ X.hom = 𝟙 _ := by
    rw [← Over.w f, ← Category.assoc, hz, Over.w y]
    rfl
  exact ⟨Over.homMk z hb, Over.OverMorphism.ext hz, hzu ⟨_, rfl⟩⟩

private theorem in_torus (g : rationalPoints G) :
    g.left (IsLocalRing.closedPoint K) ∈ Set.range N.P.inclusion.hom.hom.left ↔
      ∃ s, N.sourceT s = g := by
  have : IsClosedImmersion N.P.inclusion.hom.hom.left := N.P.isMaximalTorus.2.1
  constructor
  · intro hg
    obtain ⟨s, hs, -⟩ := lift_point N.P.inclusion.hom.hom isOpen_univ g
      (by rw [Set.image_univ]; exact hg)
    exact ⟨s, hs⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s.left (IsLocalRing.closedPoint K), rfl⟩

/-- The exceptional parameters admitting a geometric fixed element
outside the pinned torus form the geometric points of a constructible set. -/
theorem bad_constructible :
    ∃ C : Set N.P.torus.X.left, IsConstructible C ∧ ∀ t : rationalPoints N.P.torus.toGrp,
      t.left (IsLocalRing.closedPoint K) ∈ C ↔ ∃ g : rationalPoints G,
        rationalPoints.map (adjointAt α (N.sourceT t * N.e)).hom g = g ∧ ¬ ∃ s, N.sourceT s = g := by
  let T := N.P.torus
  have : Smooth G.X.hom := N.P.isConnectedReductive.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth T.X.hom := N.P.isMaximalTorus.1.smooth
  have : IsAffine T.X.left := isAffine_of_isAffineHom T.X.hom
  have : IsLocallyNoetherian T.X.left := LocallyOfFiniteType.isLocallyNoetherian T.X.hom
  have : IsAffine (P).left := inferInstanceAs (IsAffine (pullback T.X.hom G.X.hom))
  have : IsClosedImmersion N.incl.left := isClosedImmersion_equalizer_ι_left _ _
  have : IsAffine N.fixedPairs.left := isAffine_of_isAffineHom N.incl.left
  have : Smooth (fst T.X G.X).left := inferInstanceAs (Smooth (pullback.fst T.X.hom G.X.hom))
  have : LocallyOfFiniteType N.parameter.left := by
    rw [parameter, Over.comp_left]
    infer_instance
  have : IsLocallyNoetherian N.fixedPairs.left := LocallyOfFiniteType.isLocallyNoetherian N.parameter.left
  have : IsNoetherian N.fixedPairs.left := AlgebraicGeometry.IsNoetherian.mk
  have : IsClosedImmersion N.P.inclusion.hom.hom.left := N.P.isMaximalTorus.2.1
  let D := N.element.left ⁻¹' (Set.range N.P.inclusion.hom.hom.left)ᶜ
  have ho : IsOpen D := N.P.inclusion.hom.hom.left.isClosedEmbedding.isClosed_range.isOpen_compl.preimage
    N.element.left.continuous
  refine ⟨N.parameter.left '' D,
    N.parameter.left.isConstructible_image ((NoetherianSpace.isCompact D).isConstructible ho), ?_⟩
  intro t
  constructor
  · intro ht
    obtain ⟨p, hp, hD⟩ := lift_point N.parameter ho t ht
    have he := N.fixed p
    rw [hp] at he
    exact ⟨p ≫ N.element, he, fun h => hD ((N.in_torus _).mpr h)⟩
  · rintro ⟨g, hg, hne⟩
    let q := lift t g
    have hq : q ≫ N.action = q ≫ snd T.X G.X := by
      rw [N.action_apply]
      simpa only [q, T, lift_fst, lift_snd] using hg
    let p : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ N.fixedPairs := equalizer.lift q hq
    have hp : p ≫ N.incl = q := equalizer.lift_ι _ _
    have ht : p ≫ N.parameter = t := by rw [parameter, ← Category.assoc, hp]; exact lift_fst _ _
    have he : p ≫ N.element = g := by rw [element, ← Category.assoc, hp]; exact lift_snd _ _
    refine ⟨p.left (IsLocalRing.closedPoint K), ?_, ?_⟩
    · change N.element.left (p.left (IsLocalRing.closedPoint K)) ∉ Set.range N.P.inclusion.hom.hom.left
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, he, N.in_torus]
      exact hne
    · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ht]

end Langlands.Endoscopy.SimultaneousTransfer.NormChart
