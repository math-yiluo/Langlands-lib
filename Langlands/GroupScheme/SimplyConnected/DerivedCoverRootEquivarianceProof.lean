import Langlands.GroupScheme.SimplyConnected.DerivedCoverRootEquivarianceStatement
import Langlands.GroupScheme.Reductive.SplitRootKernelCenterProof
import Langlands.GroupScheme.Torus.CharacterFaithfullyFlat
import Langlands.GroupScheme.Adjoint.ActionFaithfulness
import Langlands.GroupScheme.Rational.SteinbergRootProduct

/-! # Ambient torus equivariance of root maps of the simply connected derived cover

This file proves `SplitPinning.DerivedCoverRootEquivarianceStatement`. A point of the ambient
pinned torus is, after a flat surjective base change, the product of a point killed by every
root and the image of a point of the preimage torus. The first kind of point is central by
Conrad's Theorem 3.3.4, and the second acts through the cover.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false

namespace VectorGroup

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  {T : CommGroupScheme (Spec (CommRingCat.of k))}

/-- The conjugation law of `IsTorusEquivariant` at one point of the torus. -/
private def IsTorusEquivariantAt (i : T.toGrp ⟶ G) (x : groupScheme (CommRingCat.of k) 1 ⟶ G)
    (α : characterLattice T) (Z : Over (Spec (CommRingCat.of k))) (t : Z ⟶ T.X) : Prop :=
  ∀ c : Γ(Z.left, ⊤),
    (t ≫ i.hom.hom) * (scalarPoint (CommRingCat.of k) Z c ≫ x.hom.hom) *
        (t ≫ i.hom.hom)⁻¹ =
      scalarPoint (CommRingCat.of k) Z (charValue α Z t * c) ≫ x.hom.hom

variable {i : T.toGrp ⟶ G} {x : groupScheme (CommRingCat.of k) 1 ⟶ G}
  {α : characterLattice T} {Z : Over (Spec (CommRingCat.of k))}

/-- The pointwise law is closed under products of torus points. -/
private theorem IsTorusEquivariantAt.mul {t t' : Z ⟶ T.X} (ht : IsTorusEquivariantAt i x α Z t)
    (ht' : IsTorusEquivariantAt i x α Z t') : IsTorusEquivariantAt i x α Z (t * t') := by
  intro c
  rw [MonObj.mul_comp, charValue_mul, mul_assoc (charValue α Z t), ← ht, ← ht' c]
  group

/-- A torus point whose image is central and at which `α` is `1` satisfies the law. -/
private theorem isTorusEquivariantAt_of_mem_center {z : Z ⟶ T.X}
    (hz : z ≫ i.hom.hom ∈ (center G).carrier Z) (hα : charValue α Z z = 1) :
    IsTorusEquivariantAt i x α Z z := by
  intro c
  rw [hα, one_mul, (commute_of_mem_center hz _).eq, mul_inv_cancel_right]

end VectorGroup

section CharacterRestriction

variable {k : Type u} [Field k] {Λ : Type u} [AddCommGroup Λ]
    {T : CommGroupScheme (Spec (CommRingCat.of k))}

/-- In the diagonalizable model of a split torus, restriction along a lattice homomorphism
evaluates each character at its pullback. -/
private theorem restriction_pointCharacters (hT : IsSplitTorus T.toGrp)
    (g : Λ →+ characterLattice T) {Z : Over (Spec (CommRingCat.of k))}
    (t : Z ⟶ T.X) (l : Λ) :
    Diagonalizable.characterPointsEquiv (CommRingCat.of k) Λ Z
        (t ≫ ((Diagonalizable.splitTorusDiagonalizableIso T hT).hom ≫
          Diagonalizable.restrictMap (CommRingCat.of k) g).hom.hom) (.ofAdd l) =
      characterLattice.pointCharacters T Z t (.ofAdd (g l)) := by
  change Diagonalizable.characterPointsEquiv (CommRingCat.of k) Λ Z
    ((t ≫ (Diagonalizable.splitTorusDiagonalizableIso T hT).hom.hom.hom) ≫
      (Diagonalizable.restrictMap (CommRingCat.of k) g).hom.hom) (.ofAdd l) = _
  erw [Diagonalizable.pointsEquiv_restrictMap]
  exact congrArg (fun f => f (.ofAdd (g l)))
    (Diagonalizable.splitTorusDiagonalizableIso_points T hT Z t)

end CharacterRestriction

namespace SplitPinning.DerivedCoverPinning

variable {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
  {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h)

/-- The map from the pinned torus of the cover to the ambient pinned torus. -/
private abbrev torusMap : q.pinning.torus ⟶ p.torus :=
  q.torusIso.hom ≫ (p.derivedCoverChoice d π h).scToTorus

/-- The pinned torus of the cover maps to the ambient pinned torus over `C → D → G`. -/
private theorem inclusion_comp :
    q.pinning.inclusion ≫ π ≫ d = CommGroupScheme.groupHom q.torusMap ≫ p.inclusion := by
  rw [← q.inclusion_eq, Category.assoc]
  erw [subgroupIntersection_condition (π ≫ d) p.inclusion]
  rfl

/-- The roots of the cover are the pullbacks of the matched ambient roots. -/
private theorem comapHom_root (a : q.pinning.rootIndex) :
    characterLattice.comapHom (CommGroupScheme.groupHom q.torusMap)
        (p.rootDatum.root (q.indexEquiv a)) = q.pinning.rootDatum.root a :=
  q.root_eq a

/-- The torus maps of the two pinnings compare character values. -/
private theorem charValue_root (a : q.pinning.rootIndex) {Z : Over (Spec (CommRingCat.of k))}
    (s : Z ⟶ q.pinning.torus.X) :
    VectorGroup.charValue (q.pinning.rootDatum.root a) Z s =
      VectorGroup.charValue (p.rootDatum.root (q.indexEquiv a)) Z
        (s ≫ (CommGroupScheme.groupHom q.torusMap).hom.hom) := by
  rw [← q.root_eq a]
  simp only [VectorGroup.charValue, Category.assoc]
  rfl

variable (x : VectorGroup.groupScheme (CommRingCat.of k) 1 ⟶ C) (a : q.pinning.rootIndex)

/-- Images of points of the cover torus satisfy the ambient law. -/
private theorem isTorusEquivariantAt_torusMap
    (hx : VectorGroup.IsTorusEquivariant q.pinning.inclusion x (q.pinning.rootDatum.root a))
    {Z : Over (Spec (CommRingCat.of k))} (s : Z ⟶ q.pinning.torus.X) :
    VectorGroup.IsTorusEquivariantAt p.inclusion (x ≫ π ≫ d)
      (p.rootDatum.root (q.indexEquiv a)) Z
        (s ≫ (CommGroupScheme.groupHom q.torusMap).hom.hom) := by
  intro c
  have hsq : s ≫ (CommGroupScheme.groupHom q.torusMap).hom.hom ≫ p.inclusion.hom.hom =
      (s ≫ q.pinning.inclusion.hom.hom) ≫ (π ≫ d).hom.hom := by
    have h0 := congrArg (fun f => s ≫ f.hom.hom) q.inclusion_comp
    simpa only [Grp.comp_hom_hom, Category.assoc] using h0.symm
  rw [Category.assoc, hsq, ← q.charValue_root a s, Grp.comp_hom_hom x (π ≫ d),
    ← Category.assoc (VectorGroup.scalarPoint _ Z _), ← Category.assoc (VectorGroup.scalarPoint _ Z _),
    ← MonObj.mul_comp, ← GrpObj.inv_comp, ← MonObj.mul_comp, hx Z s c]

/-- A point of the ambient torus at which every simple root is `1` is killed by every root. -/
private theorem pointCharacters_root_of_simpleRoots {Z : Over (Spec (CommRingCat.of k))}
    (z : Z ⟶ p.torus.X)
    (hz : ∀ j ∈ p.base.support,
      characterLattice.pointCharacters p.torus Z z (.ofAdd (p.rootDatum.root j)) = 1)
    (b : p.rootIndex) :
    characterLattice.pointCharacters p.torus Z z (.ofAdd (p.rootDatum.root b)) = 1 := by
  suffices H : ∀ χ ∈ Submodule.span ℤ (p.rootDatum.root '' p.base.support),
      characterLattice.pointCharacters p.torus Z z (.ofAdd χ) = 1 from
    H _ (p.base.root_mem_span_int b)
  intro χ hχ
  induction hχ using Submodule.span_induction with
  | mem χ hχ =>
      obtain ⟨j, hj, rfl⟩ := hχ
      exact hz j hj
  | zero => exact map_one _
  | add χ ψ _ _ hχ hψ =>
      rw [ofAdd_add, map_mul, hχ, hψ, one_mul]
  | smul n χ _ hχ =>
      rw [ofAdd_zsmul, map_zpow, hχ, one_zpow]

/-- Points of the ambient torus at which every simple root is `1` have central image. -/
private theorem mem_center_of_simpleRoots {Z : Over (Spec (CommRingCat.of k))} (z : Z ⟶ p.torus.X)
    (hz : ∀ j ∈ p.base.support,
      characterLattice.pointCharacters p.torus Z z (.ofAdd (p.rootDatum.root j)) = 1) :
    z ≫ p.inclusion.hom.hom ∈ (center G).carrier Z := by
  refine (splitRootKernelCenter k G p.torus p.inclusion p.isConnectedReductive p.isSplitTorus
    p.isMaximalTorus Z _).2 ⟨z, rfl, ?_⟩
  intro β hβ
  rw [← p.isRootDatum.2.1] at hβ
  obtain ⟨b, rfl⟩ := hβ
  exact pointCharacters_root_of_simpleRoots z hz b

end SplitPinning.DerivedCoverPinning

open SplitPinning SplitPinning.DerivedCoverPinning in
/-- Equivariance for the cover torus gives equivariance for the whole ambient pinned torus
after composition with the derived cover map. -/
theorem SplitPinning.derivedCoverRootEquivariance :
    DerivedCoverRootEquivarianceStatement.{u} := by
  classical
  intro k _ G D C _ _ p d π h q a x hx Z t c
  -- The simple roots of the cover give a flat surjection onto a split torus.
  let J := q.pinning.base.support
  let gC : (J → ℤ) →+ characterLattice q.pinning.torus :=
    (Fintype.linearCombination ℤ fun j : J => q.pinning.rootDatum.root j).toAddMonoidHom
  let gG : (J → ℤ) →+ characterLattice p.torus :=
    (Fintype.linearCombination ℤ fun j : J =>
      p.rootDatum.root (q.indexEquiv j)).toAddMonoidHom
  have hgC : Function.Injective gC :=
    LinearIndependent.fintypeLinearCombination_injective q.pinning.base.linearIndepOn_root
  let eC := Diagonalizable.splitTorusDiagonalizableIso q.pinning.torus q.pinning.isSplitTorus
  let rC := Diagonalizable.restrictMap (CommRingCat.of k) gC
  let ρ := eC.hom ≫ rC
  let ambientCoordinates := (Diagonalizable.splitTorusDiagonalizableIso p.torus p.isSplitTorus).hom
    ≫ Diagonalizable.restrictMap (CommRingCat.of k) gG
  have hflat := Diagonalizable.flat_and_surjective_restrictMap (CommRingCat.of k) gC hgC
  have : Flat rC.hom.hom.left := hflat.1
  have : Surjective rC.hom.hom.left := hflat.2
  have : IsIso eC.hom.hom.hom.left := (Grp.forget _ ⋙ Over.forget _).map_isIso eC.hom
  have : Flat ρ.hom.hom.left := by
    change Flat (eC.hom.hom.hom.left ≫ rC.hom.hom.left)
    infer_instance
  have : Surjective ρ.hom.hom.left := by
    change Surjective (eC.hom.hom.hom.left ≫ rC.hom.hom.left)
    infer_instance
  refine AutomorphicAction.hom_ext_of_flat_surjective_local_lift ρ
    (t ≫ ambientCoordinates.hom.hom) _ _ ?_
  intro V b s hbs
  let sAmbient : V ⟶ p.torus.X := s ≫ (CommGroupScheme.groupHom q.torusMap).hom.hom
  let z : V ⟶ p.torus.X := (b ≫ t) * sAmbient⁻¹
  -- Every simple root of `G` is `1` at `z`.
  have hzroot : ∀ j : J, characterLattice.pointCharacters p.torus V z
      (.ofAdd (p.rootDatum.root (q.indexEquiv j))) = 1 := by
    intro j
    have hvalue := congrArg (fun w =>
      Diagonalizable.characterPointsEquiv (CommRingCat.of k) (J → ℤ) V w
        (.ofAdd (Pi.single j 1))) hbs
    simp only [← Category.assoc, ambientCoordinates, ρ, eC, rC,
      restriction_pointCharacters, gG, gC, LinearMap.toAddMonoidHom_coe,
      Fintype.linearCombination_apply_single, one_smul] at hvalue
    have hpullback : characterLattice.pointCharacters p.torus V sAmbient
        (.ofAdd (p.rootDatum.root (q.indexEquiv j))) =
        characterLattice.pointCharacters q.pinning.torus V s
          (.ofAdd (q.pinning.rootDatum.root j)) := by
      dsimp only [sAmbient]
      rw [characterLattice.pointCharacters_comp_hom, q.comapHom_root]
    simp only [z, map_mul, map_inv, MonoidHom.mul_apply, MonoidHom.inv_apply, hvalue, hpullback,
      mul_inv_cancel]
  have hsimple : ∀ j ∈ p.base.support, characterLattice.pointCharacters p.torus V z
      (.ofAdd (p.rootDatum.root j)) = 1 := by
    intro j hj
    obtain ⟨l, hl⟩ := q.simpleEquiv.surjective ⟨j, hj⟩
    have hindex : q.indexEquiv l = j := congrArg Subtype.val hl
    exact hindex ▸ hzroot l
  have hzc : z ≫ p.inclusion.hom.hom ∈ (center G).carrier V :=
    mem_center_of_simpleRoots z hsimple
  have hzα : VectorGroup.charValue (p.rootDatum.root (q.indexEquiv a)) V z = 1 := by
    have hv : VectorGroup.charValue (p.rootDatum.root (q.indexEquiv a)) V z =
        ((characterLattice.pointCharacters p.torus V z
          (.ofAdd (p.rootDatum.root (q.indexEquiv a))) : (Γ(V.left, ⊤))ˣ) : Γ(V.left, ⊤)) :=
      rfl
    rw [hv, pointCharacters_root_of_simpleRoots z hsimple, Units.val_one]
  have hlaw : VectorGroup.IsTorusEquivariantAt p.inclusion (x ≫ π ≫ d)
      (p.rootDatum.root (q.indexEquiv a)) V (b ≫ t) := by
    have hbt : b ≫ t = z * sAmbient := by simp only [z, inv_mul_cancel_right]
    rw [hbt]
    exact (VectorGroup.isTorusEquivariantAt_of_mem_center hzc hzα).mul
      (q.isTorusEquivariantAt_torusMap x a hx s)
  have hc := hlaw (b.left.appTop c)
  rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc b t,
    ← Category.assoc b, VectorGroup.scalarPoint_comp, hc,
    ← Category.assoc b (VectorGroup.scalarPoint _ Z _), VectorGroup.scalarPoint_comp, map_mul,
    VectorGroup.charValue_comp]

end Langlands.GroupScheme
