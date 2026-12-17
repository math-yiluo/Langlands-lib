import Langlands.Ngo.CameralLattice

/-! # Lattice charts from evaluation on a framed cameral fibre -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

universe u v w z

namespace ToralTwist.CameralTorus

variable {K : Type u} [Field K] {X : Type u} [AddCommGroup X]
  (T : CommGroupScheme (Spec (CommRingCat.of K)))

/-- Evaluation on the basis identifies the group scheme with a split torus.
The monomial formula then recovers the evaluation at any lattice element. -/
private theorem character_chart {L : Type u} [Fintype L] [DecidableEq L]
    (d : X ≃+ (L → ℤ))
    (E : ∀ U : Over (Spec (CommRingCat.of K)),
      (U ⟶ T.X) ≃* (Multiplicative X →* (Γ(U.left, ⊤))ˣ))
    (hE : ∀ {U V : Over (Spec (CommRingCat.of K))} (m : V ⟶ U) (y : U ⟶ T.X) (χ : X),
      E V (m ≫ y) (.ofAdd χ) = Units.map m.left.appTop.hom.toMonoidHom (E U y (.ofAdd χ))) :
    IsSplitTorus T.toGrp ∧ ∃ l : X ≃ₗ[ℤ] characterLattice T,
      ∀ (U : Over (Spec (CommRingCat.of K))) (y : U ⟶ T.X) (χ : X),
        Gm.pointsEquiv _ U (y ≫ (CommGroupScheme.groupHom (l χ)).hom.hom) =
          E U y (.ofAdd χ) := by
  let M := fun U : Over (Spec (CommRingCat.of K)) => L → (Γ(U.left, ⊤))ˣ
  let p : ∀ U : Over (Spec (CommRingCat.of K)), (U ⟶ T.X) ≃* M U :=
    fun U => (E U).trans (Diagonalizable.charEquiv d _)
  have hp : ∀ {U V : Over (Spec (CommRingCat.of K))} (m : V ⟶ U) (y : U ⟶ T.X),
      p V (m ≫ y) = splitTorus.unitsRestrict L m (p U y) := by
    intro U V m y
    funext i
    exact hE m y (d.symm (Pi.single i 1))
  let e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) L :=
    isoOfPointModels M (fun m => splitTorus.unitsRestrict L m) p (splitTorus.pointsEquiv L)
      hp (fun m y => splitTorus.pointsEquiv_naturality L m y)
  let i : T ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of K)) L :=
    CommGroupScheme.isoOfGroupIso e
  refine ⟨⟨L, inferInstance, ⟨e⟩⟩, ((d.trans (splitTorus.characterLatticeEquiv K L).symm).trans
    (characterLattice.congr i).symm).toIntLinearEquiv, ?_⟩
  intro U y χ
  have hy : splitTorus.pointsEquiv L U (y ≫ (CommGroupScheme.groupHom i.hom).hom.hom) =
      p U y := isoOfPointModels_hom M (fun m => splitTorus.unitsRestrict L m) p
        (splitTorus.pointsEquiv L) hp (fun m t => splitTorus.pointsEquiv_naturality L m t) U y
  change Gm.pointsEquiv _ U (y ≫ (CommGroupScheme.groupHom
    (i.hom ≫ (splitTorus.characterLatticeEquiv K L).symm (d χ))).hom.hom) = _
  rw [comp_groupHom_comp, splitTorus.pointsEquiv_characterLatticeEquiv_symm, hy]
  exact DFunLike.congr_fun ((Diagonalizable.charEquiv d _).symm_apply_apply (E U y))
    (Multiplicative.ofAdd χ)

/-- The two perfect pairings determine the cocharacter identification dual to `l`. -/
private theorem cocharacter_chart {I : Type w} {Y : Type z} [AddCommGroup Y]
    (P : RootDatum I X Y) (hT : IsSplitTorus T.toGrp) (l : X ≃ₗ[ℤ] characterLattice T) :
    ∃ r : Y ≃ₗ[ℤ] cocharacterLattice T,
      ∀ χ ν, latticePairing T (l χ) (r ν) = P.toLinearMap χ ν := by
  have := hT.isPerfPair_latticePairing
  let r := P.flip.toPerfPair.trans
    (l.symm.dualMap.trans (latticePairing T).flip.toPerfPair.symm)
  refine ⟨r, fun χ ν => ?_⟩
  have h : (latticePairing T).flip.toPerfPair (r ν) = l.symm.dualMap (P.flip.toPerfPair ν) :=
    LinearEquiv.apply_symm_apply _ _
  simpa using LinearMap.congr_fun h (l χ)

end ToralTwist.CameralTorus

open ToralTwist ToralTwist.CameralTorus

/-- A frame and a cameral lift split the fibre and identify both integral lattices. -/
theorem cameralLattice : CameralLatticeStatement.{u,v,w,z} := by
  intro D _ S B ρ R _ X _ _ _ I _ Y _ _ _ P f a A W r c J K _ b s x
  let T := (CommGroupScheme.baseChange b).obj J.group
  let E : ∀ U : Over (Spec (CommRingCat.of K)),
      (U ⟶ T.X) ≃* (Multiplicative X →* (Γ(U.left, ⊤))ˣ) :=
    fun U => (baseChangePointsEquiv b J.group.toGrp U).trans
      (J.eval (ρ.F.map ((Over.map r).map (projection b U)).op s) (restrictLift (projection b U) x))
  have hE : ∀ {U V : Over (Spec (CommRingCat.of K))} (m : V ⟶ U) (y : U ⟶ T.X) (χ : X),
      E V (m ≫ y) (.ofAdd χ) = Units.map m.left.appTop.hom.toMonoidHom (E U y (.ofAdd χ)) := by
    intro U V m y χ
    have hm : projection b V = (Over.map b).map m ≫ projection b U :=
      Over.OverMorphism.ext (Over.w m).symm
    change J.coordinate s x (projection b V) (baseChangePointsEquiv b J.group.toGrp V (m ≫ y)) χ = _
    rw [hm, baseChangePointsEquiv_naturality, coordinate_naturality]
    rfl
  obtain ⟨hT, l, hl⟩ := character_chart T (Module.Free.chooseBasis ℤ X).equivFun.toAddEquiv E hE
  obtain ⟨q, hq⟩ := cocharacter_chart T P hT l
  exact ⟨⟨l, q, hl, hq⟩⟩

end Langlands.Ngo
