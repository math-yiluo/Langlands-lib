import Langlands.Endoscopy.Cover.LocalCover
import Langlands.Endoscopy.Cover.CentralEvaluation
import Langlands.Endoscopy.Cover.CentralRestriction

/-! # The splitting character on the local group cover -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality TorusLLC Langlands.GroupTheory
open GroupScheme.AlgebraicFundamentalGroup

section
variable {F : Type} [Field F] [TopologicalSpace F] [CharZero F]
  {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  {q : W →ₜ* Gal(AlgebraicClosure F/F)} {r : Reciprocity q}
  (N : NormalizedFamily q r)
  (hd : ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
    BoundedCochainLifting (torusAction F (AlgebraicClosure F) T) q)
  (G : GroupScheme (Spec (CommRingCat.of F))) (h : IsConnectedReductive G)
  {n : ℕ} (x : PseudoFundamental F (AlgebraicClosure F) G h →ₜ* rootsOfUnity n ℂ)
  {Y : Type} [Group Y] [TopologicalSpace Y]

/-- A family of maps out of the finite covers of all the maximal tori. -/
abbrev LocalTorusMaps := ∀ b : Choice F G,
  let I := localInput N b.torus b.isMaximal.1 (hd b.torus b.isMaximal.1)
  let p := latticeProjection F (AlgebraicClosure F) G h b
  FinitePushout I.row I.central (x.comp (torusKernelHom p)) →ₜ* Y

/-- On each maximal torus the same group character has the restricted parameter.
The family of covering maps is specified before testing the parameter. -/
def HasGroupParameter (C : GroupExtension (rootsOfUnity n ℂ) Y (ReductivePoints F G))
    (a : LocalTorusMaps N hd G h x (Y := Y))
    {t : TwoCocycle (fundamentalGroupGalois F G (AlgebraicClosure F) h)}
    (u : ParameterCochain t q) (μ : GenuineCharacter C.inl) : Prop :=
  ∀ b : Choice F G,
    let I := localInput N b.torus b.isMaximal.1 (hd b.torus b.isMaximal.1)
    let p := latticeProjection F (AlgebraicClosure F) G h b
    let y := x.comp (torusKernelHom p)
    let X := finiteExtension I.row I.central y
    Represents (torusAction F (AlgebraicClosure F) b.torus) y (adjointCocycle p t) ∧
    CartesianCover C X (maximalInclusion F G b) (a b).toMonoidHom ∧
    ∃ φ : GenuineCharacter X.inl, φ.val = μ.val.comp (a b) ∧
      HasFiniteParameter X (toFinitePushout I.row I.central y) (pullParameter p u) φ
end

/-- Fix a single splitting of the presentation and, for a finite label admitting
parameters, a single family of torus maps valid for all its parameters. -/
def LocalCharacterStatement : Prop :=
  CentralEvaluationStatement.{0,0,0,0} → CentralRestrictionStatement.{0,0,0,0} →
  ∀ {F : Type} [Field F] [TopologicalSpace F] [CharZero F]
    {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    {q : W →ₜ* Gal(AlgebraicClosure F/F)} {r : Reciprocity q}
    (N : NormalizedFamily q r)
    (hd : ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
      BoundedCochainLifting (torusAction F (AlgebraicClosure F) T) q)
    (G : GroupScheme (Spec (CommRingCat.of F))) (h : IsConnectedReductive G)
    (a : Choice F G) {H : Type} [Group H] [TopologicalSpace H]
    (P : TorusPresentation (TorusPoints F a.scTorus) H (ReductivePoints F G) (TorusPoints F a.torus))
    (e : ReductivePoints F a.cover ≃ₜ* P.torus.ker) (hP : IsAdmissiblePresentation F G a P e),
    CommonCover.{0} N G h a P e hP →
    let L := localInput N a.torus a.isMaximal.1 (hd a.torus a.isMaximal.1)
    let J := localInput N a.scTorus a.scPreimage_isTorus (hd a.scTorus a.scPreimage_isTorus)
    let f := scLatticeMap F (AlgebraicClosure F) G a
    let d : TorusPoints F a.scTorus →ₜ* TorusPoints F a.torus := ⟨P.torusMap,hP.2.2.2.2.1⟩
    ∃ σ, IsTorusSplitting f q (MonoidHom.id _) L.llc J.llc d L.ordinary L.lifting σ ∧
      ∃ hσ : (L.fullRow f).rightHom.comp σ = P.torusMap,
      let E := P.extension (L.fullRow f) σ hσ
      let z := barToPseudo F (AlgebraicClosure F) G h a
      let i := (P.scLift (L.fullRow f) σ hσ).comp e.toMonoidHom
      HasBothCovers E i (derivedPointsMap F G a) z ∧
      ∃ (hc : E.inl.range ≤ Subgroup.center _) (he : (changeKernel E hc z).inl.range ≤ Subgroup.center _),
      ∀ (n : ℕ) [NeZero n] (x : PseudoFundamental F (AlgebraicClosure F) G h →ₜ* rootsOfUnity n ℂ),
        let C := finiteExtension (changeKernel E hc z) he x
        let j := (toFinitePushout (changeKernel E hc z) he x).comp (changeKernelMap E hc z)
        TopologicalGroup.IsSES C.inl C.rightHom ∧ C.inl.range ≤ Subgroup.center _ ∧
        IsCoveringMap C.rightHom ∧ Continuous (j.comp i) ∧
        C.rightHom.comp (j.comp i) = derivedPointsMap F G a ∧
        ∀ t : TwoCocycle (fundamentalGroupGalois F G (AlgebraicClosure F) h),
          Represents _ x t → Nonempty (ParameterCochain t q) →
          ∃ A : LocalTorusMaps N hd G h x (Y := FinitePushout (changeKernel E hc z) he x),
            ∀ u : ParameterCochain t q, ∃ μ : GenuineCharacter C.inl,
              (∀ y, μ.val (j (i y)) = 1) ∧ HasGroupParameter N hd G h x C A u μ

end Langlands.Endoscopy.Cover
