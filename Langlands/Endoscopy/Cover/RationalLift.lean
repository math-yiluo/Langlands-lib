import Langlands.Endoscopy.Cover.MaximalTorus

/-! # The maximal torus lift on rational points and its character pushouts -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality GroupTheory
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u v r l

/-- Push the source out once by the composite character. This gives the
    torus cover defined directly using the restriction of the character. -/
def DirectPushouts {K A S B E G : Type*} [CommGroup K] [Group A] [Group S] [CommGroup B]
    [Group E] [Group G] [TopologicalSpace K] [TopologicalSpace A] [TopologicalSpace S]
    [TopologicalSpace B] [TopologicalSpace E]
    (D : GroupExtension K A S) (hc : D.inl.range ≤ Subgroup.center A)
    (M : GroupExtension B E G) (p : K →ₜ* B) (d : S →* G) : Prop :=
  ∃ he : M.inl.range ≤ Subgroup.center E,
    ∀ (g : CentralPushout D hc (kernelToCenter p) →ₜ* E),
      Over (changeKernel D hc p) M (MonoidHom.id B) d g.toMonoidHom →
      ∀ (C : Type l) [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C]
        [T2Space C] [CompactSpace C] (x : B →ₜ* C),
      ∃! y : CentralPushout D hc (kernelToCenter (x.comp p)) →ₜ*
          CentralPushout M he (kernelToCenter x),
        CartesianCover (changeKernel M he x) (changeKernel D hc (x.comp p)) d y.toMonoidHom ∧
        ∀ a, y (changeKernelMap D hc (x.comp p) a) =
          changeKernelMap M he x (g (changeKernelMap D hc p a))

section
variable (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
  (a b : Choice F G)

/-- Inclusion of the second maximal torus on rational points. -/
def maximalInclusion : TorusPoints F b.torus →* ReductivePoints F G :=
  GroupScheme.affinePointsTarget b.torus.toGrp b.inclusion (CommAlgCat.of F F)

variable [TopologicalSpace F] {H : Type r} [Group H] [TopologicalSpace H]
  (P : TorusPresentation (TorusPoints F a.scTorus) H (ReductivePoints F G) (TorusPoints F a.torus))
  (e : ReductivePoints F a.cover ≃ₜ* P.torus.ker)
  (hP : IsAdmissiblePresentation F G a P e)

/-- Specialize the preimage diagram to the two geometric maximal tori and
    their maps to the same algebraic fundamental group. -/
def RationalLiftAt : Prop :=
  ∀ (W : Type v) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (q : W →ₜ* (K ≃ₐ[F] K)) (R : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsTorus R.toGrp)
    (L : TorusInput (torusAction F K a.torus) q (TorusPoints F a.torus))
    (J : TorusInput (torusAction F K a.scTorus) q (TorusPoints F a.scTorus))
    (V : TorusInput (torusAction F K R) q (TorusPoints F R))
    (I : TorusInput (torusAction F K b.torus) q (TorusPoints F b.torus)),
    let f := scLatticeMap F K G a
    let c := latticeProjection F K G hG a
    let p := latticeProjection F K G hG b
    let d := maximalInclusion F G b
    let t : TorusPoints F a.scTorus →ₜ* TorusPoints F a.torus := ⟨P.torusMap,hP.2.2.2.2.1⟩
    IsNaturalTorusLLC f q L.llc J.llc t →
    ∀ (D : PreimageTorus P d f c p L J V I),
    ∃ σ, IsTorusSplitting f q (MonoidHom.id _) L.llc J.llc t L.ordinary L.lifting σ ∧
      ∃ hσ : (L.fullRow f).rightHom.comp σ = P.torusMap,
      let E := P.extension (L.fullRow f) σ hσ
      let z := barToPseudo F K G hG a
      HasBothCovers E ((P.scLift (L.fullRow f) σ hσ).comp e.toMonoidHom)
          (derivedPointsMap F G a) z ∧
      ∃ hc : E.inl.range ≤ Subgroup.center _,
        MaximalTorusLiftAt P d f c p L J V I D σ hσ (latticeProjection_sc F K G hG a) hc ∧
        DirectPushouts.{l} I.row I.central (changeKernel E hc z) (torusKernelHom p) d

end

/-- Construction 2.7.1 and the induced covers of Remark 2.7.2 for a maximal
    torus in a quasi-split group with an admissible presentation. -/
def RationalLiftStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    [TopologicalSpace F] [IsTopologicalRing F] [T2Space F] [LocallyCompactSpace F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsQuasiSplit G) (a b : Choice F G),
    let h := hG.isConnectedReductive
    let hb := b.isMaximal.1.isConnectedReductive_of_fieldSplitting
    (pseudoFundamentalMap F K b.torus.toGrp G hb h b.inclusion).comp
      (torusKernelMap F K b.torus b.isMaximal.1) = torusKernelHom (latticeProjection F K G h b) ∧
    ∀ (H : Type r) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [T2Space H] [LocallyCompactSpace H]
      (P : TorusPresentation (TorusPoints F a.scTorus) H (ReductivePoints F G) (TorusPoints F a.torus))
      (e : ReductivePoints F a.cover ≃ₜ* P.torus.ker) (hP : IsAdmissiblePresentation F G a P e),
      RationalLiftAt.{u,v,r,l} F K G h a b P e hP

end Langlands.Endoscopy.Cover
