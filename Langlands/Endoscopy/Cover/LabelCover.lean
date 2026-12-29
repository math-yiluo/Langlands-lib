import Langlands.Endoscopy.Cover.LabelTransition
import Langlands.Endoscopy.Cover.GeometricLift
import Langlands.Endoscopy.Cover.GaugeInflation

/-! # Double covers of rational points from two-torsion labels -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality
open GroupScheme.AlgebraicFundamentalGroup

universe u v r s

/-- The double cover restricts to the torus double cover of the first coordinate.
The transition for a change of representative preserves both lifts. -/
def HasLabelCovers {Γ M N : Type u} [Group Γ] [TopologicalSpace Γ]
    [AddCommGroup M] [AddCommGroup N] {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
    {W : Type v} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}
    {T G C : Type r} [CommGroup T] [Group G] [Group C]
    [TopologicalSpace G] [TopologicalSpace T] [TopologicalSpace C]
    {X : Type s} [Group X] [TopologicalSpace X] (f : τ.IntertwiningMap ρ) (L : TorusInput ρ q T)
    (E : GroupExtension (BarFundamental f) X G) (hc : E.inl.range ≤ Subgroup.center _)
    (i : C →* X) (j : L.Total →* X) (c : C →* G) (d : T →* G) : Prop :=
  ∀ (p : HyperCocycle f) (hp : p ^ 2 = 1),
    let x := hyperCharacter f p hp
    let R := finiteExtension E hc x
    let a := toFinitePushout E hc x
    TopologicalGroup.IsSES R.inl R.rightHom ∧ R.inl.range ≤ Subgroup.center _ ∧
    IsCoveringMap R.rightHom ∧ Continuous (a.comp i) ∧ R.rightHom.comp (a.comp i) = c ∧
    (∃ hz : HyperCocycle.fst f p ^ 2 = 1,
      let y := signEvaluation (HyperCocycle.fst f p) hz
      ∃! g : FinitePushout L.row L.central y →ₜ* FinitePushout E hc x,
        CartesianCover R (finiteExtension L.row L.central y) d g.toMonoidHom ∧
        ∀ t, g (toFinitePushout L.row L.central y t) = a (j t)) ∧
    ∀ (p' : HyperCocycle f) (hp' : p' ^ 2 = 1), hyperClass f p = hyperClass f p' →
      let x' := hyperCharacter f p' hp'
      let R' := finiteExtension E hc x'
      let a' := toFinitePushout E hc x'
      ∃! F : FinitePushout E hc x ≃ₜ* FinitePushout E hc x',
        (∀ z, F (R.inl z) = R'.inl z) ∧
        (∀ y, R'.rightHom (F y) = R.rightHom y) ∧
        (∀ g, F (a (i g)) = a' (i g)) ∧ ∀ t, F (a (j t)) = a' (j t)

/-- One presentation and splitting for all order-dividing-two labels on the
chosen maximal torus, with the ordinary input fixed. -/
def LabelCoverAt (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    [TopologicalSpace F] [IsTopologicalRing F] (G : GroupScheme (Spec (CommRingCat.of F)))
    (a : Choice F G) {W : Type v} [Group W] [TopologicalSpace W] (q : W →ₜ* (K ≃ₐ[F] K))
    (L : TorusInput (torusAction F K a.torus) q (TorusPoints F a.torus))
    (J : TorusInput (torusAction F K a.scTorus) q (TorusPoints F a.scTorus)) : Prop :=
  let f := scLatticeMap F K G a
  let d := torusPointsHom F a.scToTorus
  let D := L.fullRow f
  ∃ (H : Type u) (_ : Group H) (_ : TopologicalSpace H),
    IsTopologicalGroup H ∧ T2Space H ∧ LocallyCompactSpace H ∧
    ∃ (P : TorusPresentation (TorusPoints F a.scTorus) H (ReductivePoints F G) (TorusPoints F a.torus))
      (e : ReductivePoints F a.cover ≃ₜ* P.torus.ker), IsAdmissiblePresentation F G a P e ∧
      ∃ σ, IsTorusSplitting f q (MonoidHom.id _) L.llc J.llc d L.ordinary L.lifting σ ∧
      ∃ hσ : D.rightHom.comp σ = P.torusMap,
        let E := P.extension D σ hσ
        let i := (P.scLift D σ hσ).comp e.toMonoidHom
        let j := (P.torusLift D σ hσ).comp
          (toFamily f q (MonoidHom.id _) L.llc L.ordinary).toMonoidHom
        ∃ hc : E.inl.range ≤ Subgroup.center _,
          HasLabelCovers f L E hc i j (derivedPointsMap F G a) (maximalInclusion F G a)

/-- The group double covers, their torus restrictions and their comparison
from a rational Borel pair and the ordinary torus correspondence. -/
def LabelCoverStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    [TopologicalSpace F] [IsTopologicalRing F] [T2Space F] [LocallyCompactSpace F]
    [SecondCountableTopology F] (G : GroupScheme (Spec (CommRingCat.of F)))
    (a : Choice F G), IsConnectedReductive G → IsAdmissibleChoice F G a →
    IsQuasiSplit G ∧ ∀ {W : Type v} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
      (q : W →ₜ* (K ≃ₐ[F] K)) (L : TorusInput (torusAction F K a.torus) q (TorusPoints F a.torus))
      (J : TorusInput (torusAction F K a.scTorus) q (TorusPoints F a.scTorus)),
      IsNaturalTorusLLC (scLatticeMap F K G a) q L.llc J.llc (torusPointsHom F a.scToTorus) →
      LabelCoverAt F K G a q L J

end Langlands.Endoscopy.Cover
