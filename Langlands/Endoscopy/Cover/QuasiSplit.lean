import Langlands.Endoscopy.Cover.CompactPushout
import Langlands.Endoscopy.Cover.Presentation
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # Kaletha's two central covers on rational points of a quasi-split group -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u v r

section Output

variable {K X G C : Type*} [CommGroup K] [Group X] [Group G] [Group C]
  [TopologicalSpace K] [TopologicalSpace X] [TopologicalSpace G] [TopologicalSpace C]
  (D : GroupExtension K X G) (i : C →* X) (p : C →* G)

/-- The topological extension, its lift over the simply connected cover, and
the induced lifts to all finite covers. -/
def IsSplitCentralCover : Prop :=
  IsTopologicalGroup X ∧ T2Space X ∧ LocallyCompactSpace X ∧
  TopologicalGroup.IsSES D.inl D.rightHom ∧ Continuous i ∧ D.rightHom.comp i = p ∧
  ∃ hc : D.inl.range ≤ Subgroup.center X,
    ∀ (n : ℕ) [NeZero n] (x : K →ₜ* rootsOfUnity n ℂ),
      let E := finiteExtension D hc x
      let j := (toFinitePushout D hc x).comp i
      TopologicalGroup.IsSES E.inl E.rightHom ∧ E.inl.range ≤ Subgroup.center _ ∧
      IsCoveringMap E.rightHom ∧ Continuous j ∧ E.rightHom.comp j = p ∧
      ∀ k, toFinitePushout D hc x (D.inl k) = E.inl (x k)

/-- Change the kernel from the larger group to the pseudo-fundamental group,
preserving the lift. -/
def HasBothCovers {B : Type*} [CommGroup B] [TopologicalSpace B] (z : K →ₜ* B) : Prop :=
  IsSplitCentralCover D i p ∧ ∃ hc : D.inl.range ≤ Subgroup.center X,
    Continuous (changeKernelMap D hc z) ∧ Function.Surjective (changeKernelMap D hc z) ∧
    IsSplitCentralCover (changeKernel D hc z) ((changeKernelMap D hc z).comp i) p

end Output

section Geometry

variable (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
  (a : Choice F G)

/-- The cocharacter map from the actual simply connected preimage torus. -/
def scLatticeMap : Representation.IntertwiningMap (torusAction F K a.scTorus)
    (torusAction F K a.torus) where
  toLinearMap := a.corootMap K
  isIntertwining' δ := LinearMap.ext fun ν => (a.corootMap_galois K δ ν).symm

/-- Projection from an admissible choice to the fixed algebraic fundamental group. -/
def latticeProjection : Representation.IntertwiningMap (torusAction F K a.torus)
    (fundamentalGroupGalois F G K hG) where
  toLinearMap := (a.comparison K (chosenChoice F G hG)).comp (a.projection K)
  isIntertwining' δ := LinearMap.ext fun ν =>
    ((algebraicFundamentalGroupComparison F K G hG).1 a (chosenChoice F G hG)).2.2.2.1
      δ (a.projection K ν)

theorem latticeProjection_sc (ν : a.scLattice K) :
    latticeProjection F K G hG a (scLatticeMap F K G a ν) = 0 := by
  have hz : a.projection K (a.corootMap K ν) = 0 :=
    (Submodule.Quotient.mk_eq_zero (a.corootImage K)).mpr ⟨ν,rfl⟩
  change a.comparison K (chosenChoice F G hG) (a.projection K (a.corootMap K ν)) = _
  rw [hz,map_zero]

/-- The comparison from (2.1.2) to (2.1.1) for this maximal torus. -/
def barToPseudo : BarFundamental (scLatticeMap F K G a) →ₜ* PseudoFundamental F K G hG :=
  PontryaginDual.map (centralPair (scLatticeMap F K G a) (latticeProjection F K G hG a)
    (latticeProjection_sc F K G hG a))

/-- The chosen maximal torus belongs to a rational Borel pair. -/
def IsAdmissibleChoice : Prop :=
  ∃ (B : GroupScheme (Spec (CommRingCat.of F))) (j : B ⟶ G) (e : a.torus.toGrp ⟶ B),
    IsGeometricBorelSubgroup j ∧ e ≫ j = a.inclusion

/-- Rational points with their regular-function topology. -/
def ReductivePoints := GroupScheme.affinePoints G (CommAlgCat.of F F)

instance : Group (ReductivePoints F G) := _root_.CategoryTheory.Hom.group

/-- The simply connected derived cover on rational points. -/
def derivedPointsMap : ReductivePoints F a.cover →* ReductivePoints F G :=
  a.cover.affinePointsTarget (a.covering ≫ a.derivedInclusion) (CommAlgCat.of F F)

/-- The homomorphism from the preimage torus on rational points. -/
def scPointsMap : TorusPoints F a.scTorus →* TorusPoints F a.torus :=
  GroupScheme.affinePointsTarget a.scTorus.toGrp (CommGroupScheme.groupHom a.scToTorus) (CommAlgCat.of F F)

variable [TopologicalSpace F]

instance : TopologicalSpace (ReductivePoints F G) := by
  letI : TopologicalSpace (CommAlgCat.of F F) := inferInstanceAs (TopologicalSpace F)
  exact GroupScheme.affinePointsTopologicalSpace G (CommAlgCat.of F F)

variable {H : Type r} [Group H] [TopologicalSpace H]
  (P : TorusPresentation (TorusPoints F a.scTorus) H (ReductivePoints F G) (TorusPoints F a.torus))
  (e : ReductivePoints F a.cover ≃ₜ* P.torus.ker)

/-- Lemma 2.3.2 on the rational points of the specified algebraic groups,
with the identifications of the two factors and the topology. -/
def IsAdmissiblePresentation : Prop :=
  IsAdmissibleChoice F G a ∧ TopologicalGroup.IsSES P.row.inl P.row.rightHom ∧
  Continuous P.torus ∧ Continuous P.sectionHom ∧ Continuous P.torusMap ∧
  P.torusMap = scPointsMap F G a ∧
  (∀ t, P.row.rightHom (P.sectionHom t) =
    GroupScheme.affinePointsTarget a.torus.toGrp a.inclusion (CommAlgCat.of F F) t) ∧
  (∀ c, P.row.rightHom (e c).val = derivedPointsMap F G a c) ∧
  ∀ u, e (GroupScheme.affinePointsTarget a.scTorus.toGrp a.scInclusion (CommAlgCat.of F F) u) = P.scTorus u

/-- Apply the torus splitting to all pairs, then descend along the
presentation and change kernel to obtain the smaller cover. -/
def QuasiSplitAt (hP : IsAdmissiblePresentation F G a P e) : Prop :=
  ∀ (W : Type v) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (q : W →ₜ* (K ≃ₐ[F] K))
    (L : ordinaryCocycles (torusAction F K a.torus) q →* (TorusPoints F a.torus →ₜ* ℂˣ))
    (J : ordinaryCocycles (torusAction F K a.scTorus) q →* (TorusPoints F a.scTorus →ₜ* ℂˣ))
    (hL : IsOrdinaryTorusLLC (torusAction F K a.torus) q L)
    (hd : BoundedCochainLifting (torusAction F K a.torus) q),
    let d : TorusPoints F a.scTorus →ₜ* TorusPoints F a.torus := ⟨P.torusMap,hP.2.2.2.2.1⟩
    let f := scLatticeMap F K G a
    IsOrdinaryTorusLLC (torusAction F K a.scTorus) q J → IsNaturalTorusLLC f q L J d →
    let y := MonoidHom.id (HyperCocycle f)
    let D := familyExtension f q y L hL hd
    ∃ σ, IsTorusSplitting f q y L J d hL hd σ ∧
      ∃ hσ : D.rightHom.comp σ = P.torusMap,
        HasBothCovers (P.extension D σ hσ) ((P.scLift D σ hσ).comp e.toMonoidHom)
          (derivedPointsMap F G a) (barToPseudo F K G hG a)

/-- The two compact central covers, the lift from the simply connected
group, and finite pushouts, given the rational point presentation and
classical inputs on ordinary tori. -/
def QuasiSplitStatement : Prop :=
  ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] [IsSepClosure k E]
    [TopologicalSpace k] [IsTopologicalRing k] [T2Space k] [LocallyCompactSpace k]
    (M : GroupScheme (Spec (CommRingCat.of k))) (hM : IsQuasiSplit M) (b : Choice k M),
    Function.Surjective (barToPseudo k E M hM.isConnectedReductive b) ∧
    ∀ (H : Type r) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [T2Space H] [LocallyCompactSpace H]
      (P : TorusPresentation (TorusPoints k b.scTorus) H (ReductivePoints k M)
        (TorusPoints k b.torus)) (e : ReductivePoints k b.cover ≃ₜ* P.torus.ker)
      (hP : IsAdmissiblePresentation k M b P e),
      QuasiSplitAt.{u,v,r} k E M hM.isConnectedReductive b P e hP


end Geometry
end Langlands.Endoscopy.Cover
