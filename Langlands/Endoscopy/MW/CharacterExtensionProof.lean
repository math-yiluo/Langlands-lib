import Langlands.Endoscopy.MW.CharacterExtension
import Langlands.Endoscopy.MW.WeilPullbackProof
import Langlands.GroupScheme.ZExtensionExistenceProof
import Langlands.GroupScheme.ZExtensionMorphismDominationProof
import Langlands.GroupScheme.Torus.ZExtensionPointSurjectivityProof
import Langlands.GroupScheme.Derived.CocenterQuotientProof
import Langlands.AlgebraicGeometry.PointTopology.RationalPointGroups
import Langlands.AlgebraicGeometry.PointTopology.PointSecondCountabilityProof
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

/-! # Descent of a torus law through z-extensions -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Langlands.AlgebraicGeometry.PointTopology

namespace CharacterDescent

variable {F : Type} [Field F]
  {G H J : GroupScheme (Spec (CommRingCat.of F))}

private theorem points_comp (f : G ⟶ H) (g : H ⟶ J) (x : rationalPoints G) :
    rationalPoints.map (f ≫ g) x = rationalPoints.map g (rationalPoints.map f x) := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

private theorem onto (z : ZExtension G) : Function.Surjective (rationalPoints.map z.p) := by
  intro x
  obtain ⟨y, hy⟩ := zExtensionPointSurjectivity F F G z (rationalPointEquiv F G.X x)
  refine ⟨(rationalPointEquiv F z.H.X).symm y, (rationalPointEquiv F G.X).injective ?_⟩
  rw [rationalPoints.map_apply, rationalPointEquiv_natural]
  exact (congrArg (fun u : RingPoint F z.H.X F => u ≫ z.p.hom.hom)
    ((rationalPointEquiv F z.H.X).apply_symm_apply y)).trans hy

private theorem in_kernel (z : ZExtension G) {y : rationalPoints z.H}
    (hy : rationalPoints.map z.p y = 1) : ∃ x, rationalPoints.map z.i x = y := by
  have h := (mem_range_kernelι_iff z.p y).2 hy
  rw [z.isZExtension.quotient.2.2.2] at h
  exact SubgroupFunctor.mem_range.1 h

section Topology
variable [TopologicalSpace F]

private theorem continuous_comp (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (f : G ⟶ H) (χ : rationalPoints H →* ℂˣ) (hc : PointContinuous hH χ) :
    PointContinuous hG (χ.comp (rationalPoints.map f)) := by
  let := hG.isAffineHom
  let := hH.isAffineHom
  let := isAffine_of_isAffineHom G.X.hom
  let := isAffine_of_isAffineHom H.X.hom
  let := rationalPointTopology F G.X
  let := rationalPointTopology F H.X
  exact (show Continuous χ from hc).comp (continuous_rationalPointMap F f.hom.hom)

private theorem continuous_down [IsTopologicalRing F] [T2Space F] [LocallyCompactSpace F]
    [SecondCountableTopology F] (z : ZExtension G) (χ : rationalPoints G →* ℂˣ)
    (hc : PointContinuous z.isZExtension.source_reductive (χ.comp (rationalPoints.map z.p))) :
    PointContinuous z.isZExtension.target_reductive χ := by
  let := z.isZExtension.source_reductive.isAffineHom
  let := z.isZExtension.target_reductive.isAffineHom
  let := z.isZExtension.source_reductive.smooth
  let := z.isZExtension.target_reductive.smooth
  let := isAffine_of_isAffineHom z.H.X.hom
  let := isAffine_of_isAffineHom G.X.hom
  let := rationalPointTopology F z.H.X
  let := rationalPointTopology F G.X
  let : IsTopologicalGroup (rationalPoints z.H) := rationalPoint_isTopologicalGroup F z.H
  let : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let : T2Space (rationalPoints z.H) := rationalPoint_t2Space F z.H
  let : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  let : LocallyCompactSpace (rationalPoints z.H) := rationalPoint_locallyCompactSpace F z.H
  let : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  let : SecondCountableTopology (RingPoint F z.H.X F) := affineSchemePointSecondCountability F F z.H.X
  let : SecondCountableTopology (rationalPoints z.H) :=
    (rationalPointHomeomorph F z.H.X).isEmbedding.secondCountableTopology
  have hp : Continuous (rationalPoints.map z.p) := continuous_rationalPointMap F z.p.hom.hom
  have ho := (rationalPoints.map z.p).isOpenMap_of_sigmaCompact (onto z) hp
  exact (ho.isQuotientMap hp (onto z)).continuous_iff.mpr hc

end Topology

variable [CharZero F] {W : Type} [Group W] [TopologicalSpace W]
  (ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))

private theorem pull_comp (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (hJ : IsConnectedReductive J) (f : G ⟶ H) (g : H ⟶ J) a :
    pullParameter ρ hG hJ (f ≫ g) a = pullParameter ρ hG hH f (pullParameter ρ hH hJ g a) :=
  (weilPullback_spec ρ G H hG hH).2.2.1 J hJ f g a

/-- A choice of cocenter for the covering group of a z-extension. -/
private structure Reduction (z : ZExtension G) where
  D : GroupScheme (Spec (CommRingCat.of F))
  d : D ⟶ z.H
  hd : IsDerivedSubgroup d
  sc : IsSimplyConnected D
  T : CommGroupScheme (Spec (CommRingCat.of F))
  hT : IsTorus T.toGrp
  q : z.H ⟶ T.toGrp
  hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range d) q

private def reduction (z : ZExtension G) : Reduction z := by
  apply Classical.choice
  obtain ⟨D, d, hd, sc⟩ := z.isZExtension.derived_simplyConnected
  obtain ⟨T, q, -, hq, hT, -⟩ :=
    cocenterQuotientExistence F z.H D d z.isZExtension.source_reductive hd
  exact ⟨⟨D, d, hd, sc, T, hT, q, hq⟩⟩

variable {z : ZExtension G} (r : Reduction z)

private theorem comparison :
    Function.Bijective (pullParameter ρ z.isZExtension.source_reductive
      r.hT.isConnectedReductive_of_fieldSplitting r.q) ∧
    ∀ a b, SameParameter ρ (pullParameter ρ z.isZExtension.source_reductive
      r.hT.isConnectedReductive_of_fieldSplitting r.q a)
      (pullParameter ρ z.isZExtension.source_reductive
      r.hT.isConnectedReductive_of_fieldSplitting r.q b) → SameParameter ρ a b :=
  (weilPullback_spec ρ z.H G z.isZExtension.source_reductive
    z.isZExtension.target_reductive).2.2.2.2 r.D r.d r.hd r.sc r.T r.hT r.q r.hq

private def toTorus : CentralParameters ρ z.isZExtension.source_reductive ≃*
    CentralParameters ρ r.hT.isConnectedReductive_of_fieldSplitting :=
  (MulEquiv.ofBijective _ (comparison ρ r).1).symm

private theorem from_to (a) : pullParameter ρ z.isZExtension.source_reductive
    r.hT.isConnectedReductive_of_fieldSplitting r.q (toTorus ρ r a) = a :=
  (toTorus ρ r).symm_apply_apply a

variable [TopologicalSpace F] (L : TorusLaw ρ)

private def upstairs : CentralParameters ρ z.isZExtension.source_reductive →*
    (rationalPoints z.H →* ℂˣ) where
  toFun a := (L.assign r.T r.hT (toTorus ρ r a)).comp (rationalPoints.map r.q)
  map_one' := by rw [map_one, map_one]; rfl
  map_mul' a b := by rw [map_mul, map_mul]; rfl

set_option maxHeartbeats 650000 in
private theorem upstairs_pull (U : CommGroupScheme (Spec (CommRingCat.of F)))
    (hU : IsTorus U.toGrp) (f : z.H ⟶ U.toGrp) b y :
    upstairs ρ r L (pullParameter ρ z.isZExtension.source_reductive
      hU.isConnectedReductive_of_fieldSplitting f b) y = L.assign U hU b (rationalPoints.map f y) := by
  obtain ⟨g, rfl⟩ := LocalDuality.exists_factor_cocenterQuotient F
    z.isZExtension.source_reductive r.hd r.q r.hq r.hT hU f
  rw [pull_comp ρ _ r.hT.isConnectedReductive_of_fieldSplitting, points_comp]
  have e := (toTorus ρ r).apply_symm_apply (pullParameter ρ
    r.hT.isConnectedReductive_of_fieldSplitting hU.isConnectedReductive_of_fieldSplitting
    (CommGroupScheme.groupHom g) b)
  exact (congrArg (fun c => L.assign r.T r.hT c (rationalPoints.map r.q y)) e).trans
    (L.natural r.T U r.hT hU (CommGroupScheme.groupHom g) b (rationalPoints.map r.q y))

private theorem upstairs_natural {t : ZExtension H} (s : Reduction t) (f : z.H ⟶ t.H) b y :
    upstairs ρ r L (pullParameter ρ z.isZExtension.source_reductive
      t.isZExtension.source_reductive f b) y = upstairs ρ s L b (rationalPoints.map f y) := by
  have e := upstairs_pull ρ r L s.T s.hT (f ≫ s.q) (toTorus ρ s b) y
  rw [pull_comp ρ _ t.isZExtension.source_reductive, from_to, points_comp] at e
  exact e

private theorem upstairs_congr (a b) (hab : SameParameter ρ a b) :
    upstairs ρ r L a = upstairs ρ r L b := by
  have h : SameParameter ρ (toTorus ρ r a) (toTorus ρ r b) := by
    apply (comparison ρ r).2
    rwa [from_to, from_to]
  exact congrArg (fun χ => MonoidHom.comp χ (rationalPoints.map r.q))
    (L.congr _ _ _ _ h)

private theorem kills_kernel (hG : IsConnectedReductive G) (a : CentralParameters ρ hG) :
    (rationalPoints.map z.p).ker ≤ (upstairs ρ r L (pullParameter ρ
      z.isZExtension.source_reductive hG z.p a)).ker := by
  intro y hy
  obtain ⟨x, rfl⟩ := in_kernel z hy
  let hZ := z.isZExtension.induced.isTorus
  let hz := hZ.isConnectedReductive_of_fieldSplitting
  let hH := z.isZExtension.source_reductive
  let b := pullParameter ρ hH hG z.p a
  have e : pullParameter ρ hz r.hT.isConnectedReductive_of_fieldSplitting
      (z.i ≫ r.q) (toTorus ρ r b) = 1 := by
    rw [pull_comp ρ _ hH, from_to]
    unfold b
    rw [← pull_comp, z.isZExtension.inclusion_comp]
    exact (weilPullback_spec ρ z.Z.toGrp G hz hG).2.1 a
  have u := L.natural z.Z r.T hZ r.hT (z.i ≫ r.q) (toTorus ρ r b) x
  rw [e, map_one, points_comp] at u
  exact u.symm

private def down (hG : IsConnectedReductive G) (a : CentralParameters ρ hG) :
    rationalPoints G →* ℂˣ :=
  (rationalPoints.map z.p).liftOfRightInverse (Function.surjInv (onto z))
    (Function.rightInverse_surjInv (onto z)) ⟨_, kills_kernel ρ r L hG a⟩

private theorem down_apply (hG : IsConnectedReductive G) (a : CentralParameters ρ hG) y :
    down ρ r L hG a (rationalPoints.map z.p y) =
      upstairs ρ r L (pullParameter ρ z.isZExtension.source_reductive hG z.p a) y :=
  (rationalPoints.map z.p).liftOfRightInverse_comp_apply _ _ ⟨_, kills_kernel ρ r L hG a⟩ y

private def rule (hG : IsConnectedReductive G) :
    CentralParameters ρ hG →* (rationalPoints G →* ℂˣ) where
  toFun := down ρ r L hG
  map_one' := by
    apply MonoidHom.ext
    intro x
    obtain ⟨y, rfl⟩ := onto z x
    rw [down_apply, map_one, map_one]
    rfl
  map_mul' := by
    intro a b
    apply MonoidHom.ext
    intro x
    obtain ⟨y, rfl⟩ := onto z x
    rw [MonoidHom.mul_apply, down_apply, down_apply, down_apply, map_mul, map_mul]
    rfl

private theorem rule_natural (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    {t : ZExtension H} (s : Reduction t) (f : G ⟶ H) (a : CentralParameters ρ hH) x :
    rule ρ r L hG (pullParameter ρ hG hH f a) x = rule ρ s L hH a (rationalPoints.map f x) := by
  obtain ⟨w, u, v, hu, hv⟩ := zExtensionMorphismDomination F G H hG hH z t f
  obtain ⟨y, rfl⟩ := onto w x
  let hw := w.isZExtension.source_reductive
  let hz := z.isZExtension.source_reductive
  let ht := t.isZExtension.source_reductive
  have e : pullParameter ρ hw hz u
      (pullParameter ρ hz hG z.p (pullParameter ρ hG hH f a)) =
      pullParameter ρ hw ht v (pullParameter ρ ht hH t.p a) := by
    rw [← pull_comp, ← pull_comp ρ hw ht, hu, hv, pull_comp ρ hw hG]
  change down ρ r L hG _ _ = down ρ s L hH _ _
  rw [← points_comp, ← hv, points_comp, ← hu, points_comp, down_apply, down_apply,
    ← upstairs_natural ρ (reduction w) L r u, ← upstairs_natural ρ (reduction w) L s v, e]

private theorem rule_continuous [IsTopologicalRing F] [T2Space F] [LocallyCompactSpace F]
    [SecondCountableTopology F] (hG : IsConnectedReductive G) (a : CentralParameters ρ hG) :
    PointContinuous hG (rule ρ r L hG a) := by
  apply continuous_down z
  have e : (rule ρ r L hG a).comp (rationalPoints.map z.p) =
      upstairs ρ r L (pullParameter ρ z.isZExtension.source_reductive hG z.p a) :=
    MonoidHom.ext (down_apply ρ r L hG a)
  rw [e]
  exact continuous_comp _ r.hT.isConnectedReductive_of_fieldSplitting r.q _
    (L.continuous r.T r.hT (toTorus ρ r (pullParameter ρ z.isZExtension.source_reductive hG z.p a)))

private def family : CharacterFamily ρ := fun G hG =>
  rule ρ (reduction (Classical.choice (zExtensionExistence F G hG))) L hG

private theorem family_extends [IsTopologicalRing F] [T2Space F] [LocallyCompactSpace F]
    [SecondCountableTopology F] : ExtendsLaw ρ L (family ρ L) := by
  refine ⟨?_, fun G hG => rule_continuous ρ _ L hG, ?_, ?_⟩
  · intro T hT
    let hG := hT.isConnectedReductive_of_fieldSplitting
    let z := Classical.choice (zExtensionExistence F T.toGrp hG)
    apply MonoidHom.ext
    intro a
    apply MonoidHom.ext
    intro x
    obtain ⟨y, rfl⟩ := onto z x
    exact (down_apply ρ (reduction z) L hG a y).trans (upstairs_pull ρ (reduction z) L T hT z.p a y)
  · intro G hG a b hab
    let z := Classical.choice (zExtensionExistence F G hG)
    let hH := z.isZExtension.source_reductive
    have e := upstairs_congr ρ (reduction z) L _ _
      ((weilPullback_spec ρ z.H G hH hG).2.2.2.1 z.p a b hab)
    apply MonoidHom.ext
    intro x
    obtain ⟨y, rfl⟩ := onto z x
    change down ρ (reduction z) L hG a _ = down ρ (reduction z) L hG b _
    rw [down_apply, down_apply, e]
  · exact fun G H hG hH => rule_natural ρ
      (reduction (Classical.choice (zExtensionExistence F G hG))) L hG hH
      (reduction (Classical.choice (zExtensionExistence F H hH)))

private theorem formula (R : CharacterFamily ρ) (hR : ExtendsLaw ρ L R)
    (hG : IsConnectedReductive G) (a : CentralParameters ρ hG) (z : ZExtension G)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (q : z.H ⟶ T.toGrp) b (hb : pullParameter ρ z.isZExtension.source_reductive
        hT.isConnectedReductive_of_fieldSplitting q b =
      pullParameter ρ z.isZExtension.source_reductive hG z.p a) y :
    R G hG a (rationalPoints.map z.p y) = L.assign T hT b (rationalPoints.map q y) := by
  rw [← hR.2.2.2 _ _ z.isZExtension.source_reductive hG, ← hb, hR.2.2.2, hR.1 T hT]

private theorem family_unique (R : CharacterFamily ρ) (hR : ExtendsLaw ρ L R) : R = family ρ L := by
  funext G hG
  apply MonoidHom.ext
  intro a
  apply MonoidHom.ext
  intro x
  let z := Classical.choice (zExtensionExistence F G hG)
  let r := reduction z
  let c := pullParameter ρ z.isZExtension.source_reductive hG z.p a
  obtain ⟨y, rfl⟩ := onto z x
  exact (formula ρ L R hR hG a z r.T r.hT r.q _ (from_to ρ r c) y).trans
    (down_apply ρ r L hG a y).symm

end CharacterDescent

open CharacterDescent

theorem characterExtension_spec : CharacterExtensionStatement := by
  intro F _ _ _ _ _ _ _ W _ _ ρ L
  refine ⟨⟨family ρ L, family_extends ρ L, family_unique ρ L⟩, ?_⟩
  intro R hR G hG a z
  let r := reduction z
  exact ⟨⟨r.T, r.hT, r.q, _, from_to ρ r _⟩, onto z, formula ρ L R hR hG a z⟩

end Langlands.Endoscopy.MW
