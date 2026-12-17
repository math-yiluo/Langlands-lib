import Langlands.Ngo.Counting.GeometricStabilizer
import Langlands.GroupScheme.FiniteFieldTorsorPoint.NeutralPointsProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.PointComponentsProof

/-! # Components and orders of geometric stabilizer points -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint GaloisPointComparison IdentityComponent
open Langlands.AlgebraicGeometry.PointTopology ActionStabilizer

universe u

/-- A compact scheme maps into only finitely many components of a locally
Noetherian scheme. -/
private theorem finite_component_range {S Y : Scheme.{u}} [CompactSpace S]
    [IsLocallyNoetherian Y] (i : S ⟶ Y) :
    Set.Finite (Set.range (fun s : S => _root_.ConnectedComponents.mk (i s))) := by
  let : DiscreteTopology (_root_.ConnectedComponents Y) := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro c
    obtain ⟨p, rfl⟩ := _root_.ConnectedComponents.surjective_coe c
    rw [← _root_.ConnectedComponents.isQuotientMap_coe.isOpen_preimage,
      connectedComponents_preimage_singleton]
    exact Langlands.AlgebraicGeometry.locallyNoetherianConnectedComponentOpen_proof Y p
  exact (isCompact_range
    (_root_.ConnectedComponents.continuous_coe.comp i.continuous)).finite_of_discrete

/-- Every element fixing `x` gives a section of the stabilizer fibre, whose
projection to the geometric group is the original geometric point. -/
private theorem finite_stabilizer_components (k : Type u) [Field k]
    (G : CommGroupScheme (Spec (CommRingCat.of k))) [LocallyOfFiniteType G.X.hom]
    {X : Over (Spec (CommRingCat.of k))} (a : SchemeAction G.toGrp X)
    (x : RingPoint k X (AlgebraicClosure k))
    (hqc : QuasiCompact (pullback.snd (stabProj a).left x.left)) :
    letI := geometricAction k G a
    Set.Finite (geometricPointComponent k G '' {h : geometricPoints k G | h • x = x}) := by
  let := geometricAction k G a
  let b := baseMap k (AlgebraicClosure k)
  have hx : x.left ≫ X.hom = b := Over.w x
  let i : pullback (stabProj a).left x.left ⟶ pullback G.X.hom b :=
    pullback.lift (pullback.fst _ _ ≫ (stabGroup a).left) (pullback.snd _ _) (by
      rw [Category.assoc, Over.w (stabGroup a), ← Over.w (stabProj a), ← Category.assoc,
        pullback.condition, Category.assoc, hx]
      rfl)
  let : CompactSpace (pullback (stabProj a).left x.left : Scheme) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd (stabProj a).left x.left)
  let : IsLocallyNoetherian (pullback G.X.hom b) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd G.X.hom b)
  apply (finite_component_range i).subset
  rintro _ ⟨g, hg, rfl⟩
  let t := stabLift a g x hg
  have ht : t.left ≫ (stabProj a).left = x.left :=
    congrArg Over.Hom.left (stabLift_stabProj a g x hg)
  let s : Spec (CommRingCat.of (AlgebraicClosure k)) ⟶ pullback (stabProj a).left x.left :=
    pullback.lift t.left (𝟙 _) (ht.trans (Category.id_comp _).symm)
  let e := baseChangeCoeffEquiv k (AlgebraicClosure k) G.toGrp
  have hs : s ≫ i = (e.symm g).left := by
    apply pullback.hom_ext
    · dsimp only [i, s]
      erw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      have h₁ : t.left ≫ (stabGroup a).left = g.left :=
        congrArg Over.Hom.left (stabLift_stabGroup a g x hg)
      erw [h₁, ← baseChangeCoeffEquiv_left k (AlgebraicClosure k) G.toGrp (e.symm g)]
      exact congrArg Over.Hom.left (e.apply_symm_apply g).symm
    · dsimp only [i, s]
      erw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
      exact (Over.w (e.symm g)).symm
  refine ⟨s (basePoint (AlgebraicClosure k)), ?_⟩
  exact congrArg (fun f : Spec (CommRingCat.of (AlgebraicClosure k)) ⟶ pullback G.X.hom b =>
    _root_.ConnectedComponents.mk (f (basePoint (AlgebraicClosure k)))) hs

/-- A stabilizer with finite image under a homomorphism with torsion kernel
consists of elements of finite order. -/
private theorem stabilizer_torsion {H B A : Type*} [Group H] [Group B] [MulAction H A]
    (c : H →* B) (hker : ∀ h, c h = 1 → IsOfFinOrder h) (x : A)
    (hfin : Set.Finite (c '' {h : H | h • x = x})) (h : H) (hh : h • x = x) :
    IsOfFinOrder h := by
  have hc : IsOfFinOrder (c h) := by
    apply finite_powers.mp
    apply hfin.subset
    intro y hy
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff y (c h)).mp hy
    exact ⟨h ^ n, (MulAction.stabilizer H x).pow_mem hh n, map_pow c h n⟩
  obtain ⟨n, hn, he⟩ := hc.exists_pow_eq_one
  exact (hker (h ^ n) ((map_pow c h n).trans he)).of_pow hn.ne'

theorem geometricStabilizer : GeometricStabilizerStatement.{u} := by
  intro k _ _ G _ X a hqc
  let := geometricAction k G a
  intro x
  obtain ⟨e, _, he, _, _⟩ := (pointComponents k G).2.2
  have hfin : Set.Finite (componentProjection k G '' {h : geometricPoints k G | h • x = x}) := by
    apply Set.Finite.of_finite_image _ e.injective.injOn
    rw [Set.image_image]
    simpa only [he] using finite_stabilizer_components k G a x (hqc x)
  have htor := stabilizer_torsion (componentProjection k G) (neutralPoint k G).2.2.1 x hfin
  refine ⟨hfin, htor, ?_⟩
  intro L hL h hh
  exact (L.subtype_injective.isOfFinOrder_iff.mp (htor h.val hh)).eq_one'

end Langlands.Ngo.Counting
