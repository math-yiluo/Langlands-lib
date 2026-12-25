import Langlands.Ngo.Local.PicardComponentLift
import Langlands.Ngo.Local.DiscPicard
import Langlands.Ngo.Local.CameralPicardProof
import Langlands.Ngo.RegularCentralizerComparisonReduction
import Langlands.Ngo.CameralComparisonProof
import Langlands.Ngo.CameralFactorizationProof
import Langlands.GroupScheme.Loop.NeutralComponentsProof
import Langlands.GroupScheme.Loop.KernelDimension
import Langlands.AlgebraicGeometry.AlgebraicSpace.GeometricFibreComponentGeometry

/-! # A lattice section from the normalized Picard map -/

noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.IndSchemePresentation
open Langlands.GroupScheme.FppfTorsor Langlands.Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Local
namespace PicardComponentLift

private theorem split {E : Type v} [CommGroup E] {n : ℕ}
    (t : E →* (Fin n → Multiplicative ℤ)) (ht : Function.Surjective t) :
    ∃ s : (Fin n → Multiplicative ℤ) →* E, Function.LeftInverse t s := by
  let e := MulEquiv.piMultiplicative (fun _ : Fin n => ℤ)
  let f := (MonoidHom.toAdditiveLeft (e.symm.toMonoidHom.comp t)).toIntLinearMap
  have hf : Function.Surjective f := fun a => by
    obtain ⟨z, hz⟩ := ht (e (Multiplicative.ofAdd a))
    refine ⟨Additive.ofMul z, ?_⟩
    change (e.symm (t z)).toAdd = a
    rw [hz, e.symm_apply_apply]
    rfl
  obtain ⟨l, hl⟩ := Module.projective_lifting_property f LinearMap.id hf
  refine ⟨(AddMonoidHom.toMultiplicativeLeft l.toAddMonoidHom).comp e.symm.toMonoidHom, fun x => ?_⟩
  apply e.symm.injective
  exact congrArg Multiplicative.ofAdd (LinearMap.congr_fun hl (e.symm x).toAdd)

private theorem component_iff {E : Type v} [CommGroup E] [TopologicalSpace E]
    [SeparatelyContinuousMul E] {n : ℕ} (t : E →* (Fin n → Multiplicative ℤ)) (ht : Continuous t)
    {X : Type w} [TopologicalSpace X] [Finite (ConnectedComponents X)] (i : X → E)
    (hi : Continuous i) (hk : ∀ x, t x = 1 → x ∈ Set.range i) (x y : E) :
    t x = t y ↔ ∃ m : ℕ, 0 < m ∧ y ^ m ∈ connectedComponent (x ^ m) := by
  constructor
  · intro h
    let z := y / x
    have hp (a : ℕ) : z ^ a ∈ Set.range i := by
      apply hk
      rw [map_pow, show t z = 1 by rw [show z = y / x from rfl, map_div, h, div_self'], one_pow]
    choose w hw using hp
    obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun a => ConnectedComponents.mk (w a))
    have he' : componentProjection E (i (w a)) = componentProjection E (i (w b)) :=
      congrArg hi.connectedComponentsMap he
    rw [hw, hw, map_pow, map_pow] at he'
    have hf : IsOfFinOrder (componentProjection E z) := by
      by_contra h'
      exact hab (injective_pow_iff_not_isOfFinOrder.mpr h' he')
    obtain ⟨m, hm, hpow⟩ := hf.exists_pow_eq_one
    rw [← map_pow, show z = y / x from rfl, div_pow, map_div, div_eq_one] at hpow
    exact ⟨m, hm, connectedComponent_eq_iff_mem.mp (ConnectedComponents.coe_eq_coe.mp hpow)⟩
  · rintro ⟨m, hm, hy⟩
    have hs := (isPreconnected_connectedComponent (x := x ^ m)).image t ht.continuousOn
    have he := hs.subsingleton (Set.mem_image_of_mem t mem_connectedComponent)
      (Set.mem_image_of_mem t hy)
    rw [map_pow, map_pow] at he
    exact pow_left_injective hm.ne' he

variable {K : Type u} [Field K] [IsAlgClosed K]
local notation "κ" => CommRingCat.of K
local notation "A₀" => CommAlgCat.of K K
local notation "F₀" => Picard.functorOfTwists (k := κ) twistedTorsorStatement

variable {J H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
  [IsAffineHom J.X.hom] [IsAffineHom H.X.hom] [Smooth J.X.hom] [Smooth H.X.hom]
  [IsCommMonObj J.X] [IsCommMonObj H.X]

set_option maxHeartbeats 1400000 in
private theorem free_quotient (f : J ⟶ H) (hq : PicardQuotient (K := K) f)
    (U : IndSchemePresentation (k := κ) (grassmannian H)) {n : ℕ}
    (e : letI : TopologicalSpace ((F₀ H).obj A₀) := U.geometricTopology
         (F₀ H).obj A₀ ≃ₜ* (Fin n → Multiplicative ℤ)) :
    ∃ t : (F₀ J).obj A₀ →* (Fin n → Multiplicative ℤ), Function.Surjective t ∧
      ∀ P : IndSchemePresentation (k := κ) (grassmannian J),
        letI : TopologicalSpace ((F₀ J).obj A₀) := P.geometricTopology
        ∀ x y, t x = t y ↔ ∃ m : ℕ, 0 < m ∧ y ^ m ∈ connectedComponent (x ^ m) := by
  let : TopologicalSpace ((F₀ H).obj A₀) := U.geometricTopology
  obtain ⟨_, hsur, Q, _, hQ, hF, ⟨D⟩, _, h⟩ := hq
  let p := ((picardExtension (k := κ) twistedTorsorStatement f).app A₀).hom
  let t := e.toMulEquiv.toMonoidHom.comp p
  have hp : Function.Surjective p := hsur K
  refine ⟨t, e.surjective.comp hp, fun P => ?_⟩
  let : TopologicalSpace ((F₀ J).obj A₀) := P.geometricTopology
  have : SeparatelyContinuousMul ((F₀ J).obj A₀) := picardTranslations twistedTorsorStatement J P
  have ht : Continuous t := e.continuous.comp (show Continuous p from (h P U).1)
  let F := Q.affinePointFunctor ⋙ forget GrpCat ⋙ uliftFunctor.{u+1,u}
  let B : IndSchemePresentation (k := κ) F :=
    ofScheme Q.X (fun _ => Equiv.ulift.symm) (fun _ _ => rfl)
  let _ := B.stageTopology 0
  have : IsNoetherian Q.X.left := {
    __ := LocallyOfFiniteType.isLocallyNoetherian Q.X.hom
    __ := QuasiCompact.compactSpace_of_compactSpace Q.X.hom }
  have : IsNoetherian (B.X 0).left := ‹IsNoetherian Q.X.left›
  have : NoetherianSpace (B.StagePoints 0) :=
    (show _root_.Topology.IsInducing (B.stageValue 0) from ⟨rfl⟩).noetherianSpace
  have : Finite (ConnectedComponents (B.StagePoints 0)) :=
    Langlands.AlgebraicGeometry.AlgebraicSpace.finite_connectedComponents_of_noetherian
  let j : F ⟶ grassmannian (k := κ) J :=
    { app := fun A => TypeCat.ofHom (fun x => D.incl A x.down)
      naturality := fun _ _ g => by ext x; exact (D.natural g x.down).symm }
  let : TopologicalSpace (F.obj A₀) := B.geometricTopology
  let : TopologicalSpace ((grassmannian (k := κ) J).obj A₀) := P.geometricTopology
  have hB : Continuous (B.points 0 A₀) :=
    continuous_iff_coinduced_le.mpr (le_iSup (fun d => TopologicalSpace.coinduced
      (B.points d A₀) (B.stageTopology d)) 0)
  have hj : Continuous (fun x : B.StagePoints 0 => j.app A₀ (B.points 0 A₀ x)) :=
    ((geometricContinuity B).1 P j).comp hB
  refine component_iff (X := B.StagePoints 0) t ht
    (fun x => j.app A₀ (B.points 0 A₀ x)) hj ?_
  intro x hx
  have he : p x = 1 := e.injective (hx.trans e.map_one.symm)
  exact (D.range A₀ x).mpr he

end PicardComponentLift

open PicardComponentLift in
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem picardComponentLift : PicardComponentLiftStatement.{u} := by
  intro k K _ _ _ _ G _ p b χ ε c hc a ha
  have := c.comm
  have := c.smooth
  have r : DiscPicardResult p b ε a := discPicard_of_factorization p b χ ε a cameralPicard
    regularCentralizerComparison cameralComparison cameralFactorization hc c.adjoint
    c.characteristic c.kostant ha
  have := r.finite p b ε a
  have t := r.choose_spec.choose_spec.2.choose_spec
  obtain ⟨_, H, hH, hS, d, _, _, _, _, hq, n, _, _, _, hv⟩ := t.1
  have : IsAffineHom H.toGrp.X.hom := isAffineHom_of_isAffine _
  obtain ⟨U, hu⟩ := (t.2.2.2.2.1 H d).1
  obtain ⟨_, e, _⟩ := hv U hu
  obtain ⟨q, hq', hker⟩ := free_quotient (K := K) (n := n) _ hq U e
  obtain ⟨s, hs⟩ := PicardComponentLift.split q hq'
  let Λ := ULift.{u} (Fin n → Multiplicative ℤ)
  let l : Λ ≃* (Fin n → Multiplicative ℤ) := MulEquiv.ulift
  have hfg : Group.FG Λ := Group.fg_of_surjective (f := l.symm.toMonoidHom) l.symm.surjective
  have htf : IsMulTorsionFree Λ := l.injective.isMulTorsionFree l.toMonoidHom
  refine ⟨Λ, inferInstance, hfg, htf, s.comp l.toMonoidHom, fun P =>
    ⟨l.symm.toMonoidHom.comp q, ?_, ?_⟩⟩
  · intro z
    exact (congrArg l.symm (hs (l z))).trans (l.symm_apply_apply z)
  · intro x y
    exact l.symm.injective.eq_iff.trans (hker P x y)

end Langlands.Ngo.Local
