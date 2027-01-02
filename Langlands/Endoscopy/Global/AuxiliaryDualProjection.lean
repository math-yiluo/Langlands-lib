import Langlands.Endoscopy.Global.AuxiliaryFibreRestriction
import Langlands.Endoscopy.Global.ZDualProof
import Langlands.Group.MatrixTorusExtensionProof

/-! # The central dual projection with arbitrary Weil topology -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TwistedTransferFactor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace Langlands.Endoscopy.Global.AuxiliaryDualFibre

open AuxiliaryFibreProduct ZDual

variable {F : Type} [Field F] [NumberField F]

section Topology

open SectionMap CanonicalExtension
open Langlands.Endoscopy.TransferFactor (dualAct)

set_option maxRecDepth 4000
omit [NumberField F] in
private theorem continuous_projection {W : Type} [Group W] [TopologicalSpace W]
    {q : W →* Field.absoluteGaloisGroup F} {G : GroupScheme (Spec (CommRingCat.of F))}
    {L : MatrixLGroup (Field.absoluteGaloisGroup F)}
    {M : DualModel F G L} {T : CommGroupScheme (Spec (CommRingCat.of F))} (hq : Continuous q)
    (m : (L.weilPullback q).group → DualTorus F T)
    (hm : ∀ x y : (L.weilPullback q).group, m (x * y) = m x * dualAct q (dualGalois F T) x.val.2 (m y))
    (s : Field.absoluteGaloisGroup F →* ComplexGL L.n) (hs : IsSplittingSection M s)
    (hn : ∀ w : W, ∀ (h : (s (q w), w) ∈ (L.weilPullback q).group), m ⟨_, h⟩ = 1)
    (ν : DualLattice F T) (hc : Continuous fun x : L.dual => (m (includeFibre q L x) (ofAdd ν) : ℂ)) :
    Continuous fun x : (L.weilPullback q).group => (m x (ofAdd ν) : ℂ) := by
  let d : SectionMap L L s s := ⟨MonoidHom.id _, hs.2.1, hs.2.1, fun _ _ _ h => h⟩
  have he (x : (L.weilPullback q).group) : m x = m (includeFibre q L (d.part q x)) := by
    calc
      _ = m (includeFibre q L (d.part q x) * ⟨(s (q x.val.2), x.val.2), d.source _⟩) := by
        rw [d.factor]
      _ = _ := by
        rw [hm, hn, show (includeFibre q L (d.part q x)).val.2 = 1 from rfl,
          dualAct_one_left]
        exact mul_one (m (includeFibre q L (d.part q x)))
  have hp : Continuous (d.part q) :=
    (continuous_subtype_val.fst.mul (hs.1.comp (hq.comp continuous_subtype_val.snd)).inv).subtype_mk _
  refine (hc.comp hp).congr ?_
  intro x
  exact congrArg (fun χ : DualTorus F T => (χ (ofAdd ν) : ℂ)) (he x).symm

end Topology

variable (S : Setting F)

/-- Give the global and local Weil groups the discrete topology, keeping all the
algebraic maps and the original projections to the absolute Galois groups. -/
private def discreteSetting : Setting F where
  G := S.G
  twist := S.twist
  W := S.W
  groupW := S.groupW
  topologyW := ⊥
  topologicalGroupW := by
    let : TopologicalSpace S.W := ⊥
    let : DiscreteTopology S.W := ⟨rfl⟩
    infer_instance
  projection := by
    let q := S.projection.toMonoidHom
    letI : TopologicalSpace S.W := ⊥
    letI : DiscreteTopology S.W := ⟨rfl⟩
    exact ⟨q, continuous_of_discreteTopology⟩
  dense := S.dense
  Wv := S.Wv
  groupWv := S.groupWv
  topologyWv := fun _ => ⊥
  topologicalGroupWv := fun v => by
    let : TopologicalSpace (S.Wv v) := ⊥
    let : DiscreteTopology (S.Wv v) := ⟨rfl⟩
    infer_instance
  localProjection := fun v => by
    let q := (S.localProjection v).toMonoidHom
    letI : TopologicalSpace (S.Wv v) := ⊥
    letI : DiscreteTopology (S.Wv v) := ⟨rfl⟩
    exact ⟨q, continuous_of_discreteTopology⟩
  localDense := S.localDense
  localization := fun v => by
    let q := (S.localization v).toMonoidHom
    letI : TopologicalSpace S.W := ⊥
    letI : TopologicalSpace (S.Wv v) := ⊥
    letI : DiscreteTopology (S.Wv v) := ⟨rfl⟩
    exact ⟨q, continuous_of_discreteTopology⟩
  commutes := S.commutes
  galoisL := S.galoisL
  dualModel := S.dualModel
  localDualModel := S.localDualModel

private instance : DiscreteTopology (discreteSetting S).W := ⟨rfl⟩

private def forgetTopology : (discreteSetting S).W →ₜ* S.W :=
  ⟨MonoidHom.id _, continuous_of_discreteTopology⟩

variable {S} (D : S.Datum)

private def discreteDatum : (discreteSetting S).Datum where
  isCocycle := D.isCocycle.weilPullback (forgetTopology S)
  cocycle := D.cocycle
  datum := D.datum.weilPullback (forgetTopology S)
  cocycle_eq := by change D.datum.cocycle ∘ _ = _; rw [D.cocycle_eq]; rfl
  locallyCohomologous := D.locallyCohomologous

variable {D} (R : Realization D)

private def discreteRealization : Realization (discreteDatum D) where
  group := R.group
  quasiSplit := R.quasiSplit
  galoisGroup := R.galoisGroup
  connected := R.connected
  dual_eq := R.dual_eq
  outer := R.outer
  dualModel := R.dualModel
  localDualModel := R.localDualModel

variable (z : ZExtension R.group.G)

private theorem projection_of_inclusion {L : MatrixLGroup (Field.absoluteGaloisGroup F)}
    (M : DualModel F z.H L) [T1Space S.W] (A : MatrixInclusion R z M)
    (s : Field.absoluteGaloisGroup F →* ComplexGL L.n) (hs : IsSplittingSection M s) :
    ∃ P : CentralDualProjection S.projection.toMonoidHom M z.i,
      ∀ h, P.map (includeTarget S L ⟨A.i h, A.le ⟨h, rfl⟩⟩) = 1 := by
  let d := realization R z M A s hs
  have hsec : ∀ w, (d.s w).val = (s (S.projection w), w) := fun _ => rfl
  have hg := realization_galois R z M A s hs
  have hx := realization_lift R z M A s hs
  have ht : ∃ (a : Choice F z.H) (b : Choice F R.group.G) (r : a.torus ⟶ b.torus),
      CommGroupScheme.groupHom r ≫ b.inclusion = a.inclusion ≫ z.p ∧
      ∀ (x : TorusDualPoints b) (hx : (R.dualModel.embed b x, (1 : S.W)) ∈ D.datum.group),
        (d.i ⟨⟨_, hx⟩, rfl⟩).val.1 = M.embed a (dualPullback a b
          ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map r) x) :=
    ⟨reference R z, A.torus, A.r, A.square, realization_torus R z M A s hs⟩
  have hnew : let a₀ := reference R z
              ∀ χ, (d.new χ).val.1 = M.embed a₀
                (χ.comp (a₀.projection (AlgebraicClosure F)).toAddMonoidHom.toMultiplicative) :=
    fun _ => rfl
  obtain ⟨P, _, hPi⟩ := Realization.zDualProjection R z M d s hs hsec hg ht hnew hx
  refine ⟨P, fun h => ?_⟩
  exact hPi ((sourceEquiv R).symm h)

/-- Even for an arbitrary topology on the Weil group, the dual of a quasi-split
z-extension admits a central projection killing the original dual group. -/
theorem projection (hqs : IsQuasiSplit z.H) :
    ∃ (J : MatrixLGroup (Field.absoluteGaloisGroup F)) (N : DualModel F z.H J) (A : MatrixInclusion R z N)
      (P : CentralDualProjection S.projection.toMonoidHom N z.i),
      ∀ h, P.map (includeTarget S J ⟨A.i h, A.le ⟨h, rfl⟩⟩) = 1 := by
  obtain ⟨J, N, s, hs⟩ := exists_pinned_model hqs
  obtain ⟨A⟩ := matrixInclusion_of_extension R z N Langlands.Group.MatrixTorusExtension.extension
  let A' : MatrixInclusion (discreteRealization R) z N :=
    ⟨A.i, A.closed, A.le, A.generate, A.action, A.torus, A.r, A.square, A.on_torus⟩
  obtain ⟨P, hP⟩ := projection_of_inclusion (discreteRealization R) z N A' s hs
  refine ⟨J, N, A, ⟨P.map, P.cocycle, ?_, P.torus, P.natural⟩, hP⟩
  intro ν
  obtain ⟨u, hu, hPu⟩ := P.natural
  refine continuous_projection (q := S.projection.toMonoidHom) (M := N) (T := z.Z)
    S.projection.continuous P.map P.cocycle u hu hPu ν ?_
  exact (P.continuous ν).comp (includeTarget_closed (discreteSetting S) J).continuous

end Langlands.Endoscopy.Global.AuxiliaryDualFibre
