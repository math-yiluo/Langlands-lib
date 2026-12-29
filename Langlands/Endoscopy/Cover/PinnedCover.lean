import Langlands.Endoscopy.Cover.PinnedLabel
import Langlands.Endoscopy.Cover.LabelCover
import Langlands.Endoscopy.Cover.PinnedMatrixTorus
import Langlands.Endoscopy.Cover.MatrixLMap
import Langlands.Endoscopy.Cover.PinnedDualGroupLSplitting

/-! # The double cover and its L-embedding for a pinned matrix subgroup -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj SemidirectProduct

namespace Langlands.Endoscopy.Cover

open Generic LocalDuality Parameter Rigid TransferFactor CoveredLGroup

universe u v

/-- The central twists for a given pair, with their maps into the ambient
L-group, and the transition isomorphisms over the common image. -/
def HasLabelLMap {Γ Y N M I : Type u} [Group Γ] [TopologicalSpace Γ]
    [AddCommGroup Y] [AddCommGroup N] [AddCommGroup M] {ρ : Representation ℤ Γ Y}
    {τ : Representation ℤ Γ N} {υ : Representation ℤ Γ M}
    {f : τ.IntertwiningMap ρ} (g : ρ.IntertwiningMap υ) (π : Γ →* Equiv.Perm I)
    (B : MatrixLGroup Γ) (L : Subgroup (ComplexGL B.n × Γ))
    (j : DualPoints Y →* ComplexGL B.n) (m : Γ → ComplexGL B.n)
    (U : I → ℂ → ComplexGL B.n) (p : HyperCocycle f) : Prop :=
  ∃ (hj : ∀ a, j a ∈ B.dual) (hm : ∀ w, (m w, w) ∈ B.group),
    let J := matrixTorus B hj
    (∃ l, IsAdjointLift p l) ∧
    ∃ (θ : Γ →* MulAut B.dual) (A : DualExtension υ (ContinuousMonoidHom.id Γ) (splitDualRow θ)),
      IsTopologicalGroup (B.dual ⋊[θ] Γ) ∧ (∀ t, Law A t) ∧
      (∀ z, A.center z = J (adjointMap g (AnalyticDual.character υ z))) ∧
      (∀ w a, θ w (J a) = J (dualAct ρ w a)) ∧
      ∀ l, IsAdjointLift p l →
        (∀ w, (matrixRow B hm).conjAct (matrixSection B hj hm l w) = θ w) ∧
        RootMultiplier U π (fun w => (j (l w))⁻¹ * m w) 1 ∧
        (∃! t, IsCentralFactor g p l t) ∧
        ∀ t, IsCentralFactor g p l t →
          (∃! ξ : CoveredLGroup A t →ₜ* L, IsMatrixLMap j m l ξ) ∧
          ∀ ξ : CoveredLGroup A t →ₜ* L, IsMatrixLMap j m l ξ →
            Topology.IsEmbedding ξ ∧ (L.subtype.comp ξ.toMonoidHom).range = B.group ∧
            (∀ h, (ξ (inl A t h)).val = (h.val,1)) ∧
            (∀ x, (ξ x).val.2 = projection A t x) ∧
            ∀ k, IsAdjointLift p k → ∀ t', IsCentralFactor g p k t' →
              ∀ ξ' : CoveredLGroup A t' →ₜ* L, IsMatrixLMap j m k ξ' →
                MatrixLMapTransition g l k ξ ξ'

/-- Construct both sides for the same label in the given rational and dual
pinnings, allowing all adapted families for the subgroup base. -/
def PinnedCoverAt (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    [TopologicalSpace F] [IsTopologicalRing F] [T2Space F] [LocallyCompactSpace F]
    [SecondCountableTopology F] (B : MatrixLGroup (K ≃ₐ[F] K))
    (A : Subgroup (ComplexGL B.n × (K ≃ₐ[F] K)))
    (hA : _root_.IsConnected ((fun g => (g, (1 : K ≃ₐ[F] K))) ⁻¹' (A : Set (ComplexGL B.n × (K ≃ₐ[F] K))))) : Prop :=
  let L : MatrixLGroup (K ≃ₐ[F] K) := ⟨B.n,A,hA⟩
  ∀ (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] (hH : IsConnectedReductive H) (d : GaloisPinningData F K H)
    (I : Type u) [Fintype I] (P : SplitPairing F K d.torus I) [P.IsReduced] (b : P.Base)
    (D : PinnedDualGroup P b L) (C : PinnedDualGroup d.toSplitPinning.rootDatum d.toSplitPinning.base B)
    (δ : (K ≃ₐ[F] K) →* RootPairing.Aut P) (s : (K ≃ₐ[F] K) → ComplexGL B.n)
    (y : d.rootIndex → Multiplicative ℂ →* ComplexGL B.n),
    let j := D.torusEmbedding
    let ρ := torusAction F K d.torus
    let q := MonoidHom.id (K ≃ₐ[F] K)
    ∀ V : DualTits.TwistData A P b ρ δ q j D.rootEmbedding s,
    C.torusEmbedding = j → IsDualGroupData B.group d q j y → IsLocallyConstant s →
    let a := pinnedChoice d hH
    IsAdmissibleChoice F H a →
    let f := scLatticeMap F K H a
    let g := latticeProjection F K H hH a
    let R := d.toSplitPinning.rootDatum
    let c := d.toSplitPinning.base
    let m := fun σ => V.lift σ * s σ
    let Q := fun U : c.support → ℂ → ComplexGL B.n =>
      ∃ Z y', IsWeakChevalley V.lifts Z ∧ IsDualGroupData B.group d q j y' ∧
        IsAdaptedAtOne P Z c U ∧ U = fun i r => y' i.val (ofAdd r)
    IsQuasiSplit H ∧
    (∀ {W : Type v} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
      (w : W →ₜ* (K ≃ₐ[F] K)) (T : TorusInput ρ w (TorusPoints F a.torus))
      (S : TorusInput (torusAction F K a.scTorus) w (TorusPoints F a.scTorus)),
      IsNaturalTorusLLC f w T.llc S.llc (torusPointsHom F a.scToTorus) →
      LabelCoverAt F K H a w T S) ∧
    IsLocallyConstant m ∧ (∀ σ, (m σ, σ) ∈ B.group) ∧
    ∃ (e : Module.Basis c.support ℤ (a.scLattice K))
      (π : (K ≃ₐ[F] K) →* Equiv.Perm c.support),
      (∀ i : c.support, f (e i) = R.coroot i) ∧ IsLocallyConstant π ∧
      (∀ σ i, torusAction F K a.scTorus σ (e i) = e (π σ i)) ∧
      HasCommonLabel f e π j m Q ∧
      ∀ U, Q U → ∀ p, IsEndoscopicLabel f e π j m U p →
        p ^ 2 = 1 ∧ HasLabelLMap g π B A j m U p

/-- The construction for a matrix subgroup and in particular the group
and dual of an endoscopic datum in the same ambient matrices. -/
def PinnedCoverStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    [TopologicalSpace F] [IsTopologicalRing F] [T2Space F] [LocallyCompactSpace F]
    [SecondCountableTopology F],
    (∀ (B : MatrixLGroup (K ≃ₐ[F] K)) (A : Subgroup (ComplexGL B.n × (K ≃ₐ[F] K)))
      (hA : _root_.IsConnected ((fun g => (g, (1 : K ≃ₐ[F] K))) ⁻¹' (A : Set (ComplexGL B.n × (K ≃ₐ[F] K))))),
      B.group ≤ A → PinnedCoverAt.{u,v} F K B A hA) ∧
    ∀ (L : Data.TwistedMatrixLGroup (K ≃ₐ[F] K)) (z : (K ≃ₐ[F] K) → ComplexGL L.n)
      (D : Data.EndoscopicDatum L z), D.matrixLGroup.group = D.group ∧
        D.matrixLGroup.dual = D.dual ∧ PinnedCoverAt.{u,v} F K D.matrixLGroup L.group L.connected

end Langlands.Endoscopy.Cover
