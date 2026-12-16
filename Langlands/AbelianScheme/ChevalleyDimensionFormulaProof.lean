import Langlands.AbelianScheme.ChevalleyRankSemicontinuity
import Langlands.GroupScheme.RelativeIdentityComponent.SmoothExistenceProof
import Langlands.GroupScheme.RelativeIdentityComponent.OverField
import Langlands.GroupScheme.CommutativeSubquotients
import Langlands.GroupScheme.SmoothFieldComponent
import Langlands.AbelianScheme.GeometricChevalley
import Langlands.AbelianScheme.CommutativeChevalleyProof
import Langlands.GroupScheme.Rational.FppfQuotientAction
import Langlands.AlgebraicGeometry.SmoothConnectedRelativeDimensionProof

/-! # The dimension of a geometric Chevalley quotient and of its kernel -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The affine dimension exists, and every geometric Chevalley quotient splits
 the dimension of the source into those of the kernel and the abelian variety. -/
theorem chevalleyDimensionFormula : ChevalleyDimensionFormulaStatement.{u} := by
  intro k _ _ G d hd hqc hc
  have hs : Smooth G.X.hom := SmoothOfRelativeDimension.smooth d G.X.hom
  constructor
  · obtain ⟨A, q, hq, hsurj, hker, haff, hconn⟩ := commutativeChevalley k G hs hqc hc
    obtain ⟨δ, hδ⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension
      _ _ (CommGroupScheme.kernel q).X.hom hker hconn
    exact ⟨δ, A, q, ⟨hq, hsurj, hker, haff, hconn⟩, hδ⟩
  · intro A q hq
    obtain ⟨δ, hδ⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension
      _ _ (CommGroupScheme.hom q) hq.1 hc
    have hA : ConnectedSpace A.X.left :=
      hq.2.1.surj.connectedSpace (CommGroupScheme.hom q).continuous
    obtain ⟨a, ha⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension
      _ _ A.X.hom A.smooth hA
    have hk : SmoothOfRelativeDimension δ (CommGroupScheme.kernel q).X.hom :=
      MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension δ)
        (GroupScheme.kernel_isPullback_scheme (CommGroupScheme.groupHom q)) hδ
    refine ⟨δ, a, hδ, hk, ha, GroupScheme.RelativeRoot.relativeDimension_eq G.X.hom hd ?_⟩
    have : SmoothOfRelativeDimension δ (CommGroupScheme.hom q) := hδ
    have : SmoothOfRelativeDimension a A.X.hom := ha
    rw [← Over.w (CommGroupScheme.groupHom q).hom.hom]
    infer_instance

/-- A smooth commutative group has a commutative open identity component. -/
theorem exists_commutative_identityComponent {S : Scheme.{u}} (P : CommGroupScheme S)
    (hP : Smooth P.X.hom) :
    ∃ (J : CommGroupScheme S) (i : J ⟶ P),
      GroupScheme.IsRelativeIdentityComponent P.toGrp (CommGroupScheme.groupHom i) ∧
      Smooth J.X.hom ∧ GeometricallyConnected J.X.hom := by
  obtain ⟨H, i, hi, hs, hc⟩ := GroupScheme.RelativeIdentityComponent.smoothExistence S P.toGrp hP
  have : IsOpenImmersion i.hom.hom.left := hi.isOpenImmersion
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  let J : CommGroupScheme S := { toGrp := H, comm := GroupScheme.isCommMonObj_of_mono i }
  exact ⟨J, Additive.ofMul i, hi, hs, hc⟩

/-- Ranks exist for any smooth commutative group over an algebraically closed field.
Only the open identity component needs to be quasi-compact. -/
theorem exists_chevalleyRanks {k : Type u} [Field k] [IsAlgClosed k]
    (G : CommGroupScheme (Spec (CommRingCat.of k))) (hs : Smooth G.X.hom) :
    ∃ a t : ℕ, HasChevalleyRanks G a t := by
  obtain ⟨J, i, hi, hJ, -⟩ := exists_commutative_identityComponent G hs
  have hc : ConnectedSpace J.X.left :=
    GroupScheme.RelativeIdentityComponent.connectedSpace_of_isRelativeIdentityComponent hi
  have hqc : QuasiCompact J.X.hom := GroupScheme.quasiCompact_of_smooth_connected J.toGrp
  obtain ⟨d, hd⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension _ _ J.X.hom hJ hc
  obtain ⟨⟨_, B, q, hq, -⟩, hdim⟩ := chevalleyDimensionFormula k J d hd hqc hc
  obtain ⟨t, a, -, ht, ha, -⟩ := hdim B q hq
  exact ⟨a, t, J, i, hi, B, q, ha, hq.2.1, ht, hq.2.2.2⟩

/-- Existence on every geometric fibre of a smooth commutative group scheme. -/
theorem exists_chevalleyRanks_baseChange {S : Scheme.{u}} (P : CommGroupScheme S)
    (hP : Smooth P.X.hom) (k : Type u) [Field k] [IsAlgClosed k]
    (s : Spec (CommRingCat.of k) ⟶ S) :
    ∃ a t : ℕ, HasChevalleyRanks ((CommGroupScheme.baseChange s).obj P) a t :=
  exists_chevalleyRanks _ (inferInstanceAs (Smooth (Limits.pullback.snd P.X.hom s)))

end Langlands.AbelianScheme
