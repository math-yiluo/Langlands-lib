import Langlands.Endoscopy.CoTempered.StarFamilyHeads
import Langlands.Endoscopy.CoTempered.InitialBinaryTests
import Langlands.Endoscopy.CoTempered.InitialPlane
import Langlands.Endoscopy.CoTempered.InitialPlaneLevi

/-! # The interior line above the split even group of rank zero -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification GeneralLinear Langlands.Aubert.Twisted
open scoped Classical
universe t v k i g r o a w u

/-- Obtain the split-plane hypothesis of the paired segment comparison from
principal torus tests and the induction properties of its interior GL model. -/
def StarFamilyPlaneStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {W : Type w} [DecidableEq W]
    {E : Type u} [Field E] [TopologicalSpace E]
    (J : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B)
    (D : TableJacquetData B E W) (Z : JacquetTable B W) (ρ : W),
    D.Tower → (D.seg ρ 1).IsIrreducible →
    ∀ x y : TableOcc B, x.key.G = Index.splitEven 0 →
    y.key.G = Index.splitEven 1 → y.param Z.L = Multiset.replicate 2 (ρ,1) →
    B.Presents y.key → B.PairingBijection x.key → B.PairingBijection y.key →
    (∀ j k, Z.L.label y.key j = Z.L.label y.key k → (B.P y.key).block j = (B.P y.key).block k) →
    Subsingleton (B.group x.key).X →
    let H := B.group y.key
    J.ECR1 y.key → H.AbelianIndexTwo →
    ∀ L, D.levi (B.P y.key).group (D.rank ρ) (B.P x.key).group = some L → Subsingleton L.U →
    ∀ (hP : L.P = H.identity.toSubgroup) (d : IndexTwo H.identity.toSubgroup)
      (χ : H.identity.toSubgroup →* ℂˣ), (∀ z, χ (d.conjugation z) = χ z) →
    InitialBinaryTests.Matching J y χ →
    (∃ u : D.seg ρ 1, u ≠ 0 ∧ ∀ z : L.P,
      (D.seg ρ 1).representation (L.equiv (L.decomp.projection z)).1 u =
        (χ (Subgroup.inclusion hP.le z) : ℂ) • u) →
    ∀ {n : ℕ} (Q : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E)) (h : n = D.rank ρ),
    Nonempty ((h ▸ Q : SmoothRep.{0,u,max g r} ℂ (GeneralLinear (D.rank ρ) E)).representation.Equiv
      (D.seg ρ 1).representation) →
    (∀ H (b : B.S.Irr H), ∃ G L, D.levi G n H = some L ∧
      (L.induced Q b).IsAdmissible ∧ (L.induced Q b).HasFiniteLength) →
    StarFamilyHeads.AtPlane D Z.L Q ρ x

end Langlands.Endoscopy.CoTempered
