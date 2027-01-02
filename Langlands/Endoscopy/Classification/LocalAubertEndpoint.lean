import Langlands.Endoscopy.Classification.LocalAubertSelected
import Langlands.Endoscopy.Classification.LocalOrthogonalAubert
import Langlands.Endoscopy.Classification.LocalPlaneRank
import Langlands.Endoscopy.Classification.LocalPlaneSides
import Langlands.Endoscopy.Classification.LocalArthurPlaneProof
import Langlands.Endoscopy.Classification.LocalIndexProof
import Langlands.Endoscopy.CoTempered.GoodPartKeysProof
import Langlands.Endoscopy.Classification.LocalFactorsProof

/-! # Degree zero for the co-tempered packet and its principal comparison -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet GroupScheme Parameter Parameter.LocalKind Parameter.DualPairs
open Langlands.LocalFactor CommonClosure
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u v w i g r o a t l
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {B : PacketTable.{u,v,w,i,g,max g (t+1) r,o} K} {n : ℕ}
    {x : Key K} (R : B.GeometricOperators.{u,v,w,i,g,r,o,t} F)

namespace GeometricOperators

/-- No torus rank assumption is needed on the full orthogonal endpoint. -/
def ZeroRank (x : Key K) : Prop :=
  ∀ h : B.C.kind (B.P x).group ≠ .evenO, splitTorusRank (R.chart (B.P x).group h).T = 0

theorem duality_zero (hz : x.G.degree = 0) (rank : R.ZeroRank x)
    (π : B.S.Irr (B.P x).group) :
    (B.duality R.operators.models).dual (B.P x).group π = π ∧
    (B.duality R.operators.models).sign (B.P x).group π = 1 := by
  by_cases h : B.C.kind (B.P x).group = .evenO
  · have e : B.index (B.P x).group = Index.splitEven 0 := by
      have hi : (B.index (B.P x).group).degree = 0 := by rw [B.group_eq,hz]
      rw [B.kind] at h
      generalize B.index (B.P x).group = G at h hi ⊢
      cases G with
      | evenO m η v =>
        cases m with
        | zero => obtain rfl := v rfl; rfl
        | succ m => simp [Index.degree] at hi
      | _ => contradiction
    exact R.endpoint_duality _ e π
  · let G := (B.P x).group
    let D := R.chart G h
    have hr : splitTorusRank D.T = 0 := rank h
    have he := D.planeConstituent_dual (R.equiv G h) (B.Y.connected G h) π π
      (d := 0) (by decide) ⟨hr,by simp⟩
    change (R.operators.models G).dual π = π ∧ (-1 : ℂ) ^ (R.operators.models G).rank π = 1
    unfold Operators.models
    rw [dite_eq_right h]
    exact ⟨he.2.1, (congrArg (fun a : ℕ => (-1 : ℂ) ^ a) he.2.2).trans (pow_zero _)⟩

end GeometricOperators

namespace AubertFamily
variable (U : B.AubertFamily.{u,v,w,i,g,max g (t+1) r,o,l} n)
    (he : U.J = B.duality R.operators.models)
    (hz : x.G.degree = 0) (rank : R.ZeroRank x)

private theorem class_zero {V : Type u} [Group V] [TopologicalSpace V]
    {m : ℕ} (hm : m = 0) (a b : AClass nonarchimedean V m) : a = b := by
  subst m
  induction a using Quotient.inductionOn with
  | _ ρ =>
    induction b using Quotient.inductionOn with
    | _ σ =>
      have eq : ρ = σ := by
        apply Subtype.ext
        apply MonoidHom.ext
        intro z
        apply Units.ext
        ext j
        exact Fin.elim0 j
      rw [eq]

private theorem swap_zero {C : PacketTable.{u,v,w,i,g,r,o} K}
    (d : C.Swap x) (h0 : x.G.degree = 0) :
    x.G.Tempered x.ψ ∧ ∃ e : d.old.Occ ≃ (C.packet x).Occ,
      ∀ j, d.old.label j = (C.packet x).label (e j) := by
  have eq : d.φ = x.ψ := Subtype.ext (class_zero h0 _ _)
  obtain ⟨φ,temp,swap,quot⟩ := d
  change φ = x.ψ at eq
  subst φ
  exact ⟨temp,Equiv.refl _,fun _ => rfl⟩

include he hz rank

theorem zero_assignment (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ) :
    x.G.Tempered x.ψ ∧ (U.source x h c).Assigned U.J ∧ (U.source x h c).Star U.J := by
  let X := U.source x h c
  obtain ⟨temp,e,lab⟩ := swap_zero X.swap hz
  have hb := CoTempered.blocks_eq_zero_of_dimension_eq_zero (B := B) (B.P x).blocks
    ((B.degree x).trans hz)
  let : IsEmpty (B.P x).I := Fintype.card_eq_zero_iff.mp (B.no_block hb).2
  have quotient_zero (b : (B.P x).family.Full) : b = 0 := by
    obtain ⟨s,rfl⟩ := (B.P x).family.centralRelations.mkQ_surjective b
    rw [Subsingleton.elim s 0, map_zero]
  have dual := R.duality_zero hz rank
  rw [← he] at dual
  refine ⟨temp,⟨e,?_,?_⟩,?_⟩
  · intro j
    exact (lab j).symm.trans (dual _).1.symm
  · intro j b
    rw [quotient_zero b]
    simp
  · intro j
    rw [quotient_zero ((B.P x).family.centralRelations.mkQ (B.P x).sArthur),
      AddChar.map_zero_eq_one, (dual _).2, hb]
    simp [InfinitesimalData.beta, pairCount]

theorem zero_principal_of_character (D : B.Transfers.{u,v,w,i,g,max g (t+1) r,o,a})
    (ht : x.G.degree ≤ n → x.G.Tempered x.ψ → D.ECR1 x) : U.NormalizedPrincipal D x := by
  intro h c
  obtain ⟨temp,ass,star⟩ := U.zero_assignment R he hz rank h c
  have hb := CoTempered.blocks_eq_zero_of_dimension_eq_zero (B := B) (B.P x).blocks
    ((B.degree x).trans hz)
  have beta : U.R.beta (B.P x).blocks = 1 := by rw [hb]; simp [InfinitesimalData.beta,pairCount]
  refine ⟨fun f => (D.L x).extendedTheta f,?_,fun f => (one_mul _).symm.trans
    (congrArg (· * (D.L x).extendedTheta f) beta.symm)⟩
  intro f t m
  refine (ht h temp f t m).trans ?_
  rw [(U.source x h c).connectedValue_eq U.J ass star
    (R.virtual U he x h c), beta, one_mul]

theorem zero_principal (D : B.Transfers.{u,v,w,i,g,max g (t+1) r,o,a})
    (ht : D.TemperedThrough n) : U.NormalizedPrincipal D x :=
  U.zero_principal_of_character R he hz rank D (fun h temp => (ht x h temp).1)

theorem zero_characters (D : B.Transfers.{u,v,w,i,g,max g (t+1) r,o,a})
    (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ) (present : B.Presents x)
    (ht : D.row.TemperedThrough n) :
    (U.source x h c).Prescribed U.J ∧ B.Paired x ∧
    D.row.ECR1 x ∧ D.row.ECR2 x ∧ D.PointECR1 x ∧ D.PointECR2 x ∧
    (B.packet x).MultiplicityFree := by
  obtain ⟨temp,ass,star⟩ := U.zero_assignment R he hz rank h c
  obtain ⟨h₁,h₂,free⟩ := ht x h temp
  have idx := (localIndex R.endpoint).2.2.2 D x
  exact ⟨(U.source x h c).prescribed_of_assignment U.J ass star (R.virtual U he x h c),
    ⟨present,fun _ _ => character_sign _ _⟩,h₁,h₂,idx.1.mpr h₁,idx.2.1.mpr h₂,free⟩

omit rank in
/-- The virtual comparisons at zero also follow from the tempered input.
All selected factors have degree zero, so no twist law is needed for closure. -/
theorem zero_comparison (D : B.Transfers.{u,v,w,i,g,max g (t+1) r,o,a})
    (hp : ∀ y, B.Presents y) (ht : D.TemperedThrough n)
    (ranks : ∀ y : Key K, y.G.degree = 0 → R.ZeroRank y)
    (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ) : U.ComparisonAt D x h c := by
  obtain ⟨temp,ass,star⟩ := U.zero_assignment R he hz (ranks _ hz) h c
  have hv := R.virtual U he
  have side (y : Key K) (zero : y.G.degree = 0) :
      y.G.degree ≤ n ∧ y.G.CoTempered y.ψ := by
    have empty := CoTempered.blocks_eq_zero_of_dimension_eq_zero (B := B) (B.P y).blocks
      ((B.degree y).trans zero)
    refine ⟨zero.le.trans (Nat.zero_le _), (B.coTempered_iff_blocks y (hp y)).mpr ?_⟩
    simp [TrivialDeligneBlocks,empty]
  have dims (s : A (B.P x).I) :
      (D.choice x s).pos.key.G.degree = 0 ∧ (D.choice x s).neg.key.G.degree = 0 :=
    Nat.add_eq_zero_iff.mp (((localFactors B).2.2 D x s).1.trans hz)
  have cl : Closed (n := n) D x := fun s => ⟨side _ (dims s).1,side _ (dims s).2⟩
  refine ⟨star,hv _ _ _,U.zero_principal R he hz (ranks _ hz) D ht h c,cl,?_⟩
  intro s f supp t m
  obtain ⟨_,ap,sp⟩ := U.zero_assignment R he (dims s).1 (ranks _ (dims s).1)
    (cl s).1.1 (cl s).1.2
  obtain ⟨_,an,sn⟩ := U.zero_assignment R he (dims s).2 (ranks _ (dims s).2)
    (cl s).2.1 (cl s).2.2
  have pos := U.sideIdentity (D.choice x s).pos (cl s).1 h c star (hv _ _ _) ap sp (hv _ _ _) t.1
  have neg := U.sideIdentity (D.choice x s).neg (cl s).2 h c star (hv _ _ _) an sn (hv _ _ _) t.2
  let X := U.source x h c
  have eq := ((ht x h temp).2.1 s f supp t m).symm.trans (congrArg₂ (· * ·) pos neg)
  rw [X.distribution_eq U.J ass star (hv _ _ _) s f supp, X.correction_mul U.J star (hv _ _ _),
    mul_mul_mul_comm (U.R.beta ((B.P x).plus s)) (U.sideSum _ _ t.1)] at eq
  have nz (M : Multiset B.C.Block) : U.R.beta M ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_left_cancel₀ (mul_ne_zero (nz _) (nz _)) eq

end AubertFamily
end Langlands.Endoscopy.Classification.PacketTable
