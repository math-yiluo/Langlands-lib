import Langlands.Endoscopy.CoTempered.MixedInnerAlternative
import Langlands.Endoscopy.CoTempered.MixedPlaneRow
import Langlands.Endoscopy.CoTempered.MixedPlaneLift
import Langlands.Endoscopy.CoTempered.MixedScalarFamily
import Langlands.Endoscopy.CoTempered.StarPacketCProof

/-! # Ordinary inner presentations with component tempered input -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedPlane
open Langlands.Endoscopy.Classification MixedReplacement MixedScalar
open scoped Classical
universe u g r i o w t v k a l h y₁ z₁ f j₁ z₂ uc ul b₁ e₁ j₂ m₁ s₁
set_option maxHeartbeats 4300000

private theorem kind_eq {Q : Type*} {G H : Index Q} (same : G.SameFamily H) :
    G.kind = H.kind := by cases G <;> cases H <;> first | rfl | contradiction

private theorem evenZero {Q : Type*} {G : Index Q} (two : G.kind.index = 2) (zero : G.degree = 0) :
    G = Index.splitEven 0 := by
  cases G with
  | evenO n η h =>
    change 2 * n = 0 at zero
    have hz : n = 0 := by omega
    have he := h hz
    subst n η
    rfl
  | _ =>
    change (1 : ℕ) = 2 at two
    contradiction

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {Λ : Type l} {W : Type w} [DecidableEq W]

section Degree
variable {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {R : J.Operators} {S : StandardModules.{g,r,l} Λ} {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block} {names : MixedKeys.Names c}
    (P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg))

/-- The mixed summand already has degree at least two. If the residual
parameter is binary, no discrete block remains. -/
theorem mixedDegree : 2 ≤ P.q.residual.G.degree ∧ (P.q.residual.G.degree ≤ 2 →
    natBlocks (MixedShift.replacement c.X C dual hρ hg).blocks.base = 0) := by
  let M := MixedShift.replacement c.X C dual hρ hg
  let n : ℕ+ := ⟨C.d - 2 + 1,by omega⟩
  let z : W × ℕ+ × ℕ+ := (C.ρ,n,2)
  let L := (remainder M).map names.block
  have eq : (B.P P.q.residual).blocks = L + {names.block z} := by
    rw [P.inducing',show M.blocks.residual = remainder M + {z} from rfl,
      Multiset.map_add,Multiset.map_singleton]
  have deg : P.q.residual.G.degree = B.C.dimension L + c.X.dim C.ρ * n.val * 2 := by
    rw [← B.degree,eq,ECR.Catalog.dimension,Multiset.map_add,Multiset.sum_add,
      Multiset.map_singleton,Multiset.sum_singleton,names.dim _ (.inr ⟨C.d,C.mem C.d le_rfl C.dt rfl⟩)]
    rfl
  have hρ' : 0 < c.X.dim C.ρ := c.blocks.dim_pos (C.mem C.d le_rfl C.dt rfl)
  have hp : 2 ≤ c.X.dim C.ρ * n.val * 2 := by
    simpa only [one_mul] using Nat.mul_le_mul_right 2
      (show 1 ≤ c.X.dim C.ρ * n.val from Nat.mul_pos hρ' n.property)
  refine ⟨by rw [deg]; exact hp.trans (Nat.le_add_left _ _),fun le => ?_⟩
  have zero : L = 0 := by
    by_contra h
    obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero h
    obtain ⟨U,hU⟩ := Multiset.exists_cons_of_mem hb
    have pos : 0 < B.C.dimension L := by
      rw [hU,ECR.Catalog.dimension,Multiset.map_cons,Multiset.sum_cons]
      exact Nat.add_pos_left (Nat.mul_pos (B.C.lPos b) (B.C.arthurPos b)) _
    rw [deg] at le
    exact (not_lt.mpr le) (hp.trans_lt (Nat.lt_add_of_pos_left pos))
  apply Multiset.card_eq_zero.mp
  simpa only [natBlocks,L,remainder,Multiset.card_map,Multiset.card_zero] using congrArg Multiset.card zero

/-- Positive degree makes the component count apply. An even orthogonal
residual of degree two would have a split degree-zero base. -/
theorem notBinary (range : StandardRange B) (present : B.Presents P.q.residual)
    (binary : BinaryTempered V) (bound : BinaryBound B) (x : Key K)
    (same : x.G.kind = P.q.residual.G.kind) (le : P.q.residual.G.degree ≤ x.G.degree) :
    ¬ (B.group x).AbelianIndexTwo := by
  intro hab
  have pos : 0 < (B.index (B.P x).group).degree := by
    rw [B.group_eq]
    exact Nat.lt_of_lt_of_le (by decide : 0 < 2) ((mixedDegree P).1.trans le)
  have two := (B.components (B.P x).group pos).symm.trans hab.1
  rw [B.kind,B.group_eq,same] at two
  have small := le.trans (bound x hab)
  let j : Fin P.q.t := ⟨0,by rw [P.one']; decide⟩
  obtain ⟨D⟩ := innerKeys P range ((mixedDegree P).2 small) j
  rw [kind_eq D.change.same] at two
  exact (not_le.mpr (residualDegree P D (evenZero two D.degree_zero) present binary)) small

end Degree

variable {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {S : StandardModules.{g,max g r,l} Λ}
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} (A : Coordinates L c C)
    (P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl))
    {j : Fin P.q.t} (D : InnerPresentation P.q j ((remainder (MixedShift.replacement c.X C id rfl rfl)).map A.names.block))

/-- Rows on the particular inner presentation, with order, products and
comparison data only for realized correspondences. -/
def OrdinaryRows : Prop :=
  ∀ (N : P.p.Counts) (H : P.q.Counts) (Z : D.p.Counts), (L.ops K).Realizes P.p N →
    ∀ (dual : (L.ops K).Realizes P.q H) (inner : (L.ops K).Realizes D.p Z),
    ExistenceInputs N S c.mark.ρ c.X.D.factors.a c.X.D.factors.b ∧
    ∃ R : FamilyRow.{u,g,r,i,o,w,t,v,k,a,l,h} P N H D.p Z,
    ∀ order td te,
      let M := R.models inner dual order td te
      MixedLift.FamilyOrders.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N M R.I A.b
        (@Coordinates.ρ.{u,g,r,i,o,w,t,v,k,a,l} V _ _ L K Λ S W _ ok c C A) ∧
      MixedLift.FamilyRealizations.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁}
        P N M R.I A.b (@Coordinates.ρ.{u,g,r,i,o,w,t,v,k,a,l} V _ _ L K Λ S W _ ok c C A)

private theorem temperedAt {G : Index (Quadratic V)} (temp : L.ComponentTemperedInput G)
    (x : Key K) (hi : x.G.degree ≤ G.degree) (ht : x.G.Tempered x.ψ)
    (reg : ¬ ((L.table K).group x).AbelianIndexTwo) : (L.table K).TemperedMembers x := by
  apply ((L.table K).componentMembers_iff_of_not_abelianIndexTwo x reg).mp
  obtain ⟨H,eq,ψ⟩ := x
  subst K
  exact (((L.table H.extension).componentSubset_iff _).mp (temp H hi ψ ht).2).2

variable {A P D}

/-- Use the component form of the tempered hypothesis on the two diagonal
parameters and the smaller packet hypothesis at all three presentations. -/
theorem OrdinaryRows.mixed
    (rows : OrdinaryRows.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} A P D)
    (lift : MixedLiftFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁})
    (lem : MixedLift.Lemmas.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,uc,ul})
    (lemC : StarCaseCLemmas.{u,g,r,i,o,w,t,v,k,a,l,max u ul,max o t,o,b₁,e₁,j₂,m₁,s₁})
    (hc : C.CaseC) (packet : L.PacketInput c.key.G) (temp : L.ComponentTemperedInput c.key.G)
    (range : StandardRange (L.table K)) (cat : BlockTraceCatalog (L.table K))
    (binary : BinaryTempered V) (bound : BinaryBound (L.table K)) (norm : PacketCoordinates.Normalized (L.ops K) P.p) :
    StarPacketMixed (L.ops K) c.X ∧ c.X.D.Equation := by
  obtain ⟨⟨N,real⟩,⟨H,dual⟩⟩ := counts P packet
  have yLt : P.y.G.degree < c.key.G.degree := by rw [P.group]; exact P.smaller
  have innerLt : D.z.G.degree < c.key.G.degree := by
    obtain ⟨m,eq⟩ := D.change.degree
    exact lt_of_le_of_lt (by rw [eq]; exact Nat.le_add_right _ _) yLt
  have compat (x : Key K) (lt : x.G.degree < c.key.G.degree) : (L.ops K).Compatible x := by
    obtain ⟨G,h,ψ⟩ := x
    subst K
    exact (packet.2 G lt ψ).2.1
  obtain ⟨Z,inner⟩ := compat D.z innerLt D.p
  obtain ⟨existence,R,data⟩ := rows N H Z real dual inner
  have mid : P.q.residual.G.degree ≤ P.y.G.degree := by rw [P.q.balance]; omega
  have reg := notBinary P range (L.presents K _) binary bound
  have td := temperedAt temp R.d (by rw [R.groupD]; exact mid.trans yLt.le) R.diagD
    (reg _ (by rw [R.groupD]) (by rw [R.groupD]))
  have te := temperedAt temp R.e (by rw [R.groupE]; exact yLt.le) R.diagE
    (reg _ (by rw [R.groupE]; exact kind_eq P.q.same) (by rw [R.groupE]; exact mid))
  have inputs := data (finiteAction norm) td te
  obtain ⟨Y⟩ := lift lem L c C hc packet range cat P N (fun _ _ => rfl) real existence A.b A.size
    (@Coordinates.ρ.{u,g,r,i,o,w,t,v,k,a,l} V _ _ L K Λ S W _ ok c C A)
    A.H A.hm A.hr A.traces (A.catalog P) norm (R.models inner dual (finiteAction norm) td te)
    R.I R.outside inputs.1 inputs.2
  have mixed := (starPacketC lemC L c C hc packet Y).2
  exact ⟨mixed,mixed.equation⟩

end Langlands.Endoscopy.CoTempered.MixedPlane
