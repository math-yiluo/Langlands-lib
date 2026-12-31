import Langlands.Endoscopy.Tempered.OrderedSignedSourceStatement
import Langlands.Endoscopy.Tempered.OrderedTemperedMatching
import Langlands.Endoscopy.Tempered.BlockSources
import Langlands.Endoscopy.Tempered.CharacterProductProof
import Langlands.Endoscopy.CoTempered.ComponentOrderedFibersProof

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet CoTempered PacketTable.Transfers Whittaker
open scoped Classical

universe u t v k i g r o a l f b d j m q e h

namespace OrderedSigned

private theorem axis {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)]
    (M : ∀ i, Subgroup (G i)) (χ : ∀ i, M i →* ℂˣ) (j : ι) (n : M j) :
    ∃ z : Subgroup.pi Set.univ M, z.val = Pi.mulSingle j n.val ∧
      DirectProduct.whittakerCharacter M χ z = χ j n := by
  let z : Subgroup.pi Set.univ M :=
    ⟨Pi.mulSingle j n.val, (Subgroup.mulSingle_mem_pi j n.val).mpr fun _ => n.property⟩
  refine ⟨z, rfl, ?_⟩
  rw [DirectProduct.whittakerCharacter_apply, Fintype.prod_eq_single j]
  · exact congrArg (χ j) (Subtype.ext (Pi.mulSingle_eq_same _ _))
  · intro i hi
    have h : DirectProduct.subgroupCoordinate M i z = 1 :=
      Subtype.ext (Pi.mulSingle_eq_of_ne hi _)
    rw [h, map_one]

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {x : Key K}

private theorem occurrence {N : Subgroup (B.group x).X} {χ : N →* ℂˣ}
    {hn : N ≤ residualGroup B x}
    (sel : ResidualSelection.{t,v,k,i,g,max g r,o,j,m,q} B x N χ hn) :
    Nonempty (B.packet x).Occ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, cover, _, _, _, pick, _, hg⟩ := sel
  obtain ⟨a, _⟩ := hg
  obtain ⟨b, _⟩ := cover (pick a)
  exact ⟨b⟩

private theorem positive (ho : OrderedSwap.Outer B x) : 0 < x.G.degree := by
  obtain ⟨he, hn⟩ := ho
  rw [B.kind, B.group_eq] at he
  generalize x.G = G at he hn ⊢
  cases G with
  | evenO n disc v =>
    cases n with
    | zero =>
      obtain rfl := v rfl
      exact False.elim (hn rfl)
    | succ n => simp [Index.degree]
  | _ => contradiction

private theorem outside (I : OrderedSwap.Reflections B) (s : Packet.A (B.P x).I)
    (hs : OrderedSwap.shift I x s ≠ 1) :
    OrderedSwap.Outer B x ∧ s ∉ (B.P x).family.plus := by
  unfold OrderedSwap.shift at hs
  split at hs
  · next ho => exact ⟨ho, fun hp => hs (ite_eq_left hp)⟩
  · exact False.elim (hs rfl)

end OrderedSigned

set_option maxHeartbeats 4000000 in
/-- Build the ordered parabolic from the normalized GL sources, and take
its simultaneous matching descent as the actual family for the chosen word. -/
theorem orderedSignedSource : OrderedSignedSourceStatement.{u,t,v,k,i,g,r,o,a,l,f,b,d,j,m,q,e,h} := by
  intro hi hl P Λ S A I F y ε ht hx temp hy lower N₀ ξ endpoint selection detect θ N χ lift
    coords unpaired Y geom orbit M η
  have ty : y.G.Tempered y.ψ := by
    have h := hx.2.mp temp
    rw [P.p.blocks] at h
    apply hy.2.mpr
    intro c hc
    exact h c (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hc))))
  obtain ⟨paired, _, free, even⟩ := lower y rfl (P.p.proper ht).smaller ty
  have occ : Nonempty P.residualOcc := by
    by_cases he : y.G = Index.splitEven 0
    · exact (endpoint he).2
    · obtain ⟨_, hs⟩ := selection he
      exact OrderedSigned.occurrence hs
  have cls : Nonempty P.p.Class := occ.map (P.B.packet y).toSupport
  -- Use the normalization law for every descent when constructing the parabolic.
  obtain ⟨T, hT, _, normalized⟩ := blockSources.{t,v,k,i,g,max g r,o,a,e,h}
    P.R P.p ht (fun _ => cls) θ N χ lift coords
  let C : OrderedSwap.Parabolic.{u,t,v,k,i,g,r,o,a,l,f,b,d} I A P.R P.p :=
    { unpaired := unpaired
      θ := θ
      T := T
      F := F
      involution := fun j => (coords j ((P.p.proper ht).gl_smaller j)).line.2
      lift := lift
      Y := Y
      geometry := geom
      orbit := fun U hu => orbit U hu.1 (fun j => ((normalized U hu).2 j).2.2.1) }
  have reduced : ∀ z : Key P.K, z.G = y.G → z.G.Smaller P.x.G → z.G.Tempered z.ψ →
      P.D.ECR2 z ∧ ∀ h : OrderedSwap.Outer P.B z, (P.B.packet z).MultiplicityFree ∧
        OrderedSwap.Fibers.{t,v,k,i,g,r,o,i,i} I z h := by
    intro z hz sm tz
    obtain ⟨hp, he, hf, hact⟩ := lower z hz sm tz
    exact ⟨he, fun ho => ⟨hf, componentOrderedFibers.{t,v,k,i,g,r,o,a}.1 P.B I z hp hf
      (hact ho).1 (hact ho).2 ho⟩⟩
  obtain ⟨_, _, comp, U, hU, lifts, _, hmatch⟩ :=
    orderedTemperedMatching.{u,t,v,k,i,g,r,o,a,l,f,b,d,i,i} hi hl C ht hx temp hy reduced
  -- Only the matching witness is specialized to this word. The family U stays fixed.
  obtain ⟨matchWord⟩ := hmatch P.z.toWeyl P.z.s₀
  let D : P.SignedSource.{t,v,k,i,g,max g r,o,a,j,m,q,e,h} :=
    { proper := ht
      presents := hx
      tempered := temp
      paired := paired
      free := free
      lower := fun z hz sm tz => (reduced z hz sm tz).1
      ε := ε
      N₀ := N₀
      ξ := ξ
      residual := by
        by_cases he : y.G = Index.splitEven 0
        · exact .inr ⟨(endpoint he).1, he, (comp P.z.s₀).2.1 he⟩
        · refine .inl ⟨(comp P.z.s₀).1 he, selection he, fun hε => ?_⟩
          obtain ⟨ho, hs⟩ := OrderedSigned.outside I P.z.s₀ hε
          exact ⟨OrderedSigned.positive ho, (even ho).1.1, detect ho hs⟩
      θ := θ
      sources := T
      N := N
      ψ := χ
      coords := fun j hj => ⟨(hT j).1, (hT j).2, coords j hj⟩
      Y := U
      F := F
      descends := hU
      lifts := lifts
      matching := matchWord
      A := Subgroup.pi Set.univ M
      α := η
      axis := OrderedSigned.axis M (fun j => χ (P.p.gl j))
      projects := fun z j => z.property j (Set.mem_univ j) }
  exact ⟨C, rfl, rfl, rfl, fun s => (comp s).2.2, D, rfl, rfl, hU, rfl, rfl, hmatch⟩

end Langlands.Endoscopy.Tempered
