import Langlands.Endoscopy.CoTempered.MixedPlaneRows
import Langlands.Endoscopy.CoTempered.MixedKeyNames
import Langlands.Endoscopy.CoTempered.StarRefinedProof
import Langlands.Endoscopy.CoTempered.OneBlockProof
import Langlands.Endoscopy.CoTempered.ResidualDualityProof
import Langlands.Endoscopy.CoTempered.DiagramRegularityProof
import Langlands.Endoscopy.Classification.DeligneDetection
import Langlands.Endoscopy.Classification.LocalBoundaryProof

/-! # Tempered packets on the original side of the exceptional mixed comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedPlane
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedReplacement
open DeligneDetection MainDiagram MixedScalar
open scoped Classical
universe u g r i o w t v k a l h y₁ z₁ f b₁ e₁ j₂ m₁ s₁
set_option maxHeartbeats 3800000

private theorem trivialOfTrace {n : ℕ} (τ : SL₂ →* ComplexGL n)
    (tr : ∀ d, Matrix.trace (τ d).val = Matrix.trace (τ 1).val) : ∀ d, τ d = 1 := by
  apply (defect_zero τ).mp
  apply Nat.cast_injective (R := ℂ)
  rw [defect_trace, tr DeligneDetection.t,tr (_ ^ 2),tr (_ ^ 3),Nat.cast_zero]
  ring

variable {V : Type t} [Group V] [TopologicalSpace V] {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀}
    {A : Coordinates L c C} (P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl))

local notation "B₀" => L.table K

/-- At the empty endpoint the unswapped residual consists of one block
of Deligne length two and Arthur length one. -/
theorem singleResidual (hd : C.d = 2)
    (empty : natBlocks (MixedShift.replacement c.X C id rfl rfl).blocks.base = 0) :
    ((B₀).P P.p.residual).blocks = {A.names.block (C.ρ,2,1)} := by
  let M := MixedShift.replacement c.X C id rfl rfl
  have hb : M.blocks.base = 0 := by
    apply Multiset.card_eq_zero.mp
    simpa only [natBlocks,Multiset.card_map,Multiset.card_zero] using congrArg Multiset.card empty
  have n : M.blocks.n = 0 := by change C.d - 2 = 0; rw [hd]
  have hr : M.blocks.residual = {(C.ρ,1,2)} := by
    rw [MixedBlocks.residual,hb,Multiset.map_zero,zero_add]
    have eq : (⟨M.blocks.n + 1,by omega⟩ : ℕ+) = 1 := Subtype.ext (by change M.blocks.n + 1 = 1; omega)
    rw [eq]
    rfl
  rw [P.inducing,hr,swap,Multiset.map_singleton,Multiset.map_singleton]

/-- Detect the trivial Arthur action using traces in the original coordinates. -/
theorem residualTempered (hd : C.d = 2)
    (empty : natBlocks (MixedShift.replacement c.X C id rfl rfl).blocks.base = 0) :
    P.p.residual.G.Tempered P.p.residual.ψ := by
  obtain ⟨ρ,he,tr⟩ := (L.presents K P.p.residual).1
  refine ⟨ρ,he,?_⟩
  apply trivialOfTrace (ρ.val.comp (MonoidHom.inr _ SL₂))
  intro d
  change Matrix.trace (ρ.val ((1,1),d)).val = Matrix.trace (ρ.val ((1,1),1)).val
  have mem : ∃ n, (C.ρ,n) ∈ c.X.φ₀ := ⟨C.d,C.mem C.d le_rfl C.dt rfl⟩
  simp only [tr,singleResidual P hd empty,Multiset.map_singleton,Multiset.sum_singleton,
    A.catalog P C.ρ mem]
  rw [trace_arthurBlock,trace_arthurBlock,trace_arthurHom_one,trace_arthurHom_one]

/-- Both parameters on the original side of the smaller comparison are
tempered and both packets are multiplicity free with tempered members. -/
structure TemperedPair : Prop where
  distinct : c.X.block ≠ C.ρ
  residual : P.p.residual.G.Tempered P.p.residual.ψ
  ambient : P.x.G.Tempered P.x.ψ
  inducingPacket : (B₀).TemperedSubset P.p.residual
  packet : (B₀).TemperedSubset P.x

private theorem subsetOfDegree {G : Index (Quadratic V)} (temp : L.ComponentTemperedInput G)
    (bound : BinaryBound (B₀)) (x : Key K) (ht : x.G.Tempered x.ψ)
    (lo : 2 < x.G.degree) (hi : x.G.degree ≤ G.degree) : (B₀).TemperedSubset x := by
  have reg : ¬ ((B₀).group x).AbelianIndexTwo := fun h => (not_le.mpr lo) (bound x h)
  obtain ⟨H,eq,ψ⟩ := x
  subst K
  obtain ⟨mf,mem⟩ := ((L.table H.extension).componentSubset_iff _).mp (temp H hi ψ ht).2
  exact ((L.table H.extension).subset_iff _).mpr
    ⟨mf,((L.table H.extension).componentMembers_iff_of_not_abelianIndexTwo _ reg).mp mem⟩

variable {P} {j : Fin P.q.t} {D : InnerKeys P.q j}

/-- The split plane is strictly below the residual rank. The original GL
block is a line and is distinct from the line of the chain. -/
theorem Conditions.temperedPair (E : Conditions P D) (hd : C.d = 2)
    (empty : natBlocks (MixedShift.replacement c.X C id rfl rfl).blocks.base = 0) :
    TemperedPair P := by
  have lo := residualDegree P D E.base (L.presents K _) E.binary
  rw [P.group₀] at lo
  have hi : P.p.residual.G.degree ≤ P.x.G.degree := by rw [P.p.balance]; omega
  have hb : c.X.D.factors.b = 1 := Subtype.ext (length_one P j E.dim)
  have line : (B₀).C.dim (c.pres.gl c.T.j) = 1 := by
    have dim := E.dim
    rw [P.gl',← A.names.gl,A.names.swap _ (.inl rfl),hb] at dim
    rw [← A.names.gl,hb]
    exact dim
  have distinct : c.X.block ≠ C.ρ := by
    intro he
    rw [← A.names.gl,A.names.dim _ (.inl rfl),he,hb] at line
    have hρ : c.X.dim C.ρ = 1 := by simpa using line
    rw [← (B₀).degree,singleResidual P hd empty,ECR.Catalog.dimension,Multiset.map_singleton,
      Multiset.sum_singleton,A.names.dim _ (.inr ⟨C.d,C.mem C.d le_rfl C.dt rfl⟩),hρ] at lo
    exact (by decide : ¬ 2 < 1 * (2 : ℕ+).val * (1 : ℕ+).val) lo
  have res := residualTempered P hd empty
  have gl (k : Fin P.p.t) : (B₀).C.arthurDim (P.p.gl k) = 1 := by
    rw [P.gl]
    exact Nat.eq_one_of_mul_eq_one_left line
  have amb : P.x.G.Tempered P.x.ψ := by
    apply (L.presents K _).2.mpr
    intro b mem
    rw [P.p.blocks] at mem
    rcases Multiset.mem_add.mp mem with left | right
    · rcases Multiset.mem_add.mp left with inRes | added
      · exact (L.presents K _).2.mp res b inRes
      · obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp added
        exact gl k
    · obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp right
      rw [Function.comp_apply,P.p.selfDual]
      exact gl k
  exact ⟨distinct,res,amb,subsetOfDegree E.temp E.bound _ res lo (hi.trans P.smaller.le),
    subsetOfDegree E.temp E.bound _ amb (lo.trans_le hi) P.smaller.le⟩

set_option maxHeartbeats 6600000 in
/-- The refined model suffices for the paired analytic paths on the
plane branch. The full residual packet has multiplicity one. -/
theorem TemperedPair.diagram (T : TemperedPair P) (norm : PacketCoordinates.Normalized (L.ops K) P.p)
    {N : P.p.Counts} {H : P.q.Counts} {base z : Key K}
    {R : MixedPlane (L.ops K) P.p N P.q H base z (MixedShift.replacement c.X C id rfl rfl).blocks}
    {I : MixedSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h} c C id rfl rfl
      P.p.residual P.q.residual base R.d} {b : Λ} {U : c.blocks.WeilFamily}
    (Y : Auxiliary.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N R I b U)
    (refined : StarRefinedAt.{u,g,r,i,o,t,v,k,a,l,b₁,e₁,j₂,m₁,s₁} L Y.data.T Y.data.mark.hnt Y.data.paired) :
    Y.Diagram.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,b₁,e₁,j₂,m₁,s₁} := by
  exact starRefined.{u,g,r,i,o,t,v,k,a,l,b₁,e₁,j₂,m₁,s₁} oneBlock residualDuality diagramRegularity L
    (p := P.p) (N := N) (y := ⟨Y.sel.occ,Y.data.j⟩) (T := Y.data.T) Y.data.mark Y.data.paired
    Y.data.operator norm (((B₀).subset_iff P.p.residual).mp T.inducingPacket).1 refined

end Langlands.Endoscopy.CoTempered.MixedPlane
