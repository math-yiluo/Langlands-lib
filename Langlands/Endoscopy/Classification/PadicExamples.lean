import Langlands.Endoscopy.Classification.UnitaryLinePacket
import Langlands.Endoscopy.Classification.PadicAssembly
import Langlands.Endoscopy.Classification.LateComparisonProof

/-! # Small standard degrees in the p-adic induction -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Weil.Local Tempered Tempered.InducedLabels SimultaneousTransfer
open Parameter Parameter.LocalKind Index
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
universe u v w i g r o a l b m d h f j k n z y s t q e₀ j₀ z₀ b₀ l₀

section Small
variable {W : Type u} [Group W] [TopologicalSpace W] {G : Index (Quadratic W)}

/-- Every parameter below standard degree two belongs to both ranges. -/
theorem Index.small_parameters (le : G.degree ≤ 1) (ψ : G.Param) :
    G.Tempered ψ ∧ G.CoTempered ψ := by
  have small : ∀ N : ℕ, N ≤ 1 → ∀ (τ : SL₂ →* ComplexGL N) (a : SL₂), τ a = 1 := by
    rintro (_|N) h τ a
    · apply Units.ext
      ext j
      exact Fin.elim0 j
    · have : N = 0 := by omega
      subst N
      exact trivial_on_line τ a
  obtain ⟨ρ,he,_⟩ := ψ.property
  refine ⟨⟨ρ,he,fun a => small _ le (ρ.val.comp (MonoidHom.inr _ _)) a⟩,
    (G.coTempered_iff_deligne ψ ρ he).mpr ?_⟩
  exact fun d => small _ le (ρ.val.comp ((MonoidHom.inl _ _).comp (MonoidHom.inr _ _))) d

/-- The same packet character evaluates the principal transfer, the endoscopic
product, and every normalized self-intertwining trace. -/
def LocalSystem.LineRelations (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)) (ψ : G.Param) : Prop :=
  let x := G.key ψ
  let B := L.table G.extension
  let D := L.transfer G.extension
  let R := L.ops G.extension
  B.TemperedMembers x ∧ B.UnitaryMembers x ∧ R.Scalar x ∧ L.PointRelations G ψ ∧
    ∃ j : (B.packet x).Occ, (∀ k, k = j) ∧ (B.packet x).pairing j = 1 ∧
      let Θ := B.S.theta (B.P x).group ((B.packet x).label j)
      (∀ s f, B.pointDistribution (B.P x) (B.packet x) s f = Θ f) ∧
      (∀ f h, (D.L x).matching (D.L x).principal f h → (D.L x).extendedTheta f = Θ h.val) ∧
      (∀ s f, B.S.Support (B.P x) s f → ∀ h, (D.E x s).Matches f h →
        B.pointProduct (D.E x s) h = Θ f) ∧
      ∀ (p : B.Presentation x) (z : p.Word) f, R.pointValue p z f = Θ f

/-- The global comparison and discrete realization for just one parameter,
required only if its good blocks are distinct and exhaust the parameter. -/
def LocalSystem.EarlierAt (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (G : Index (Quadratic W)) (ψ : G.Param) : Prop :=
  L.GlobalCase G ψ → ∃ X : (L.row.transfer G.extension).Fibre.{u,v,w,i,g,r,o,a,e₀,j₀,z₀} (G.key ψ),
    X.Discrete.{u,v,w,i,g,r,o,a,e₀,j₀,z₀,b₀} ∧ X.Earlier

end Small

namespace LocalSystem
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (L : LocalSystem.{u,v,w,i,u,max (u+1) r,o,a} (localWeilGroup F))
    (C : Comparisons (localWeilGroup F)) (G : Index (Quadratic (localWeilGroup F)))
    (row : TablePlace.{u,v,w,i,u,max (u+1) r,o,a} → Prop → Prop)

variable {F L C G row} {N : ℕ}
    (rules : PadicCoPrinciples.{u,v,w,i,r,o,a,l,d,y,s,t,q} row)
    (stages : PadicStagesStatement.{u,v,w,i,max (u+1) r,o,a,e₀,j₀,z₀,b₀,l₀})
    (trace : ParabolicChart.OrdinaryInductionTraceStatement.{u,max (u+1) r})
    (inputs : L.PadicRowsThrough.{u,v,w,i,r,o,a,l,b,m,d,h,f,j,k,n,z,y,s,t,q,e₀,j₀,z₀,b₀,l₀}
      F C row N)
    (prior : L.PadicPrior.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C N)

/-- Below a bound of at most two there is no late global case. -/
theorem PadicPrior.of_small (le : N ≤ 2) (spec : ∀ H, Index.degree H < N → C.spectral H) :
    L.PadicPrior.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C N := by
  intro H lt _ _ _
  exact ⟨fun ψ hg => (hg.2.1 (small_parameters (G := H) (by omega) ψ).1).elim,
    fun _ => spec H lt⟩

theorem PadicAt.line (loc : L.PadicAt.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C G)
    (hd : G.degree = 1) (ψ : G.Param) : L.LineRelations G ψ := by
  let x := G.key ψ
  let B := L.table G.extension
  have h1 : x.G.degree = 1 := hd
  obtain ⟨ht,hc⟩ := small_parameters hd.le ψ
  obtain ⟨subset,bij,_⟩ := loc.tempered ψ ht
  obtain ⟨rel,_,scalar⟩ := loc.co ψ hc
  obtain ⟨j,uniq,hj,ev⟩ := B.one_character (x := x) h1 bij
  have hi : B.pointIndex (B.P x).group = 1 := by
    rw [PacketTable.pointIndex, B.components _ (by rw [B.group_eq,h1]; decide), B.kind, B.group_eq]
    generalize x.G = H at h1 ⊢
    cases H <;> simp [Index.degree,Index.kind,ECR.Kind.index] at h1 ⊢
  have hne : ¬ (B.group x).AbelianIndexTwo := fun h => (by decide : (1 : ℕ) ≠ 2) (hi.symm.trans h.1)
  refine ⟨(B.componentMembers_iff_of_not_abelianIndexTwo x hne).mp
    ((B.componentSubset_iff x).mp subset).2, loc.positive ψ (fun h => h.2.1 ht),
    scalar, rel, j, uniq, hj, ev, ?_, ?_, ?_⟩
  · exact fun f h hm => (rel.1.2.1 f h hm).trans (ev _ _)
  · exact fun s f hs h hm => (rel.1.2.2 s f hs h hm).trans (ev _ _)
  · exact fun p z f => (rel.2.2 p z f).1.symm.trans (ev _ _)

/-- The earlier comparison for other parameters of the same degree can be omitted. -/
theorem PadicAt.unitaryAt (loc : L.PadicAt.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C G)
    (ψ : G.Param) (src : L.EarlierAt.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} G ψ) :
    (L.table G.extension).UnitaryMembers (G.key ψ) := by
  by_cases h : L.GlobalCase G ψ
  · obtain ⟨X,disc,he⟩ := src h
    exact X.unitary_members h.1 (X.extract (loc.allRows ψ).1.2.2 he) disc
  exact loc.positive ψ h

include rules stages trace inputs

/-- Recover the endpoint convention already present at standard degree zero. -/
theorem PadicCoPrinciples.endpoints : ∀ K, (L.table K).TrivialEndpoint := by
  let H : Index (Quadratic (localWeilGroup F)) := oddSO 0
  let D := L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C
  have below : (L.row.componentClaims D).Below H := fun _ lt => (Nat.not_lt_zero _ lt).elim
  have step := (stages F L.row C row rules.steps trace).1 0 (inputs.degree 0 (Nat.zero_le N)) H rfl
  obtain ⟨hp,_,ht⟩ := step.2.1 below
  have data := inputs.aux H (Nat.zero_le N) below hp ((L.row.componentHypothesis511_iff D H).mpr ht)
  exact data.generators.endpoint

/-- In particular this applies to `trivialUnitaryLine E`. -/
theorem PadicCoPrinciples.unitaryLine (bound : N = 1)
    (spec : ∀ H, Index.degree H = 0 → C.spectral H)
    (E : Quadratic (localWeilGroup F)) (ψ : (unitary E 1).Param) :
    L.LineRelations (unitary E 1) ψ := by
  have prior := PadicPrior.of_small (F := F) (L := L) (C := C) (N := N) (by omega)
    (fun H h => spec H (by omega))
  have loc := (rules.through (G := unitary E 1) stages trace inputs prior bound.ge).2
  exact loc.line rfl ψ

/-- The two SO₃ planes and every parameter on split O₂ at one common bound. -/
theorem PadicCoPrinciples.planes (bound : N = 2)
    (spec : ∀ H, Index.degree H < 2 → C.spectral H) :
    let W := localWeilGroup F
    let x := (oddSO 1).key (plane W true)
    L.row.PlaneCharacter ∧ (L.table none).UnitaryMembers ((oddSO 1).key (plane W false)) ∧
      L.row.OrthogonalPlane ∧ L.ArthurShape ∧ L.ArthurTrace ∧
      L.PointRelations (oddSO 1) (plane W true) ∧ ((L.table none).packet x).MultiplicityFree ∧
      (L.ops none).Scalar x ∧
      (L.EarlierAt.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} (oddSO 1) (plane W true) →
        (L.table none).UnitaryMembers x) := by
  intro W x
  have prior := PadicPrior.of_small (F := F) (L := L) (C := C) (N := N) bound.le
    (fun H h => spec H (h.trans_le bound.le))
  have odd := (rules.through (G := oddSO 1) stages trace inputs prior bound.ge).2
  have even := (rules.through (G := splitEven 1) stages trace inputs prior bound.ge).2
  have ep := rules.endpoints stages trace inputs none
  obtain ⟨rel,free,scalar⟩ := odd.co _ (arthur_coTempered W)
  exact ⟨L.row.planeCharacter (odd.allRows (plane W false)).1,
    odd.positive _ (fun h => h.2.1 (deligne_tempered W)), L.row.orthogonalPlane even.allRows,
    L.arthurShape ep, L.arthurTrace ep rel.1, rel, free, scalar, odd.unitaryAt _⟩

include prior in
/-- Both local normalizations for the mixed plane of SO₅ precede its own
unitarity comparison, even though neither pure range contains it. -/
theorem PadicCoPrinciples.mixed (le : 4 ≤ N) :
    let W := localWeilGroup F
    let ψ := mixedPlane W
    ¬ (oddSO 2).Tempered ψ ∧ ¬ (oddSO 2).CoTempered ψ ∧
      L.PointRelations (oddSO 2) ψ ∧ L.row.Relations (oddSO 2) ψ ∧
      (L.EarlierAt.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} (oddSO 2) ψ →
        (L.table none).UnitaryMembers ((oddSO 2).key ψ)) := by
  intro W ψ
  have loc := (rules.through (G := oddSO 2) stages trace inputs prior le).2
  exact ⟨mixedPlane_not_tempered W, mixedPlane_not_coTempered W,
    loc.relations ψ, loc.allRows ψ, loc.unitaryAt ψ⟩

end LocalSystem
end Langlands.Endoscopy.Classification
