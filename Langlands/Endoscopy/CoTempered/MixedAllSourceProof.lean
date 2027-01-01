import Langlands.Endoscopy.CoTempered.MixedAllSource
import Langlands.Endoscopy.Classification.PrincipalPoint
import Langlands.BaseChange.TwistedCharacter.LinearIndependence

/-! # The mixed comparison source from the individual GL and ordered transfers -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedAllSource
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open PacketTable MixedAmbientFamily MixedComparisonKeys MixedAllFactors
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Langlands.BaseChange
open scoped Classical
universe u g r i o w t v k a l uc ul n
set_option maxHeartbeats 4600000

section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : B.Transfers.{t,v,k,i,g,r,o,a}}
    {J : B.Duality} {a b : Key K}

/-- A twisted character of the prescribed principal GL representation has
a test of value one when the twist is a continuous involution. -/
theorem extended_test (hc : Continuous (D.gl b).twist)
    (ht : Function.Involutive (D.gl b).twist) : ∃ f, (D.L b).extendedTheta f = 1 := by
  let R := D.gl b
  obtain ⟨f,hf⟩ := exists_twistedDistribution_test_values R.glGroup.haar R.twist
    (exists_compact_openSubgroup_symm_mem R.twist hc 2 (by decide) (fun g => ht g))
    (V := fun _ : Unit => R.glGroup.model R.rep)
    (fun _ => (R.glGroup.model R.rep).representation) (fun _ => R.rep.property)
    (fun _ => R.rep.val.exists_eq.choose_spec.choose)
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim) (fun _ => R.extension.toLinearMap)
    (fun _ g => LinearMap.ext (R.intertwines g)) (fun _ => R.extension.injective) (fun _ => 1)
  exact ⟨f, hf ()⟩

/-- The target row identifies the automorphism in the packet table with the
pinned involution. Smooth transfer of the interpolating test and ECR1 give
nonvanishing without assumptions on packet multiplicities. -/
theorem nonvanishing {q : ℕ} [Fact q.Prime] {F : PadicField.{u} q} {E : Extension F}
    {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}
    {hc : letI := (fieldData F E).topology; Continuous σ}
    {ψW : AdditiveCharacter F E}
    {cor : Correspondence.FullMap.{u,uc,max u ul} (E.asPadicField (p := q))}
    {m : ℕ} {d : Fin m → ℕ} {Z : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}
    (rows : PositiveRows.{u,g,r,i,o,t,v,k,a,uc,ul} σ hσ hc ψW cor D J Z a b)
    (smooth : FromGL D b) (h1 : D.ECR1 b) : MixedFactorSign.Nonvanishing D b := by
  obtain ⟨P⟩ := rows.2.2.1
  let := (fieldData F E).topology
  let := (fieldData F E).valuativeRel
  let := (fieldData F E).localField
  let e := P.tgtRow.group
  have ht : Function.Involutive (D.gl b).twist := by
    intro x
    obtain ⟨g,rfl⟩ := e.surjective x
    change (D.gl b).twist ((D.gl b).twist (P.tgtRow.group g)) = _
    rw [← P.tgtRow.twist, ← P.tgtRow.twist, glTwist_glTwist]
  have he : (⇑(D.gl b).twist) = e ∘ (glTwist σ _ hσ) ∘ e.symm := by
    funext x
    change (D.gl b).twist x = P.tgtRow.group (glTwist σ _ hσ (P.tgtRow.group.symm x))
    rw [P.tgtRow.twist, ContinuousMulEquiv.apply_symm_apply]
  have hcont : Continuous (D.gl b).twist := by
    rw [he]
    exact e.continuous.comp ((continuous_glTwist σ _ hσ hc).comp e.symm.continuous)
  obtain ⟨f,hf⟩ := extended_test hcont ht
  obtain ⟨t,hm⟩ := smooth f
  exact ⟨f,t,hm, by rw [← h1 f t hm, hf]; exact one_ne_zero⟩

private theorem input {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (H : F.TopologicalData)
    (hz : AtZero J) (hg : a.G = b.G) (ha : D.ECR1 a) (hb : D.ECR1 b)
    (hp : a.G.degree ≠ 0 → PrincipalComparison.{u,g,r,i,o,t,v,k,a,ul} D H J a b) :
    ∃ β, Input.{t,v,k,i,g,r,o,a,u,ul} D J H a b β := by
  by_cases h : a.G.degree = 0
  · exact ⟨1, .inl ⟨h, hg, rfl, hz a h⟩⟩
  obtain ⟨hm, β, hs, Y, ht⟩ := hp h
  exact ⟨β, .inr ⟨hs, ha, hb, hm, Y, ht⟩⟩

end

section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {I : MixedKeys.Names c} {P : MixedKeys.Pair c I (MixedShift.replacement c.X C dual hρ hg)}
    {T : MixedAllMove.Data P} {U : (L.table K).AubertFamily.{t,v,k,i,g,r,o,n} G.degree}

/-- Use the assigned Aubert family on any co-tempered negative target factor. -/
def negative (A : MixedAllAlign.Aligned T G)
    (common : Conditions (L.transfer K) U.J P.y P.x T.move)
    (assigned : U.Assigned) (star : U.Star) (s : Packet.A ((L.table K).P P.y).I)
    (hc : let z := ((L.transfer K).choice P.x (T.move s)).neg.key
          z.G.CoTempered z.ψ) : (L.transfer K).Negative U.R U.J P.y P.x s (T.move s) := by
  let R := U.source _ (A.facts.target.neg (T.move s)).1.le hc
  have eq := (A.neg s).key R.swap
  refine PacketTable.Transfers.Negative.ofFamily U (A.facts.target.neg (T.move s)).1.le
    hc eq (common.onto _) ?_ (L.presents K _) assigned star
  have h : ((L.table K).P ((L.transfer K).choice P.x (T.move s)).neg.key).group =
      ((L.transfer K).E P.y s).split.neg.param.group := by
    refine R.swap.group_eq.symm.trans ?_
    exact congrArg ECR.Parameter.group ((congrArg (L.table K).P eq.symm).trans
      ((L.transfer K).choice P.y s).neg.eq)
  rw [h]
  exact common.negSquare s

end

/-- Assemble all the principal, co-tempered and degree-zero comparisons. -/
theorem allSource : AllSourceStatement.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n} := by
  intro h lem hat V _ _ K L G Λ S W _ ok c C dual hρ hg I P T U X E M hc A assigned star hm geom d
  have common := h lem A hm geom
  let s₁ := T.move.symm (P.p.component P.p.flipAll)
  obtain ⟨Y,hY⟩ := exists_hatted (E := E) (hρ := hρ) (hg := hg) hat hc d.parity d.oldParity
    d.glParity d.τ d.trivial d.constituent d.mixed
  obtain ⟨whole,plus⟩ := d.rows Y hY
  refine ⟨{
    common := common
    R₀ := U.R
    σ := d.σ
    hσ := d.hσ
    continuous := d.continuous
    split := d.split
    ψW := d.ψW
    invariant := d.invariant
    cor := d.cor
    full := d.full
    block := c.pres.gl c.T.j
    minus := A.facts.minus
    classes := d.classes
    classes_dual := by
      intro cl
      have e := d.classes_dual cl
      revert e
      cases c.X.D.factors.lift <;> exact id
    classes_block := d.classes_block
    parity := d.parity
    oldParity := d.oldParity
    glParity := d.glParity
    nonvanishing := nonvanishing whole (d.matching 0 (.inl rfl)).2 (A.principal 0).2
    nonvanishing' := nonvanishing plus (d.matching s₁ (.inr rfl)).2 (A.principal s₁).2
    Y := Y
    hatted := hY
    whole := whole
    plus := plus
    principal := fun s hs => ⟨(A.principal s).1, (A.principal s).2, (d.matching s hs).1⟩
    zeroGroup := (A.neg 0).group
    zeroDual := d.zero _ (Transfers.negative_degree_zero (L.transfer K) P.y)
    singleton := A.singleton U common assigned star
    otherPos := ?_
    otherNeg := ?_ }⟩
  · intro s h₀ h₁
    exact input _ d.zero (A.pos s).group (A.principal s).1 (A.principal s).2 (d.pos s h₀ h₁)
  · intro s h₀ h₁
    let b := ((L.transfer K).choice P.x (T.move s)).neg.key
    by_cases ht : b.G.CoTempered b.ψ
    · let N := negative (U := U) A common assigned star s ht
      exact ⟨N.factor.beta, .inr ⟨N,rfl⟩⟩
    obtain ⟨γ,hγ⟩ := input (fieldData c.X.D.factors.F c.X.D.factors.E) d.zero (A.neg s).group
      (A.facts.source.neg s).2 (A.facts.target.neg _).2 (fun hdeg => d.neg s h₀ h₁ hdeg ht)
    exact ⟨γ, .inl hγ⟩

end Langlands.Endoscopy.CoTempered.MixedAllSource
