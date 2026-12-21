import Langlands.Endoscopy.CoTempered.MixedSplit
import Langlands.Endoscopy.CoTempered.MixedOperators
import Langlands.Endoscopy.CoTempered.MixedFactorSign

/-! # The operator inputs of the mixed split from the GL Aubert sign -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open ECR MixedReplacement
open scoped Classical

universe u uc l t v w i g r o a

namespace MixedSplitInput

/-- The GL input for one factor comparison `F₀` from the packet of the key `a` to the
packet of the key `b`, for the family `X`. It consists of the representation `π_ψ` of
`⊕ X j` and the representation `π_ψ̂` of the swapped family, each with Arthur's action,
read as the GL rows of `a` and `b`. The actual Aubert complex of `π_ψ` has a terminal
sign `β` on `π_ψ̂`. On the principal matching pairs at `b`, the distribution of the
resulting GL transport is the signed transform of the packet of `a`. ECR1 holds at `b`,
and some principal matching pair at `b` has a nonzero packet sum. -/
structure FactorInput {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
    (hc : letI := (fieldData F E).topology; Continuous σ)
    (ψW : AdditiveCharacter F E)
    (c : Correspondence.FullMap.{u,uc,max u l} (E.asPadicField (p := p)))
    {n : ℕ} {d : Fin n → ℕ} (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j))
    {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,w,i,g,r,o} K} (D : PacketTable.Transfers.{t,v,w,i,g,r,o,a} B)
    {a b : Key K} {P Q : ECR.Parameter.{t,v,w,i} B.C} (ea : B.P a = P) (eb : B.P b = Q)
    (F₀ : MixedPairing.Factor (S := B.S) (ea ▸ B.packet a) (eb ▸ B.packet b)) where
  src : MixedOperators.ArthurRow.{u,uc,l} σ hσ ψW c X
  tgt : MixedOperators.ArthurRow.{u,uc,l} σ hσ ψW c (fun j => swapRep (X j))
  degree : ∑ j, d j = b.G.degree
  srcRow : MixedOperators.Row σ hσ src.rep src.action (D.gl a)
  tgtRow : MixedOperators.Row σ hσ tgt.rep tgt.action (D.gl b)
  β : ℂ
  terminal : MixedOperators.TerminalSign
    (MixedOperators.sourceComplex σ hσ hc src.rep src.finite src.action src.twists)
    tgt.rep tgt.action β
  signed : ∀ shape supported, MixedFactorSign.SignedIdentity D ea eb F₀
    (MixedFactorSign.transport hc degree src.rep src.finite src.action src.twists shape
      supported srcRow tgtRow).cuts
  ecr1 : D.ECR1 b
  nonvanishing : MixedFactorSign.Nonvanishing D b

namespace FactorInput
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}
  {hc : letI := (fieldData F E).topology; Continuous σ} {ψW : AdditiveCharacter F E}
  {c : Correspondence.FullMap.{u,uc,max u l} (E.asPadicField (p := p))}
  {n : ℕ} {d : Fin n → ℕ} {X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}
  {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{t,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,w,i,g,r,o,a} B}
  {a b : Key K} {P Q : ECR.Parameter.{t,v,w,i} B.C} {ea : B.P a = P} {eb : B.P b = Q}
  {F₀ : MixedPairing.Factor (S := B.S) (ea ▸ B.packet a) (eb ▸ B.packet b)}

/-- AGIKMS Lemma 4.4.4 (1), scalar part: the scalar of `F₀` is the terminal sign. -/
theorem beta_eq (I : FactorInput.{u,uc,l} σ hσ hc ψW c X D ea eb F₀) : F₀.beta = I.β :=
  MixedFactorSign.beta_eq_of_terminal (ea := ea) (eb := eb) (hc := hc) (hN := I.degree)
    (rep := I.src.rep) (finite := I.src.finite) (action := I.src.action)
    (twists := I.src.twists) (src := I.srcRow) (tgt := I.tgtRow) (hT := I.terminal)
    (F₀ := F₀) (hS := I.signed) (h1 := I.ecr1) (hn := I.nonvanishing)

/-- The operators of the diagonal transition for `X` and the mixed index `k`, with
quotient scalar the scalar of `F₀`, from the GL statement of AGIKMS Proposition 4.5.2. -/
theorem operators (hGL : MixedOperatorsGLStatement.{u,uc,l})
    (lift : Option (QuadraticWeilLift F E)) (hbase : lift = none → E = baseExtension F)
    (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)
    (hsd : CommonClosureSpectral.IsSelfDual F E ψ μ) (k : Fin n) {ε : ℂ}
    (hpar : ∀ j, HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) (X j).val ε)
    (htemp : ∀ j, j ≠ k → TemperedA (X j)) (hshape : MixedOperators.Shape (X k))
    (hpos : ∀ j, 0 < d j) (hσl : σ = 1 ↔ lift = none) (hψW : ∀ x, ψW (σ x) = ψW x)
    (hcF : Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c)
    (I : FactorInput.{u,uc,l} σ hσ hc ψW c X D ea eb F₀) :
    ∃ O : MixedSign.Operators.{u, max u l} lift ψ μ X k F₀.beta,
      O.σ = σ ∧ ∃ e : O.quot ≃ₗ[ℂ] I.tgt.rep,
        (letI := (fieldData F E).topology
          ∀ g v, e (O.quot.representation g v) = I.tgt.rep.representation g (e v)) ∧
        ∀ v, e (O.compare.A v) = I.tgt.action (e v) := by
  rw [I.beta_eq]
  exact hGL lift hbase ψ μ hsd X k hpar htemp hshape hpos σ hσ hc hσl ψW hψW c hcF
    I.src I.tgt I.β I.terminal

end FactorInput

/-- The operator inputs `MixedSplit.Normalizations` of the mixed split, from the GL
statement of AGIKMS Proposition 4.5.2 and the GL inputs of two factor comparisons:
the positive factor at `0` for the whole hatted family, and the positive factor at `s`
for the family without the distinguished GL occurrence. The negative factor at `0` has
scalar `1`, and the negative factor at `s` has the cross sign of the GL occurrence. -/
theorem normalizations (hGL : MixedOperatorsGLStatement.{u,uc,l})
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)
    (hsd : CommonClosureSpectral.IsSelfDual F E ψ μ)
    {dA dG : ℕ} {A₀ : ARep nonarchimedean (weilSubgroup F E) dA}
    {G : ARep nonarchimedean (weilSubgroup F E) dG} (Y : MixedSplit.Family lift A₀ G)
    (hshape : MixedOperators.Shape (Y.X Y.k.castSucc)) (hpos : ∀ j, 0 < Y.d j)
    (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
    (hc : letI := (fieldData F E).topology; Continuous σ) (hσl : σ = 1 ↔ lift = none)
    (ψW : AdditiveCharacter F E) (hψW : ∀ x, ψW (σ x) = ψW x)
    (c : Correspondence.FullMap.{u,uc,max u l} (E.asPadicField (p := p)))
    (hcF : Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c)
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,w,i,g,r,o,a} B}
    {x y : Key K} (T : MixedPairing.Comparison D y x) (s : A (B.P y).I)
    (whole : FactorInput.{u,uc,l} σ hσ hc ψW c Y.X D (D.choice y 0).pos.eq
      (D.choice x (T.move 0)).pos.eq (T.pos 0))
    (plus : FactorInput.{u,uc,l} σ hσ hc ψW c (fun j : Fin Y.m => Y.X j.castSucc) D
      (D.choice y s).pos.eq (D.choice x (T.move s)).pos.eq (T.pos s))
    (hneg : (T.neg 0).beta = 1)
    (minus : (T.neg s).beta = MixedCross.sign lift (d := fun _ : Fin 1 => Y.d (Fin.last Y.m))
      (fun _ => Y.X (Fin.last Y.m))) :
    Nonempty (MixedSplit.Normalizations.{u,t,v,w,i,g,r,o,a,max u l} lift A₀ G ψ μ Y T s) := by
  obtain ⟨O₁, -⟩ := whole.operators hGL lift Y.base ψ μ hsd Y.k.castSucc Y.parity Y.temp
    hshape hpos hσl hψW hcF
  obtain ⟨O₂, -⟩ := plus.operators hGL lift Y.base ψ μ hsd Y.k
    (fun j => Y.parity j.castSucc)
    (fun j hj => Y.temp j.castSucc fun h => hj (Fin.castSucc_injective _ h))
    hshape (fun j => hpos j.castSucc) hσl hψW hcF
  have h0 : T.beta 0 = (T.pos 0).beta := by
    rw [MixedPairing.Comparison.beta, hneg, mul_one]
  exact ⟨{ whole := h0 ▸ O₁, plus := O₂, minus := minus }⟩

/-- The quotient of scalars `T.beta 0 / T.beta s` that compares the pairings at `T.move s`
and `s` on a singleton fiber: it is the terminal GL sign of the whole hatted family
divided by the product of the terminal GL sign of the family without the GL occurrence
and the cross sign of that occurrence. -/
theorem beta_quotient {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) {dA dG : ℕ}
    {A₀ : ARep nonarchimedean (weilSubgroup F E) dA}
    {G : ARep nonarchimedean (weilSubgroup F E) dG} (Y : MixedSplit.Family lift A₀ G)
    {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}
    {hc : letI := (fieldData F E).topology; Continuous σ} {ψW : AdditiveCharacter F E}
    {c : Correspondence.FullMap.{u,uc,max u l} (E.asPadicField (p := p))}
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,w,i,g,r,o,a} B}
    {x y : Key K} (T : MixedPairing.Comparison D y x) (s : A (B.P y).I)
    (whole : FactorInput.{u,uc,l} σ hσ hc ψW c Y.X D (D.choice y 0).pos.eq
      (D.choice x (T.move 0)).pos.eq (T.pos 0))
    (plus : FactorInput.{u,uc,l} σ hσ hc ψW c (fun j : Fin Y.m => Y.X j.castSucc) D
      (D.choice y s).pos.eq (D.choice x (T.move s)).pos.eq (T.pos s))
    (hneg : (T.neg 0).beta = 1)
    (minus : (T.neg s).beta = MixedCross.sign lift (d := fun _ : Fin 1 => Y.d (Fin.last Y.m))
      (fun _ => Y.X (Fin.last Y.m))) :
    T.beta 0 / T.beta s = whole.β / (plus.β * MixedCross.sign lift
      (d := fun _ : Fin 1 => Y.d (Fin.last Y.m)) (fun _ => Y.X (Fin.last Y.m))) := by
  rw [MixedPairing.Comparison.beta, MixedPairing.Comparison.beta, hneg, mul_one, minus,
    whole.beta_eq, plus.beta_eq]

end MixedSplitInput
end Langlands.Endoscopy.CoTempered
