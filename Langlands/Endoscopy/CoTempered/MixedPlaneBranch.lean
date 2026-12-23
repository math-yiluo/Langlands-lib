import Langlands.Endoscopy.CoTempered.MixedPlaneFamilyMark
import Langlands.Endoscopy.CoTempered.MixedBranch
import Langlands.Endoscopy.CoTempered.MixedProductsFamily
import Langlands.Endoscopy.CoTempered.MixedEnlargementFamily
import Langlands.Endoscopy.CoTempered.MixedReplacementProof
import Langlands.Endoscopy.CoTempered.JacquetAmbientProof
import Langlands.Endoscopy.CoTempered.JacquetCriterionProof

/-! # The two product models and the split comparison at an inner plane -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedPlane
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u g r i o w t v k a l h s y₁ z₁ f j₁ z₂ uc ul
set_option maxHeartbeats 3500000

-- The enlargement uses the common universe of the two sets of labels.
set_option linter.checkUnivs false in
/-- The Jacquet bounds, product computations and GL operator statements used
at the marked summand. -/
structure BranchLemmas : Prop where
  tail : MixedTailFamilyStatement.{w,max o t,max (r+1) g v,i,o,max g (r+1),g,r,g,r}
  character : MixedCharacterFamilyStatement.{w,max o t,g,r}
  enlarge : MixedEnlargementFamilyStatement.{w,max o t,g,r}
  products : MixedProductsFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,h,s,y₁,z₁,u,f,j₁,z₂}
  standard : MixedStandardStatement.{u,g,r,i,o,w,t,v,k,a,l,s,y₁,z₁}
  insertion : MixedInsertionStatement.{g,r,l,z₂,j₁}
  hatted : MixedHattedStatement.{u,g,r,i,o,w,t,v,k}
  block : MixedBlockShapeStatement.{u}
  operators : MixedOperatorsGLStatement.{u,uc,ul}

private theorem transport {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {m n : ℕ} {A : ARep nonarchimedean (weilSubgroup F E) m}
    {B : ARep nonarchimedean (weilSubgroup F E) n} (hd : m = n) (h : HEq A B)
    (P : ∀ {d : ℕ}, ARep nonarchimedean (weilSubgroup F E) d → Prop) : P A ↔ P B := by
  subst n
  rw [eq_of_heq h]

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {x y base z : Key K} {p : B.Presentation x} {N : p.Counts} {q : B.Presentation y} {H : q.Counts}
    {A : MixedPlane R p N q H base z (MixedShift.replacement c.X C dual hρ hg).blocks}
    {I : MixedSelect.FamilyInput.{u,g,r,i,o,w,t,v,k,a,l,h} c C dual hρ hg p.residual q.residual base A.d}
    {T : MixedPairing.Comparison J y x}

/-- The ambient laws transport the original signs, so the case (4c)
calculation for the derivative family applies after adjoining the GL pair. -/
theorem FamilyMarked.enlargement (D : FamilyMarked A I T)
    (enlarge : MixedEnlargementFamilyStatement.{w,max o t,g,r})
    (char : MixedCharacterFamilyStatement.{w,max o t,g,r})
    (hc : C.CaseC) (fixed : ∀ z ∈ c.X.φ₀, dual z.1 = z.1) : D.Enlargement := by
  let Z := I.T.spectrum
  have laws := jacquetAmbient D.amb
  have criterion : Z.system.Criterion :=
    jacquetCriterion Z (fun σ b e _ _ => TableOcc.gen_sq I.T.L σ b e) I.T.top
  have values : ∀ b e, (b,e) ∈ c.X.φ₀ → c.X.p₀ b e = Z.system.cotValue I.swap.occ b e := by
    intro b e he
    exact (I.swap.values c.lengthParity b e he).trans
      (congrArg (fun φ => correction φ b e * TableOcc.gen I.T.L I.swap.occ b e) I.swap.param.symm)
  have hd : c.X.D.b < C.d := by rw [D.length]; exact C.hd
  exact enlarge mixedReplacement char C dual (c.X.block,c.X.D.factors.b) hρ hg Z.system
    I.swap.occ (D.amb.dual c.y.2) hc (.inr hd)
    (fun z hz => ⟨c.blocks.length_pos hz,fixed z hz⟩) I.swap.param values
    (laws.param c.y.2) (laws.restrict c.y.2) criterion

/-- The selected order, insertion, and split factors determine the sign
comparison for the inner plane. -/
theorem FamilyMarked.branch (D : FamilyMarked A I T)
    (lem : BranchLemmas.{u,g,r,i,o,w,t,v,k,a,l,h,s,y₁,z₁,f,j₁,z₂,uc,ul})
    (hc : C.CaseC) (fixed : ∀ z ∈ c.X.φ₀, dual z.1 = z.1)
    (sel : MixedSelect.FamilySelected I)
    (M : MixedMember.Input.{u,g,r,i,o,w,t,v,k,a,l,s,y₁,z₁} c C p N sel.occ)
    {X : StarData.{u,g,r,i,o}} (E : MixedGamma.Expansion c.X C X)
    {U : StarKeyData X B p} {j : N.Summand ((B.packet p.residual).label sel.occ)}
    (mark : StarMarked R S U N ⟨sel.occ,j⟩)
    (factors : X.factors = M.factors) (residual : X.residual = c.X.D.residual)
    (line : mark.ρ = c.mark.ρ) (kept : mark.hnt.m₀ = M.m)
    {b : Λ} (basis : JacquetBasisA c C b) (eq : M.b = b)
    (shape : SimConj (fun t => (E.A.val t).val) (arthurBlock (basis.ρ C.ρ) (C.d - 1).toPNat' 2))
    (first : MixedProducts.FamilyFirst.{u,g,r,i,o,w,t,v,k,a,l,h,s,y₁,z₁,u,f} sel M)
    (second : MixedProducts.FamilySecond.{u,g,r,i,o,w,t,v,k,a,l,h,s,y₁,z₁,u,f,j₁,z₂} sel M X
      (N.matchOcc ⟨sel.occ,j⟩))
    (read : ∀ v, I.run.U.symm ⟨(B.P y).group,v⟩ = ⟨(B.P x).group,T.dual v⟩)
    (G : MixedBranch.Factors.{u,g,r,i,o,w,t,v,k,a,l,uc,ul} (p := p) (hρ := hρ) (hg := hg) E T) :
    Nonempty (Same.{u,g,r,i,o,w,t,v,k,a,max u ul,max o t,o} E ⟨sel.occ,j⟩ A) := by
  have labels : c.mark.ρ = M.b → c.X.block = C.ρ := by
    intro same
    apply c.blocks.basis.injective
    have src := congrArg (fun δ => matrixConstituents (c.mark.ordinary.weil δ)) (same.trans eq)
    simpa using (c.mark.ordinary.marked.trans c.blocks.gl).symm.trans (src.trans basis.line.source)
  let tgt : TableIrr B := ⟨(B.P y).group,A.J.ambient ((B.packet x).label (N.matchOcc ⟨sel.occ,j⟩))⟩
  have endClass : I.run.U.symm tgt = ⟨(B.P x).group,(B.packet x).label (N.matchOcc ⟨sel.occ,j⟩)⟩ := by
    dsimp only [tgt]
    rw [read, D.inverse]
  have endpoints := lem.products lem.standard lem.insertion hc sel M mark factors residual line kept
    labels first D.amb tgt endClass (fun _ => second)
  have hd : c.X.D.b < C.d := by rw [D.length]; exact C.hd
  have wd : wdWeil (artinNorm c.X.D.factors.F c.X.D.factors.E) (basis.ρ C.ρ) =
      (basis.ρ C.ρ).val.comp (MonoidHom.inl _ SL₂) := by
    ext w : 1
    let a := (artinNorm c.X.D.factors.F c.X.D.factors.E).diagonal w
    change (basis.ρ C.ρ).val (w,a) = (basis.ρ C.ρ).val (w,1)
    have prod : (w,a) = (w,(1 : SL₂)) * (1,a) := by simp
    rw [prod, map_mul, basis.second, mul_one]
  have target : matrixConstituents (wdWeil (artinNorm c.X.D.factors.F c.X.D.factors.E) (basis.ρ C.ρ)) =
      {c.blocks.basis C.ρ} := by rw [wd]; exact basis.line.target
  obtain ⟨-, -, -, last⟩ := lem.hatted c.X C hc c.blocks G.parity G.oldParity G.glParity
    basis.ρ basis.second target E.A shape
  obtain ⟨Y,labels',⟨diag⟩,list,pos,blocks⟩ := last dual hρ hg
  have hY : MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y :=
    ⟨⟨diag⟩,pos,labels',list,blocks⟩
  obtain ⟨hshape⟩ : Nonempty (MixedOperators.Shape (Y.X Y.k.castSucc)) := by
    apply (transport Y.mixedDim Y.mixed (fun A => Nonempty (MixedOperators.Shape A))).mpr
    exact lem.block (basis.ρ C.ρ) (c.blocks.basis C.ρ) (basis.second C.ρ) target
      (C.d - 1).toPNat' E.A shape
  let s := T.move.symm (p.component p.flipAll)
  have minus : (T.neg s).beta = MixedCross.sign c.X.D.factors.lift
      (d := fun _ : Fin 1 => Y.d (Fin.last Y.m)) (fun _ => Y.X (Fin.last Y.m)) := by
    apply (transport Y.glDim Y.gl (fun X => (T.neg s).beta =
      MixedCross.sign c.X.D.factors.lift (fun _ : Fin 1 => X))).mpr
    exact G.singleton
  obtain ⟨norm⟩ := MixedSplitInput.normalizations lem.operators c.X.D.factors.lift
    c.X.D.factors.ψE c.X.D.factors.μ c.X.D.factors.selfDual Y hshape pos G.σ G.hσ G.continuous
    G.split G.ψW G.invariant G.cor G.full T s (G.whole Y hY) (G.plus Y hY) G.zero minus
  exact D.same lem.tail (D.enlargement lem.enlarge lem.character hc fixed) fixed sel j (endpoints.2 (.inr hd)) E Y diag norm

end Langlands.Endoscopy.CoTempered.MixedPlane
