import Langlands.Endoscopy.CoTempered.MixedPlaneRestriction
import Langlands.Endoscopy.CoTempered.MixedComponentSelectionTable

/-! # Reading the marked sign from a table with component temperedness -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedPlane
open Langlands.Endoscopy.Classification Packet Parameter MixedReplacement MixedTail MixedEndpoint
open scoped Classical
universe u g r i o w t v k a l h n f s
set_option maxHeartbeats 5400000

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {W : Type w} [DecidableEq W] {Λ : Type l}
section
variable {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {names : MixedKeys.Names c} {P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg)}
    {j : Fin P.q.t} (D : InnerKeys P.q j) {N : P.p.Counts} {H : P.q.Counts}
    (A : MixedPlane R P.p N P.q H D.base D.z (MixedShift.replacement c.X C dual hρ hg).blocks)
    (I : MixedComponentSelect.FamilyInput.{u,g,r,i,o,w,t,v,k,a,l,h} c C dual hρ hg
      P.p.residual P.q.residual D.base A.d)
    (T : MixedPairing.Comparison J P.y P.x)

/-- The ambient and residual dualities agree with the two head maps.
Coverage only concerns parameters read on the inner plane itself. -/
structure ComponentTable where
  quotient : I.F.quotient = A.F.quotient
  residual : ∀ v, I.P.dual (A.J.residual v) = v
  ambient : ∀ v, T.dual (A.J.ambient v) = v
  duality : ∀ v, HEq (T.dual v) (I.swap.dual.dual _ v)
  amb : JacquetAmbient c I.T I.swap
  inputs : ∀ laws : amb.Laws, (amb.setting laws).Inputs
  label : ∀ b, (B.P D.z).block b = names.block (c.X.block,c.X.D.factors.b,1) →
    I.T.L.label D.z b = (c.X.block,c.X.D.b)
  cover : ∀ (E : MixedTable.Fiber I.T.L D.z) b, E.Covers A.V I.L ((E.occ b).param I.T.L)
  enlarged : ∀ E : StarChain (c.X.φ₀ + Multiset.replicate 2 (c.X.block,c.X.D.b))
      (I.T.system.cotValue (amb.dual c.y.2)),
    E.ρ = C.ρ → E.d = C.d → E.t = C.t → E.m = C.m → E.CaseC →
    Nonempty (MixedTail.FamilyData.{w,max o t,max (r+1) g v,i,o,max g (r+1),g,r,g,r}
      I.T.spectrum E (amb.dual c.y.2) I.L)

end

section
open MixedTableScope MixedProjection MixedComponentSelectionTable
variable {B : PacketTable.{t,v,k,i,g,r,o} K}
    {E : Type f} [Field E] [TopologicalSpace E] {T : JacquetTable B W}
    {H : TableJacquetData B E W} {A : MixedTail.Scope T.spectrum} {G : Index (Quadratic V)}
    {I : Module.End ℕ (TableIrr B →₀ ℕ)}

private theorem withinRank {X Y : Index (Quadratic V)} (h : Within G X) (p : RankChange Y X) :
    Within G Y := by
  obtain ⟨same,par⟩ := h
  obtain ⟨rel,m,deg⟩ := p
  refine ⟨?_,by omega⟩
  cases G <;> cases X <;> cases Y <;> simp_all [Index.SameFamily]

variable {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} {R : J.Operators}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {names : MixedKeys.Names c} {P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg)}
    {j : Fin P.q.t} (D : InnerKeys P.q j) {N : P.p.Counts} {M : P.q.Counts}
    (L : MixedPlane R P.p N P.q M D.base D.z (MixedShift.replacement c.X C dual hρ hg).blocks)
    (Q : Diagrams.{u,g,r,i,o,w,t,v,k,a,l,h} T G c C dual hρ hg P.p.residual P.q.residual D.base L.d I)
    (U : MixedPairing.Comparison J P.y P.x)

/-- Extend the residual diagrams by the ambient comparison and the standard
character on the plane, before restricting the positive induction. -/
structure ComponentExtension (H : TableJacquetData B E W) (A : MixedTail.Scope T.spectrum) where
  quotient : Q.F.quotient = L.F.quotient
  residual : ∀ v, Q.P.dual (L.J.residual v) = v
  ambient : ∀ v, U.dual (L.J.ambient v) = v
  duality : ∀ v, HEq (U.dual v) (Q.swap.dual.dual _ v)
  amb : JacquetAmbient c T Q.swap
  inputs : ∀ laws : amb.Laws, (amb.setting laws).Inputs
  label : ∀ b, (B.P D.z).block b = names.block (c.X.block,c.X.D.factors.b,1) →
    T.L.label D.z b = (c.X.block,c.X.D.b)
  standard : ∀ F : MixedTable.Fiber T.L D.z, Agrees (T := T) F L.V I
  enlarged : ∀ C' : StarChain (c.X.φ₀ + Multiset.replicate 2 (c.X.block,c.X.D.b))
      (T.system.cotValue (amb.dual c.y.2)),
    C'.ρ = C.ρ → C'.d = C.d → C'.t = C.t → C'.m = C.m → C'.CaseC →
    Nonempty (Bottom H A C' (amb.dual c.y.2) I)

variable {D L Q U}

/-- Selection itself only uses a bottom model on the first row. -/
theorem selectComponentBottom (selection : MixedComponentSelectionTableStatement.{u,g,r,i,o,w,t,v,k,a,l,h,f,s})
    (bounded : MixedBoundedStatement.{t,v,k,i,g,r,o,w,f,s})
    (projection : MixedProjectionStatement.{t,v,k,i,g,r,o,w,f})
    (system : MixedComponentSelectionTable.System.{g,r,i,o,w,t,v,k,f,s} T H A G)
    (hc : C.CaseC) (eq : C.t = C.d) (bottom : Bottom H A C Q.swap.occ I) :
    Nonempty (Result A Q) :=
  (selection bounded projection T H A G I system).2 Q hc (bottom.segment eq)

/-- The plane and the ambient row stay in the family. Hence the projected
operator still reads the plane character, and the same bounded comparison
gives the predecessor on the enlarged row. -/
def ComponentExtension.table (X : ComponentExtension D L Q U H A)
    (selection : MixedComponentSelectionTableStatement.{u,g,r,i,o,w,t,v,k,a,l,h,f,s})
    (bounded : MixedBoundedStatement.{t,v,k,i,g,r,o,w,f,s})
    (projection : MixedProjectionStatement.{t,v,k,i,g,r,o,w,f})
    (system : MixedComponentSelectionTable.System.{g,r,i,o,w,t,v,k,f,s} T H A G)
    (eq : C.t = C.d) (Z : Result A Q) : ComponentTable D L Z.input U := by
  refine ⟨X.quotient,X.residual,X.ambient,X.duality,X.amb,X.inputs,X.label,?_,?_⟩
  · intro F b
    have inside (k) : keep G (F.occ k).code := by
      change Within G (B.index (B.P D.z).group)
      rw [B.group_eq]
      exact withinRank Q.base D.restore.residual
    have agrees : Agrees (T := T) F L.V (cut (keep (B := B) G) I) := by
      intro k
      refine Eq.trans ?_ (X.standard F k)
      exact congrArg (fun z : TableIrr B →₀ ℕ => z.mapRange (Nat.cast : ℕ → ℂ) Nat.cast_zero)
        ((Z.laws C.d).inside I _ (inside k))
    have reads : Reads (T := T) Z.tail.scope := by rw [Z.sameScope]; exact system.reads
    exact reads.covers F L.V _ agrees b ((Z.mem _).mpr (inside b)) Z.support
  · intro C' hρ' hd ht hm hc
    obtain ⟨Y⟩ := X.enlarged C' hρ' hd ht hm hc
    have mem : A.mem (X.amb.dual c.y.2) := (system.family _).mpr
      (withinRank (X := c.pres.residual.G) (Y := c.key.G) Q.start ⟨c.pres.same,_,c.pres.balance⟩)
    exact (selection bounded projection T H A G I system).1 C' _ mem
      ((jacquetAmbient X.amb).param c.y.2) hc (Y.segment (ht.trans (eq.trans hd.symm)))

end

namespace ComponentTable
private theorem word_nonzero {U : Type w} {J : ℕ → Module.End ℕ (U →₀ ℕ)}
    {d k s : ℕ} {a b : U} (H : MixedMarked.Embeds.{u,w,f} J d k s a b) (hd : 2 ≤ d) :
    JacquetWord.applyWord J d k s (atom a) b ≠ 0 := by
  obtain ⟨p,hp,F,T,ρ,x,G,hG,L,c,N,z,m,D,π,hπ,hτ,A,hx,hc,hD,hL,hsub,hex,ha,hb⟩ := H
  rw [← ha, ← hb]
  exact (jacquetWord F T ρ x G L c N d k s z D π hπ hτ hd hx hc hD hL hsub).2 A J hex


variable {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {names : MixedKeys.Names c} {P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg)}
    {i₀ : Fin P.q.t} {D₀ : InnerKeys P.q i₀} {N : P.p.Counts} {H : P.q.Counts}
    {A : MixedPlane R P.p N P.q H D₀.base D₀.z (MixedShift.replacement c.X C dual hρ hg).blocks}
    {I : MixedComponentSelect.FamilyInput.{u,g,r,i,o,w,t,v,k,a,l,h} c C dual hρ hg
      P.p.residual P.q.residual D₀.base A.d}
    {T : MixedPairing.Comparison J P.y P.x}
    (D : ComponentTable D₀ A I T)

include D in
/-- Read the dual of any class in the smaller ambient group. -/
theorem read (v) : I.run.U.symm ⟨(B.P P.y).group,v⟩ = ⟨(B.P P.x).group,T.dual v⟩ := by
  rw [I.source]
  exact Sigma.ext (B.unique ((B.group_eq P.y).trans (P.group.trans (B.group_eq P.x).symm)))
    (D.duality v).symm

/-- The enlarged Jacquet word identifies the plane occurrence and its generator.
The base is empty and the added GL block has length one. -/
theorem same (range : StandardRange B) (pres : ∀ x, B.Presents x)
    (dim : B.C.dim (P.q.gl i₀) = 1) (good : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j))
    (enlarge : MixedEnlargementFamilyStatement.{w,max o t,g,r})
    (char : MixedCharacterFamilyStatement.{w,max o t,g,r})
    (hc : C.CaseC)
    (tail : MixedTailFamilyStatement.{w,max o t,max (r+1) g v,i,o,max g (r+1),g,r,g,r})
    (fixed : ∀ z ∈ c.X.φ₀, dual z.1 = z.1)
    (sel : MixedComponentSelect.FamilySelected I) (j : N.Summand ((B.packet P.p.residual).label sel.occ))
    (second : MixedMarked.Embeds.{u,max (r+1) g v,f} (I.T.jac C.ρ) C.d (C.m-1) ((C.t-C.d)/2)
      (TableOcc.code (D.amb.dual c.y.2))
      ⟨(B.P P.y).group,A.J.ambient ((B.packet P.x).label (N.matchOcc ⟨sel.occ,j⟩))⟩)
    {Y : StarData.{u,g,r,i,o}} (E : MixedGamma.Expansion c.X C Y)
    (family : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl))
    (diag : MixedRank.Diagonal c.X.D.factors.lift family.X (MixedShift.replacement c.X C dual hρ hg).blocks)
    (norm : MixedSplit.Normalizations.{u,t,v,k,i,g,r,o,a,n} c.X.D.factors.lift E.A
      (swapRep c.X.D.factors.gl) c.X.D.factors.ψE c.X.D.factors.μ family T
      (T.move.symm (P.p.component P.p.flipAll))) :
    Nonempty (Same.{u,g,r,i,o,w,t,v,k,a,n,max o t,o} E ⟨sel.occ,j⟩ A) := by
  obtain ⟨K₁⟩ := D₀.coordinate A T range pres dim good I.T.L D.label
  have baseEmpty : natBlocks (MixedShift.replacement c.X C dual hρ hg).blocks.base = 0 := by
    rw [← sel.param]
    apply Multiset.card_eq_zero.mp
    change Multiset.card (Finset.univ.val.map (I.T.L.label D₀.base)) = 0
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, (B.no_block D₀.empty).2]
  let Z := I.T.spectrum
  let ξ := D.amb.dual c.y.2
  let η : TableIrr B := ⟨(B.P P.y).group,A.J.ambient ((B.packet P.x).label (N.matchOcc ⟨sel.occ,j⟩))⟩
  have laws := jacquetAmbient D.amb
  have criterion : Z.system.Criterion :=
    jacquetCriterion Z (fun σ b e _ _ => TableOcc.gen_sq I.T.L σ b e) I.T.top
  have values : ∀ b e, (b,e) ∈ c.X.φ₀ → c.X.p₀ b e = Z.system.cotValue I.swap.occ b e := by
    intro b e he
    exact (I.swap.values c.lengthParity b e he).trans
      (congrArg (fun φ => correction φ b e * TableOcc.gen I.T.L I.swap.occ b e) I.swap.param.symm)
  have hd : c.X.D.b < C.d := by rw [K₁.length]; exact C.hd
  have enlarged := enlarge mixedReplacement char C dual (c.X.block,c.X.D.factors.b) hρ hg Z.system
    I.swap.occ (D.amb.dual c.y.2) hc (.inr hd)
    (fun z hz => ⟨c.blocks.length_pos hz,fixed z hz⟩) I.swap.param values
    (laws.param c.y.2) (laws.restrict c.y.2) criterion
  obtain ⟨B',h₁,h₂,h₃,h₄,hc',run⟩ := enlarged
  obtain ⟨F⟩ := D.enlarged B' h₁ h₂ h₃ h₄ hc'
  obtain ⟨rule,bound⟩ := tail Z B' ξ I.L F criterion (laws.param c.y.2)
  obtain ⟨full,π,τ,hπ,hτ,param,gen⟩ := run F.even rule
  rw [← h₁,← h₂] at full
  have le := bound hc' full π τ hπ hτ
  have nonzero : I.L (atom (TableOcc.code τ)) η ≠ 0 := by
    have hw : word Z C ξ η ≠ 0 := word_nonzero second C.hd
    have he : word Z B' ξ = word Z C ξ := by simp only [word,h₁,h₂,h₃,h₄]
    have aux {U : Type (max (r+1) g v)} {x y : U →₀ ℕ} {m : ℕ} {z : U}
        (hx : x z ≠ 0) (hle : x ≤ m • y) : y z ≠ 0 := by
      intro hy
      have hz := hle z
      rw [Finsupp.smul_apply,hy,smul_zero] at hz
      exact hx (Nat.eq_zero_of_le_zero hz)
    exact aux hw (he.symm.trans_le le)
  let σ := I.E.occ sel.j
  have empty : Z.system.param σ = 0 := sel.param.trans baseEmpty
  let M : MixedShift.Data.{u,g,r,i,o,w,max o t,o} c.X C := {
    S := Z.system, criterion := criterion, σ := I.swap.occ
    pos := fun _ h => c.blocks.length_pos h, param := I.swap.param
    values := I.swap.values c.lengthParity
    mark := D.amb.mark laws (D.inputs laws)
    dual := dual, selfDual := fixed, hρ := hρ, hg := hg
    σ' := σ, param' := sel.param
    gen' := by simp [empty]
    τ := τ
    paramτ := by rw [show Z.system.param σ = _ from sel.param]; exact param
    restrict := by simp [empty]
    endpoint := fun _ _ h => (hd.not_ge h).elim
    upper := by
      have h : ¬ (upperLengths (Z.system.param σ) c.X.block c.X.D.b).Nonempty := by
        simp [upperLengths_nonempty_iff,empty]
      simp [upperNeighbor,h]
    lower := by
      intro _ _
      have h : (c.X.D.b - lowerNeighbor (Z.system.param σ) c.X.block c.X.D.b) / 2 = 0 := by
        have := K₁.length
        omega
      rw [h,DerivativeSystem.chain_zero]
      simp
    choice := fun _ _ => gen }
  have inducing : A.J.residual ((B.packet P.p.residual).label sel.occ) = A.F.quotient sel.j := by
    rw [← D.quotient]
    exact I.P.dual.injective ((D.residual _).trans sel.label)
  refine ⟨⟨family,diag,T,_,norm,T.move.apply_symm_apply _,D.ambient _,sel.j,inducing,
    K₁.coord,K₁.erase,M,rfl,K₁.ext.occ,?_,?_⟩⟩
  · intro b
    have he : TableOcc.gen I.T.L (K₁.ext.occ b) (I.T.L.label D₀.z K₁.coord).1
        (I.T.L.label D₀.z K₁.coord).2 = B.sign D₀.z b (Packet.e K₁.coord) := by
      apply TableOcc.gen_of_label
      intro k k' hkk
      exact congrArg (fun v => (B.packet D₀.z).pairing b v) ((B.P D₀.z).family.gen_eq (K₁.ext.reads k k' hkk))
    rw [K₁.label] at he
    exact he.symm
  intro b hb
  have hparam : τ.param I.T.L = (K₁.ext.occ b).param I.T.L := by
    rw [K₁.param, ← zero_add (Multiset.replicate 2 (c.X.block,c.X.D.b)), ← baseEmpty]
    exact param
  obtain ⟨b',v,hlabel,he,hv⟩ := D.cover K₁.ext b τ hparam η nonzero
  have eq : A.J.ambient ((B.packet P.x).label (N.matchOcc ⟨sel.occ,j⟩)) = v :=
    eq_of_heq (Sigma.mk.inj he).2
  have hq : v = A.V.quotient b' := by
    by_contra hne
    exact A.V.positive b ((eq.symm.trans hb) ▸ A.V.other b' v hv hne)
  have hbb : b = b' := A.V.distinct (hb.symm.trans (eq.trans hq))
  exact (congrArg K₁.ext.occ hbb).trans hlabel.symm

end ComponentTable
end Langlands.Endoscopy.CoTempered.MixedPlane
