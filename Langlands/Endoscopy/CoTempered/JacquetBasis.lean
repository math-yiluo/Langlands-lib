import Langlands.Endoscopy.CoTempered.JacquetGL
import Langlands.Endoscopy.CoTempered.StarWeilShape
import Langlands.Endoscopy.CoTempered.JacquetChoiceA
import Langlands.Endoscopy.CoTempered.SegmentBlocks
import Langlands.Endoscopy.CoTempered.VirtualGammaProof
import Langlands.Endoscopy.CoTempered.StandardParameterProof
import Langlands.Endoscopy.CoTempered.DiagramGamma

/-! # The original Weil basis in the Jacquet calculation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet StandardParameter
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne MainDiagram Matrix
open scoped Classical
universe u g r i o w t v k a l

namespace JacquetBasisA
section Linear
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m n : ℕ}
  {c : Option (QuadraticWeilLift F E)}

private theorem slice {ρ : LRep nonarchimedean (weilSubgroup F E) m}
    (A : ARep nonarchimedean (weilSubgroup F E) n) (f : Fin m → Fin n)
    (h : ∀ w i j, (A.val ((w,1),1)).val (f i) (f j) = (ρ.val (w,1)).val i j) :
    TemperedL ρ := by
  let proj : ComplexGL n → Matrix (Fin m) (Fin m) ℂ := fun g => g.val.submatrix f f
  have hp : Continuous proj := continuous_matrix fun i j => Units.continuous_val.matrix_elem (f i) (f j)
  let C := proj '' closure (Set.range (aWeil A.val))
  have hc : IsCompact C := IsCompact.image A.property.2 hp
  have hprod : IsCompact (C ×ˢ (MulOpposite.unop ⁻¹' C)) :=
    hc.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hc)
  have hk := Units.isClosedEmbedding_embedProduct.isCompact_preimage hprod
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hk.isClosed
  have hm (w : weilSubgroup F E) : (ρ.val (w,1)).val ∈ C := by
    refine ⟨aWeil A.val w,subset_closure ⟨w,rfl⟩,?_⟩
    ext i j
    exact h w i j
  rintro _ ⟨w,rfl⟩
  change (ρ.val (w,1)).val ∈ C ∧ ((ρ.val (w,1))⁻¹).val ∈ C
  rw [← map_inv, Prod.inv_mk, inv_one]
  exact ⟨hm w,hm w⁻¹⟩

private theorem tempered_of_trace {ρ : LRep nonarchimedean (weilSubgroup F E) m}
    {σ : LRep nonarchimedean (weilSubgroup F E) n} (he : m = n)
    (h : ∀ w d, trace (ρ.val (w,d)).val = trace (σ.val (w,d)).val) (hs : TemperedL σ) :
    TemperedL ρ := by
  subst n
  have ss := (completeReducibility F E m).1
  obtain ⟨g,hg⟩ := Quotient.exact (class_eq_of_character_eq (ss ρ) (ss σ) (fun t => h t.1 t.2))
  have hc := IsCompact.image hs (show Continuous (fun x : ComplexGL m => g⁻¹ * x * g) by fun_prop)
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  rintro _ ⟨w,rfl⟩
  refine ⟨lWeil σ.val w,subset_closure ⟨w,rfl⟩,?_⟩
  change g⁻¹ * σ.val (w,1) * g = ρ.val (w,1)
  rw [mul_assoc, ← hg, inv_mul_cancel_left]

private theorem dual_trace {Γ : Type*} [Group Γ] {D : ConjugationData Γ} {ρ : Γ →* ComplexGL m}
    (h : IsConjugateSelfDual D ρ) (w : Γ) : trace (ρ w).val = trace (ρ ((D.c w)⁻¹)).val := by
  obtain ⟨A,hA⟩ := h
  rw [← trace_units_conj A, hA, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one,
    trace_transpose, map_inv]

private theorem dual {ρ : LRep nonarchimedean (weilSubgroup F E) m}
    (ht : ∀ d : SL₂, ρ.val (1,d) = 1)
    (h : ∀ w, trace (ρ.val (w,1)).val = trace (ρ.val (((weilAction c).c w)⁻¹,1)).val) :
    IsConjugateSelfDual ((weilAction c).prodTrivial SL₂) ρ.val := by
  have hw (w d) : ρ.val (w,d) = ρ.val (w,1) := by
    calc
      _ = ρ.val ((w,1) * (1,d)) := by simp
      _ = _ := by rw [map_mul, ht, mul_one]
  have ss := (completeReducibility F E m).1
  have he : lClassOf ρ = lClassOf (reflect c ρ) := by
    apply class_eq_of_character_eq (ss _) (ss _)
    rintro ⟨w,d⟩
    rw [reflect_character]
    change trace (ρ.val (w,d)).val = trace (ρ.val (arg c (w,d))).val
    have ha : arg c (w,d) = (((weilAction c).c w)⁻¹,d⁻¹) := by cases c <;> rfl
    rw [ha,hw,hw _ d⁻¹,h]
  obtain ⟨g,hg⟩ := Quotient.exact he
  refine ⟨g,fun z => ?_⟩
  have hz := congrArg Units.val (hg z)
  cases c <;> exact hz

private theorem diag (b : ℕ+) (j : Fin b) : GlobalGL.arthurEntry b 1 j j = 1 := by
  have he := congrArg (fun A : Matrix (Fin b) (Fin b) ℂ => A j j) (GlobalGL.arthurEntry_one_eq b)
  simpa using he

private theorem copies (a b : ℕ+) (Y : ComplexGL (a.val * b.val)) (Z : ComplexGL a)
    (h : ∀ (i : Fin a) (j : Fin b), Y.val (finProdFinEquiv (i,j)) (finProdFinEquiv (i,j)) =
      Z.val i i) : trace Y.val = (b.val : ℂ) * trace Z.val := by
  unfold Matrix.trace
  rw [← Equiv.sum_comp (@finProdFinEquiv a.val b.val), Fintype.sum_prod_type, Finset.sum_comm]
  change (∑ j : Fin b, ∑ i : Fin a, Y.val (finProdFinEquiv (i,j)) (finProdFinEquiv (i,j))) = _
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

private theorem graph (φ : LRep nonarchimedean (weilSubgroup F E) m)
    (ht : ∀ d, φ.val (1,d) = 1) :
    wdWeil (artinNorm F E) φ = φ.val.comp (MonoidHom.inl _ SL₂) := by
  ext w : 1
  change φ.val (w,(artinNorm F E).diagonal w) = φ.val (w,1)
  have he : (w,(artinNorm F E).diagonal w) = (w,1) * (1,(artinNorm F E).diagonal w) := by simp
  rw [he,map_mul,ht,mul_one]

end Linear

section GeneralLinear
variable {X : StarFactors.{u}} (G : JacquetGL X)

private theorem glTrace (w : weilSubgroup X.F X.E) :
    trace (X.gl.val ((w,1),1)).val = (X.b.val : ℂ) * ((X.a.val : ℂ) * trace (X.ρ w).val) := by
  have hb : trace (X.gl.val ((w,1),1)).val = (X.b.val : ℂ) * trace (X.δ.val (w,1)).val := by
    apply copies (X.h * X.a) X.b
    intro i j
    refine (X.arthur (w,1) 1 i i j j).trans ?_
    rw [diag,mul_one]
    rfl
  rw [hb]
  congr 1
  apply copies X.h X.a
  intro i j
  rw [X.deligne,diag,mul_one]

/-- Project the compact Weil image of the Arthur parameter to one copy
of the distinguished Weil representation. -/
theorem glTempered : TemperedL G.σ := by
  let l : Fin X.a := ⟨0,X.a.pos⟩
  let r : Fin X.b := ⟨0,X.b.pos⟩
  apply slice X.gl (fun i => finProdFinEquiv (finProdFinEquiv (i,l),r))
  intro w i j
  refine (X.arthur (w,1) 1 (finProdFinEquiv (i,l)) (finProdFinEquiv (j,l)) r r).trans ?_
  have hw : G.σ.val (w,1) = X.ρ w := DFunLike.congr_fun G.weil w
  erw [X.deligne,diag,diag,mul_one,mul_one,hw]

/-- Restrict the self-duality of the GL block to the Weil group and
cancel its two positive multiplicities in the character identity. -/
theorem glDual : IsConjugateSelfDual ((weilAction X.lift).prodTrivial SL₂) G.σ.val := by
  apply dual (c := X.lift) G.trivial
  intro w
  have hd : IsConjugateSelfDual (((weilAction X.lift).prodTrivial SL₂).prodTrivial SL₂) X.gl.val := by
    have h := X.dual
    cases he : X.lift <;> rw [he] at h <;> exact h
  have hh := dual_trace hd ((w,1),1)
  change trace (X.gl.val ((w,1),1)).val =
    trace (X.gl.val ((((weilAction X.lift).c w)⁻¹,(1 : SL₂)⁻¹),(1 : SL₂)⁻¹)).val at hh
  rw [inv_one,glTrace,glTrace] at hh
  have hw (x) : G.σ.val (x,1) = X.ρ x := DFunLike.congr_fun G.weil x
  rw [hw,hw]
  exact mul_left_cancel₀ (show (X.a.val : ℂ) ≠ 0 by exact_mod_cast X.a.pos.ne')
    (mul_left_cancel₀ (show (X.b.val : ℂ) ≠ 0 by exact_mod_cast X.b.pos.ne') hh)

end GeneralLinear

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {δ : Λ}

private theorem occurs (C : StarChain c.X.φ₀ c.X.p₀) : ∃ j, c.blocks.label j = C.ρ := by
  have hm := C.mem C.d le_rfl C.dt rfl
  conv at hm => lhs; rw [c.blocks.blocks, ofFamily]
  obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp hm
  exact ⟨j,(Prod.mk.inj hj).1⟩

omit [DecidableEq W] in
/-- The residual model on any occurring label is tempered. -/
theorem tempered (U : c.blocks.WeilFamily) (j : (B.P c.pres.residual).I) :
    TemperedL (U.rep (c.blocks.label j)) := by
  refine tempered_of_trace (σ := (c.blocks.block j).φ) (c.blocks.dim j) (U.agrees j) ?_
  let r : Fin (B.C.arthurDim ((B.P c.pres.residual).block j)) :=
    ⟨0,B.C.arthurPos ((B.P c.pres.residual).block j)⟩
  apply slice (c.blocks.block j).A (fun i => finProdFinEquiv (i,r))
  intro w i k
  refine ((c.blocks.block j).tensor (w,1) 1 i k r r).trans ?_
  erw [diag,mul_one]

set_option maxHeartbeats 800000 in
/-- Only the source class of the cuspidal line needs to be identified.
The chosen Weil model realizes the target class with the required duality. -/
theorem onLine (U : c.blocks.WeilFamily)
    (source : matrixConstituents (c.mark.ordinary.weil δ) = {c.blocks.basis C.ρ}) :
    JacquetOrdinary.OnLine c δ C.ρ U.rep := by
  obtain ⟨j,hj⟩ := occurs (c := c) C
  rw [← hj] at source ⊢
  have hs := (U.realizes j).simple
  have he := (U.realizes j).class_eq
  rw [graph _ (U.trivial _)] at hs he
  refine ⟨source,hs,he,?_⟩
  have hd := c.blocks.dual j
  rw [graph _ (c.blocks.trivialDeligne j)] at hd
  have hd' : IsConjugateSelfDual (weilAction c.X.D.factors.lift)
      ((c.blocks.block j).φ.val.comp (MonoidHom.inl _ SL₂)) := by
    generalize c.X.D.factors.lift = q at hd ⊢
    cases q <;> exact hd
  have ht := dual (c := c.X.D.factors.lift) (U.trivial (c.blocks.label j)) (by
    intro w
    rw [U.agrees,U.agrees]
    exact dual_trace hd' w)
  generalize c.X.D.factors.lift = q at ht ⊢
  cases q <;> exact ht

/-- The original packet presentation, its infinitesimal comparison and
the cuspidal source label suffice for the common basis of case (a). -/
def ofFamily (U : c.blocks.WeilFamily) (pres : B.Presents c.pres.residual)
    (infinitesimal : JacquetGamma.Infinitesimal c.X.D.factors)
    (source : matrixConstituents (c.mark.ordinary.weil δ) = {c.blocks.basis C.ρ}) :
    JacquetBasisA c C δ :=
  let G := JacquetGL.ofOne c.X.gl
  { σ := G.σ, τ := G.τ, m := c.X.dim, ρ := U.rep
    conjugate := by
      have h := G.conjugate
      generalize c.X.D.factors.lift = q at h ⊢
      cases q <;> exact h
    trivial := G.trivial, first := G.first, second := U.trivial
    gl := G.gl, arthur := U.shape pres, infinitesimal := infinitesimal
    temp := glTempered G
    temp' := by
      obtain ⟨j,hj⟩ := occurs (c := c) C
      rw [← hj]
      exact tempered U j
    self := by
      have h := glDual G
      generalize c.X.D.factors.lift = q at h ⊢
      cases q <;> exact h
    simple := by rw [G.weil]; exact c.X.D.factors.simpleρ
    label := by rw [G.weil]; exact c.blocks.gl
    line := onLine U source }


end JacquetBasisA
end Langlands.Endoscopy.CoTempered
