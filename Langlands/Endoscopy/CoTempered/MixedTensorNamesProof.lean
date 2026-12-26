import Langlands.Endoscopy.CoTempered.MixedTensorNames
import Langlands.Endoscopy.Classification.DeligneDetection
import Langlands.Endoscopy.Parameter.ArthurBlocksProof

/-! # Reading the tensor catalog on the inducing and marked lines -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedKeys
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients Langlands.FiniteRepresentation
open scoped Classical
universe u g r i o w t v k a l m
namespace MixedTensorNames

private theorem length_one (n : ℕ+) (h : ∀ d, Matrix.trace (GlobalGL.arthurHom n d).val =
    Matrix.trace (GlobalGL.arthurHom n 1).val) : n = 1 := by
  have trivial : ∀ d, GlobalGL.arthurHom n d = 1 := by
    apply (DeligneDetection.defect_zero _).mp
    apply Nat.cast_injective (R := ℂ)
    rw [DeligneDetection.defect_trace,h DeligneDetection.t,h (_ ^ 2),h (_ ^ 3),Nat.cast_zero]
    ring
  let i : Fin n := ⟨0,n.pos⟩
  have hn : (2 : ℂ) ≠ 0 := by norm_num
  have e := congrArg (fun x : ComplexGL n => x.val i i) (trivial (Matrix.SpecialLinearGroup.diag2 2 hn))
  change GlobalGL.arthurEntry n (Matrix.SpecialLinearGroup.diag2 2 hn) i i = (1 : Matrix (Fin n) (Fin n) ℂ) i i at e
  rw [ArthurBlocks.arthurEntry_diag2,Matrix.one_apply_eq,ite_eq_left rfl] at e
  have ee : ((n : ℕ) : ℤ) - 1 - 2 * (i.val : ℤ) = ((n.val - 1 : ℕ) : ℤ) := by
    have := n.pos
    dsimp [i]
    omega
  rw [ee,zpow_natCast] at e
  have h2 : (2 : ℕ) ^ (n.val - 1) = 1 := by exact_mod_cast e
  have h0 : n.val - 1 = 0 := by
    by_contra hne
    have h := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hne
    omega
  exact Subtype.ext (by change n.val = 1; have := n.pos; omega)

private theorem gl_trace (X : StarFactors.{u}) (ha : X.a.val = 1) (w : weilSubgroup X.F X.E)
    (d z : SL₂) : Matrix.trace (X.gl.val ((w,d),z)).val =
    Matrix.trace (X.ρ w).val * Matrix.trace (GlobalGL.arthurHom X.b z).val := by
  have eq : Matrix.trace (X.δ.val (w,d)).val =
      Matrix.trace (X.ρ w).val * Matrix.trace (GlobalGL.arthurHom X.a d).val := by
    rw [Matrix.trace, ← Equiv.sum_comp finProdFinEquiv]
    simp only [Matrix.diag, Fintype.sum_prod_type]
    rw [Matrix.trace, Matrix.trace, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => X.deligne w d i i r r
  have ha' : Matrix.trace (GlobalGL.arthurHom X.a d).val = 1 := by
    rw [show X.a = 1 from Subtype.ext ha, trace_arthurHom_one]
  refine (trace_tensorFormula X.arthur (w,d) z).trans ?_
  rw [ha', mul_one] at eq
  exact congrArg (· * Matrix.trace (GlobalGL.arthurHom X.b z).val) eq

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    {Y : Type m} [Group Y] [TopologicalSpace Y] {ρ : ∀ b, ARep nonarchimedean Y (B.C.dim b)}
    (M : B.TensorCatalog ρ)

private theorem chart (x : Key K) (b : B.C.Block) (w : x.G.Weil) (d a : SL₂) :
    Matrix.trace ((B.block x.G x.field_eq b).val ((w,d),a)).val =
      Matrix.trace (M.τ (M.shape b).1 (M.weil x.G x.field_eq w)).val *
        Matrix.trace (GlobalGL.arthurHom (M.shape b).2.1 d).val *
        Matrix.trace (GlobalGL.arthurHom (M.shape b).2.2 a).val := by
  obtain ⟨v,rfl⟩ := (M.weil x.G x.field_eq).symm.surjective w
  rw [M.toBlockModels.trace, M.tensor_trace, MulEquiv.apply_symm_apply]
  rfl

private theorem shape (x : Key K) (b : B.C.Block) (n : ℕ+)
    (ha : B.C.arthurDim b = n.val) (χ : x.G.Weil → ℂ)
    (tr : ∀ w d a, Matrix.trace ((B.block x.G x.field_eq b).val ((w,d),a)).val =
      χ w * Matrix.trace (GlobalGL.arthurHom n a).val) :
    ∀ w, Matrix.trace (M.τ (M.shape b).1 (M.weil x.G x.field_eq w)).val = χ w := by
  have e : (M.shape b).2.2 = n := Subtype.ext ((M.adim b).symm.trans ha)
  have ht (w : x.G.Weil) (d : SL₂) := (chart M x b w d 1).symm.trans (tr w d 1)
  have cancel (w : x.G.Weil) (d : SL₂) :
      Matrix.trace (M.τ (M.shape b).1 (M.weil x.G x.field_eq w)).val *
      Matrix.trace (GlobalGL.arthurHom (M.shape b).2.1 d).val = χ w := by
    have h := ht w d
    rw [e,map_one,trace_unit] at h
    exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr n.pos.ne') h
  have hd : (M.shape b).2.1 = 1 := by
    apply length_one
    intro d
    have eq := (cancel 1 d).trans (cancel 1 1).symm
    rw [map_one,map_one,trace_unit] at eq
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (M.rank _).pos.ne') eq
  intro w
  have t (r : ℕ+) (hr : r = 1) : Matrix.trace (GlobalGL.arthurHom r 1).val = 1 := by
    subst r
    exact trace_arthurHom_one _
  simpa only [t _ hd, mul_one] using cancel w 1

omit [DecidableEq W] in
private theorem marked (w : c.key.G.Weil) (d z : SL₂) :
    Matrix.trace ((B.block c.key.G c.key.field_eq (c.pres.gl c.T.j)).val ((w,d),z)).val =
      traceFunction (representative (c.blocks.basis c.X.block)) (c.T.field.move w) *
        Matrix.trace (GlobalGL.arthurHom c.X.D.factors.b z).val := by
  refine (c.T.gl w d z).trans ((gl_trace c.X.D.factors c.X.gl _ _ _).trans ?_)
  exact congrArg (· * Matrix.trace (GlobalGL.arthurHom c.X.D.factors.b z).val)
    (trace_of_constituents c.X.D.factors.simpleρ c.blocks.gl _)

omit [DecidableEq W] in
private theorem transport (b : W) (t : M.T) (x : Key K)
    (e : StarCoordinates c.X.D.factors x.G c.T.base)
    (ht : ∀ w, Matrix.trace (M.τ t (M.weil x.G x.field_eq w)).val =
      traceFunction (representative (c.blocks.basis b)) (e.move w))
    (y : Key K) (f : StarCoordinates c.X.D.factors y.G c.T.base) (w : y.G.Weil) :
    Matrix.trace (M.τ t (M.weil y.G y.field_eq w)).val =
      traceFunction (representative (c.blocks.basis b)) (f.move w) := by
  let w' := e.move.symm (f.move w)
  have h : e.move w' = f.move w := e.move.apply_symm_apply _
  have hg : ground y.G w = ground x.G w' := by
    apply c.T.base.injective
    rw [← f.agrees, ← e.agrees, h]
  rw [(M.common y.G x.G y.field_eq x.field_eq w w').mp hg, ht, h]

omit [DecidableEq W] in
private theorem lines (b : W) : ∃ t : M.T, Relevant c b → ∀ (x : Key K)
    (e : StarCoordinates c.X.D.factors x.G c.T.base) w,
    Matrix.trace (M.τ t (M.weil x.G x.field_eq w)).val =
      traceFunction (representative (c.blocks.basis b)) (e.move w) := by
  by_cases h : b = c.X.block
  · subst b
    refine ⟨(M.shape (c.pres.gl c.T.j)).1, fun _ => transport c M _ _ c.key c.T.field ?_⟩
    exact shape M c.key _ c.X.D.factors.b c.T.adim _ (marked c)
  by_cases hm : ∃ n, (b,n) ∈ c.X.φ₀
  · obtain ⟨j,rfl⟩ := label_of_mem (c := c) hm
    refine ⟨(M.shape ((B.P c.pres.residual).block j)).1, fun _ =>
      transport c M _ _ c.pres.residual c.T.field₀ ?_⟩
    exact shape M c.pres.residual _ ⟨_,B.C.arthurPos _⟩ rfl _ (trace_residual j)
  exact ⟨(M.shape (c.pres.gl c.T.j)).1, fun r => False.elim (hm (r.resolve_left h))⟩

private def sw (G : Index (Quadratic V)) (z : ASource nonarchimedean G.Weil) :
    ASource nonarchimedean G.Weil := ((z.1.1,z.2),z.1.2)

private theorem sw_conj (G : Index (Quadratic V)) (z : ASource nonarchimedean G.Weil) :
    sw G ((PacketCoordinates.familyConj G).c z)⁻¹ = ((PacketCoordinates.familyConj G).c (sw G z))⁻¹ := by
  cases G <;> rfl

private theorem exchanged (A : PacketCoordinates B) (x : Key K) (b : B.C.Block)
    (h : B.C.dualConj b = b) : B.C.dualConj (M.exchange b) = M.exchange b := by
  apply ((starCatalog A M.toBlockModels M.compatible).2 x).injective
  funext z
  have tr (v : ASource nonarchimedean x.G.Weil) :
      Matrix.trace ((B.block x.G x.field_eq (M.exchange b)).val v).val =
        Matrix.trace ((B.block x.G x.field_eq b).val (sw x.G v)).val :=
    M.exchange_trace _ _ b v.1.1 v.1.2 v.2
  have e := (M.dual x.G x.field_eq b).trace_eq (sw x.G z)
  rw [h] at e
  exact ((M.dual x.G x.field_eq (M.exchange b)).trace_eq z).trans ((tr _).trans
    ((congrArg (fun v => Matrix.trace ((B.block x.G x.field_eq b).val v).val)
      (sw_conj _ z)).trans (e.symm.trans (tr z).symm)))

end MixedTensorNames
open MixedTensorNames

theorem mixedTensorNames : MixedTensorNamesStatement.{u,g,r,i,o,w,t,v,k,a,l,m} := by
  intro V grp top K B J Λ S R W dec ok c Y grpY topY ρ M A
  choose line hline using lines c M
  let block (p : W × ℕ+ × ℕ+) := M.shape.symm (line p.1,p.2)
  have tensor : TensorTraces c block := by
    intro b hb l n x e w d z
    rw [chart M, show M.shape (block (b,l,n)) = (line b,l,n) from M.shape.apply_symm_apply _]
    exact congrArg (fun q => q * Matrix.trace (GlobalGL.arthurHom l d).val *
      Matrix.trace (GlobalGL.arthurHom n z).val) (hline b hb x e w)
  have cat := (starCatalog A M.toBlockModels M.compatible).1
  have gl : block (c.X.block,1,c.X.D.factors.b) = c.pres.gl c.T.j := by
    refine (cat c.key c.key _ _).mpr fun w w' hw d z => ?_
    have he : c.T.field.move w = c.T.field.move w' :=
      Subtype.ext (by rw [c.T.field.agrees,c.T.field.agrees,hw])
    rw [tensor _ (Or.inl rfl) 1 c.X.D.factors.b c.key c.T.field w d z,
      marked c w' d z, he, trace_arthurHom_one, mul_one]
  refine ⟨line, tensor, gl, ?_⟩
  have swap := swap_of_tensor cat tensor M.exchange
    (fun b x => M.exchange_trace x.G x.field_eq b) _ (Or.inl rfl) 1 c.X.D.factors.b
  rw [gl] at swap
  change B.C.dualConj (block _) = block _
  rw [← swap]
  exact exchanged M A c.key _ (c.pres.selfDual _)

end Langlands.Endoscopy.CoTempered
