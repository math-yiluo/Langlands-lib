import Langlands.Endoscopy.CoTempered.JacquetChoiceA
import Langlands.Representation.Induction.SingleBlock

/-! # The degree-zero datum at Arthur length one -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.JacquetEndpoint
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne JacquetSegments JacquetGamma
open scoped Classical
universe u g r i o w t v k a l

/-- Full-subgroup induction giving back the specified packet member. -/
def full (x : StarMember.{g,r,i,o}) : Inducing.{g,r} x.group.X where
  P := ⊤
  half := ⟨1,by simp⟩
  levi := SmoothRep.of _ (Langlands.isSmooth_comp (⊤ : Subgroup x.group.X).subtype
    continuous_subtype_val x.rep.isSmooth)

/-- The evaluation isomorphism of the induction with its only constituent. -/
def eval (x : StarMember.{g,r,i,o}) : (full x).act.Equiv x.rep.representation :=
  Induction.smoothInducedTopEquiv (⊤ : Subgroup x.group.X) rfl _ _
    (fun p => by change (1 : ℂ) • x.rep.representation p.val = _; rw [one_smul]) x.rep.isSmooth

theorem head (x : StarMember.{g,r,i,o}) (V : SmoothRep.{0,g,r} ℂ x.group.X) (hv : V.IsIrreducible)
    (t : (full x).act.IntertwiningMap V.representation) (ht : Function.Surjective t) :
    t.toLinearMap.ker = (eval x).toIntertwiningMap.toLinearMap.ker := by
  let e := eval x
  let f := t.comp e.symm.toIntertwiningMap
  let : x.rep.representation.IsIrreducible := (x.packet.label x.occ).val.exists_eq.choose_spec.choose
  let : V.representation.IsIrreducible := hv
  let : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ x.group.X) V.representation.asModule
  have hf : Function.Injective f := by
    apply (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right
    intro h
    obtain ⟨v,hv'⟩ := exists_ne (0 : V)
    obtain ⟨w,rfl⟩ := ht.comp e.symm.surjective v
    exact hv' (show f w = 0 by rw [h]; rfl)
  have ht' : Function.Injective t := by
    intro a b hab
    obtain ⟨u,rfl⟩ := e.symm.surjective a
    obtain ⟨v,rfl⟩ := e.symm.surjective b
    exact congrArg e.symm (hf hab)
  exact (LinearMap.ker_eq_bot.mpr ht').trans (LinearMap.ker_eq_bot.mpr e.injective).symm

/-- The empty Arthur parameter in the original field coordinates. -/
def empty (F : StarFactors.{u}) : ARep nonarchimedean (weilSubgroup F.F F.E) 0 := by
  refine ⟨1,⟨?_,?_,?_⟩,?_⟩
  · intro w
    rw [Subsingleton.elim (Matrix.toLin' _) 0]
    exact Module.End.isSemisimple_zero
  · exact continuous_const
  · intro i; exact Fin.elim0 i
  · change IsCompact (closure (Set.range fun _ : weilSubgroup F.F F.E => (1 : ComplexGL 0)))
    simp

/-- The same tempered member occurs in both positions tested by the scalar
formula. At the empty inducing key we retain the input inducing member `b`. -/
def datum (D : StarData.{u,g,r,i,o}) (b : StarMember.{g,r,i,o}) (hb : D.b = 1) : StarData.{u,g,r,i,o} where
  factors := { D.factors with n := 0, ψ₀ := empty D.factors, φπ₀ := associatedArtinRep (empty D.factors) }
  ambient := D.residual
  inducing := b
  residual := D.residual
  tempered := D.tempered
  nτ := D.nτ
  φτ := D.φτ
  su := D.eτ
  eτ := D.eτ
  dim_su := by
    intro j hj
    change _ = D.factors.h.val * D.factors.a.val * D.b
    rw [hb, mul_one]
    exact D.dim_eτ j hj
  dim_eτ := D.dim_eτ
  I := full D.residual
  std := full D.residual
  incl := (eval D.residual).symm.toIntertwiningMap
  injective := (eval D.residual).symm.injective
  retract := ⟨(eval D.residual).toIntertwiningMap, (eval D.residual).apply_symm_apply⟩
  head := ⟨(eval D.residual).toIntertwiningMap, (eval D.residual).surjective, head D.residual⟩

/-- The split endpoint has no residual blocks, and preserves the GL label
and the dimension function. -/
def endpoint {W : Type w} (X : StarCaseData.{u,g,r,i,o,w} W)
    (b : StarMember.{g,r,i,o}) (hb : X.D.b = 1) : StarCaseData.{u,g,r,i,o,w} W where
  D := datum X.D b hb
  φ₀ := 0
  p₀ := fun _ _ => 1
  dim := X.dim
  block := X.block
  degree := by change _ = 0; simp
  gl := X.gl
  co := fun _ => Units.ext (Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℂ) _ _)

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {δ : Λ}

omit [DecidableEq W] in
/-- No positive segment or nonempty tempered piece is retained. -/
theorem retained (h : c.mark.ordinary.key.G.degree = 0) :
    JacquetOrdinary.Retained c 0 (associatedArtinRep (empty c.X.D.factors)) := by
  let φ := associatedArtinRep (empty c.X.D.factors)
  have : IsEmpty (Fin c.mark.ordinary.key.G.degree) := h.symm ▸ inferInstanceAs (IsEmpty (Fin 0))
  refine ⟨⟨0,φ⟩, SimConj.of_isEmpty _ _, ?_⟩
  rw [Multiset.map_zero, paired_zero, realizes_iff_presents]
  exact Presents.single (κ := fun x : Piece c.X.D.factors.F c.X.D.factors.E => Fin x.1) (B := pieceValue) ⟨0,φ⟩

/-- Build both gamma models using the empty family on the smaller side. -/
def models (H : JacquetBasisA c C δ) (b : StarMember.{g,r,i,o}) (hb : c.X.D.b = 1)
    (direct : DirectSumLStatement.{u}) (ordinary : JacquetOrdinaryStatement.{u,g,r,i,o,w,t,v,k,a,l})
    (matchWeil : InitialWeilMatchStatement.{u,w}) (sum : InitialFamilySumStatement.{u,w})
    (h : c.mark.ordinary.key.G.degree = 0)
    (parts : c.mark.hnt.m₀ = removed δ C.d C.m ((C.t-C.d)/2)) :
    ModelsA c.X (endpoint c.X b hb) C := by
  have hm : 0 < C.m := Multiset.count_pos.mpr (C.mem C.d le_rfl C.dt rfl)
  have eq : c.mark.hnt.m₀ = 0 + removed δ C.d C.m ((C.t-C.d)/2) := by rw [zero_add, parts]
  let φ := associatedArtinRep (empty c.X.D.factors)
  have zero := (sum _ _ H.ρ).2 φ
  have s := (ordinary direct c).2 δ C.ρ C.d C.m ((C.t-C.d)/2) 0 φ H.ρ C.hd hm eq
    (retained h) (H.line.blocks matchWeil eq)
  refine H.models sum matchWeil _ (empty c.X.D.factors) φ rfl ?_ 0 zero ?_ s
  · change InitialFamilyShape _ _ φ H.ρ (initialStrings 0)
    simpa only [initialStrings, Multiset.zero_bind] using zero
  · exact ⟨1, fun _ => by rw [one_mul, mul_one]; rfl⟩

end Langlands.Endoscopy.CoTempered.JacquetEndpoint
