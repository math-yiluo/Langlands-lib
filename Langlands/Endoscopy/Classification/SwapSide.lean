import Langlands.Endoscopy.Classification.SwapCatalog
import Langlands.Automorphic.Unramified.MatrixTraceGeneratingSeriesProof
import Langlands.Cohomology.Weights.PowerSums
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! # Recognition of the endoscopic factors by their Weil characters -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind Matrix CoTempered Packet
open scoped Classical
universe u v w i g r o l a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

private theorem det_of_powers {m n : ℕ} (A : ComplexGL m) (B : ComplexGL n)
    (h : ∀ k : ℕ, trace (A.val ^ k) = trace (B.val ^ k)) :
    GeneralLinearGroup.det A = GeneralLinearGroup.det B := by
  apply Units.ext
  change A.val.det = B.val.det
  rw [det_eq_prod_roots_charpoly, det_eq_prod_roots_charpoly]
  apply congrArg Multiset.prod
  refine Cohomology.Weights.multiset_eq_of_eventual_powerSums_eq (N := 0) ?_ ?_ ?_
  · intro hz
    exact A.det_ne_zero ((det_eq_prod_roots_charpoly _).trans (Multiset.prod_eq_zero hz))
  · intro hz
    exact B.det_ne_zero ((det_eq_prod_roots_charpoly _).trans (Multiset.prod_eq_zero hz))
  · intro k _
    simpa only [Automorphic.Unramified.trace_pow_eq_sum_roots_charpoly_pow] using h k

private def quadValue (η : Option (Quadratic W)) : W →* ℂˣ :=
  match η with
  | none => 1
  | some q => q.val

private theorem quadValue_injective : Function.Injective (quadValue (W := W)) := by
  rintro (_ | q) (_ | p) e
  · rfl
  · obtain ⟨w,hw⟩ := p.property.2.1
    exact (hw (DFunLike.congr_fun e.symm w)).elim
  · obtain ⟨w,hw⟩ := q.property.2.1
    exact (hw (DFunLike.congr_fun e w)).elim
  · exact congrArg some (Subtype.ext e)

private theorem even_det {n : ℕ} {η : Option (Quadratic W)}
    {ρ : ARep nonarchimedean W (2*n)}
    (h : ForEvenO n (discriminant η) ρ.val) (w : W) :
    GeneralLinearGroup.det (ρ.val ((w,1),1)) = quadValue η w := by
  cases η <;> exact DFunLike.congr_fun h.2 ((w,1),1)

/-- The degree is read at the identity. For the even orthogonal family
we recover the entire discriminant character, including the split case. -/
theorem Index.eq_of_weil_trace (G H : Index (Quadratic W))
    (ρ : ARep nonarchimedean G.Weil G.degree) (τ : ARep nonarchimedean H.Weil H.degree)
    (hr : G.Fits ρ.val) (ht : H.Fits τ.val) (hk : G.kind = H.kind)
    (he : G.extension = H.extension)
    (h : ∀ x y, ground G x = ground H y →
      trace (ρ.val ((x,1),1)).val = trace (τ.val ((y,1),1)).val) : G = H := by
  have h1 (J : Index (Quadratic W)) : ground J 1 = 1 := by cases J <;> rfl
  have hd : G.degree = H.degree := by
    have t : trace (ρ.val 1).val = trace (τ.val 1).val := h 1 1 ((h1 G).trans (h1 H).symm)
    simpa using t
  cases G <;> cases H <;> simp only [kind, reduceCtorEq] at hk
  case oddSO.oddSO n m =>
    simp only [degree] at hd
    rw [show n = m by omega]
  case sp.sp n m =>
    simp only [degree] at hd
    rw [show n = m by omega]
  case unitary.unitary E n E' m =>
    exact congrArg₂ Index.unitary (Option.some.inj he) hd
  case evenO.evenO n η v m ξ u =>
    simp only [degree] at hd
    have hnm : n = m := by omega
    subst m
    have hη : η = ξ := by
      apply quadValue_injective
      apply MonoidHom.ext
      intro w
      rw [← even_det (ρ := ρ) hr w, ← even_det (ρ := τ) ht w]
      apply det_of_powers
      intro k
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow]
      simp only [Prod.pow_mk, one_pow]
      exact h (w ^ k) (w ^ k) rfl
    subst ξ
    rfl

namespace PacketTable
variable {B : PacketTable.{u,v,w,i,g,r,o} K} {x y : Key K}
    {V : Type l} [Group V] [TopologicalSpace V]
    {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)}

/-- The ordinary Weil trace of the direct sum in a single system of coordinates. -/
def weilSum (B : PacketTable.{u,v,w,i,g,r,o} K)
    (ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)) (N : Multiset B.C.Block) (v : V) : ℂ :=
  (N.map fun b => trace ((ρ b).val ((v,1),1)).val).sum

namespace BlockModels
variable (M : B.BlockModels ρ)

include M in
theorem trace_at_key (hp : B.Presents x) (σ : ARep nonarchimedean x.G.Weil x.G.degree)
    (he : aClassOf σ = x.ψ.val) (w : x.G.Weil) :
    Matrix.trace (σ.val ((w,1),1)).val = B.weilSum ρ (B.P x).blocks (M.weil x.G x.field_eq w) := by
  obtain ⟨τ,ht,hs⟩ := hp.1
  obtain ⟨u,hu⟩ := Quotient.exact (ht.trans he.symm)
  have hz (z) : σ.val z = u * τ.val z * u⁻¹ := by rw [hu, mul_inv_cancel_right]
  rw [hz, Units.val_mul, Units.val_mul, trace_units_conj, hs]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro b _
  simpa only [MulEquiv.symm_apply_apply] using M.trace x.G x.field_eq b (M.weil x.G x.field_eq w) 1 1

include M in
theorem group_eq (hg : GroundCompatible M) (hp : ∀ z, B.Presents z) (hk : x.G.kind = y.G.kind)
    (he : B.weilSum ρ (B.P x).blocks = B.weilSum ρ (B.P y).blocks) : x.G = y.G := by
  obtain ⟨σ,hs,hσ⟩ := x.ψ.property
  obtain ⟨τ,ht,hτ⟩ := y.ψ.property
  apply Index.eq_of_weil_trace _ _ σ τ hσ hτ hk (x.field_eq.trans y.field_eq.symm)
  intro w v hw
  rw [M.trace_at_key (hp x) _ hs, M.trace_at_key (hp y) _ ht, he, (hg x y w v).mp hw]

include M in
theorem weilSum_map (F : B.BlockInterchange) (x : Key K) (N : Multiset B.C.Block) :
    B.weilSum ρ (N.map F.op) = B.weilSum ρ N := by
  funext v
  rw [weilSum, weilSum, Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro b _
  simp only [Function.comp_apply, ← M.trace x.G x.field_eq]
  exact F.trace x b _

end BlockModels

variable {D : B.Transfers.{u,v,w,i,g,r,o,a}}

/-- At a fixed ambient index choose the kind of group and the twist from
the ordered sign and the trace on the Weil group before twisting. This
leaves the choice of conjugate-symplectic character free. -/
def Transfers.WeilChoices (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)) (G : Index (Quadratic W)) : Prop :=
  ∃ choose : Bool → (V → ℂ) → ECR.Kind × (B.C.U →* ℂˣ),
    ∀ y : Key K, y.G = G → ∀ s,
      ((D.choice y s).pos.key.G.kind, (D.choice y s).pos.factor.eta) =
        choose true (B.weilSum ρ ((B.P y).plus s)) ∧
      ((D.choice y s).neg.key.G.kind, (D.choice y s).neg.factor.eta) =
        choose false (B.weilSum ρ ((B.P y).minus s))

namespace BlockModels
variable (M : B.BlockModels ρ) (hg : GroundCompatible M) (hp : ∀ z, B.Presents z)
    {F : B.BlockInterchange}

include M hg hp in
private theorem side {N N' : Multiset B.C.Block} (p : B.Side x N) (q : B.Side y N')
    (hb : N' = N.map F.op)
    (he : (q.key.G.kind, q.factor.eta) = (p.key.G.kind, p.factor.eta)) :
    q.key.G = p.key.G ∧ q.factor.eta = p.factor.eta := by
  obtain ⟨hk,ht⟩ := Prod.mk.inj he
  refine ⟨M.group_eq hg hp hk ?_,ht⟩
  have hmap : (B.P q.key).blocks = (B.P p.key).blocks.map F.op := by
    rw [q.eq, p.eq, q.factor.twisted, p.factor.twisted, ht, hb, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun b _ => F.twist _ p.factor.isCharacter p.factor.selfDual b
  rw [hmap, M.weilSum_map F x]

include M hg hp in
theorem sideChoices (hc : D.WeilChoices ρ x.G) {d : B.Swap x} (J : d.Blocks) (hf : J.Carries F)
    (s : A (B.P x).I) : AubertFamily.SideChoices D s J := by
  obtain ⟨choose,hc⟩ := hc
  obtain ⟨ha,hb⟩ := hc x rfl s
  obtain ⟨ha',hb'⟩ := hc d.original rfl (J.representative s)
  conv at ha' => rhs; rw [J.plus s hf, M.weilSum_map F x]
  conv at hb' => rhs; rw [J.minus s hf, M.weilSum_map F x]
  obtain ⟨pos,pt⟩ := M.side hg hp (D.choice x s).pos (D.choice d.original (J.representative s)).pos (J.plus s hf)
    (ha'.trans ha.symm)
  obtain ⟨neg,nt⟩ := M.side hg hp (D.choice x s).neg (D.choice d.original (J.representative s)).neg (J.minus s hf)
    (hb'.trans hb.symm)
  exact ⟨pos,neg,pt,nt⟩

end BlockModels
end PacketTable
end Langlands.Endoscopy.Classification
