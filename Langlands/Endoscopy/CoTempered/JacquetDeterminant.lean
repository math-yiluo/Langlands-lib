import Langlands.Endoscopy.Classification.TensorRange
import Langlands.Automorphic.Unramified.MatrixTraceGeneratingSeriesProof
import Langlands.Cohomology.Weights.PowerSums
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! # Catalog determinants along an ordinary Witt tower -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Parameter Parameter.LocalKind CoTempered Matrix
open scoped Classical
universe u v w i g r o
variable {V : Type u} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x y : Key K}

/-- Eigenvalues of all the blocks, with both algebraic and block multiplicities. -/
def blockEigenvalues (B : PacketTable.{u,v,w,i,g,r,o} K) (G : Index (Quadratic V))
    (e : G.extension = K) (L : Multiset B.C.Block) (z : ASource nonarchimedean G.Weil) :
    Multiset ℂ := L.bind fun b => ((B.block G e b).val z).val.charpoly.roots

variable {G : Index (Quadratic V)} {e : G.extension = K}

theorem blockEigenvalues_prod (L : Multiset B.C.Block) (z : ASource nonarchimedean G.Weil) :
    (B.blockEigenvalues G e L z).prod = B.blockDet G e L z := by
  unfold blockEigenvalues blockDet
  induction L using Multiset.induction_on with
  | empty => simp
  | cons b L ih =>
    rw [Multiset.cons_bind, Multiset.prod_add, ih, Multiset.map_cons, Multiset.prod_cons,
      det_eq_prod_roots_charpoly]

theorem blockEigenvalues_powerSum (L : Multiset B.C.Block) (z : ASource nonarchimedean G.Weil)
    (k : ℕ) :
    ((B.blockEigenvalues G e L z).map (fun a => a ^ k)).sum =
      (L.map fun b => trace ((B.block G e b).val (z ^ k)).val).sum := by
  unfold blockEigenvalues
  induction L using Multiset.induction_on with
  | empty => simp
  | cons b L ih =>
    rw [Multiset.cons_bind, Multiset.map_add, Multiset.sum_add, ih, Multiset.map_cons,
      Multiset.sum_cons, map_pow, Units.val_pow_eq_pow_val,
      Automorphic.Unramified.trace_pow_eq_sum_roots_charpoly_pow]

/-- A presentation by traces determines the complete eigenvalue multiset at
an element of the Arthur source, even for a different representative. -/
theorem Presents.eigenvalues (p : B.Presents x)
    (σ : ARep nonarchimedean x.G.Weil x.G.degree) (hs : aClassOf σ = x.ψ.val)
    (z : ASource nonarchimedean x.G.Weil) :
    B.blockEigenvalues x.G x.field_eq (B.P x).blocks z = (σ.val z).val.charpoly.roots := by
  obtain ⟨τ,ht,htz⟩ := p.1
  obtain ⟨u,hu⟩ := Quotient.exact (ht.trans hs.symm)
  have hz (a) : σ.val a = u * τ.val a * u⁻¹ := by rw [hu, mul_inv_cancel_right]
  refine Cohomology.Weights.multiset_eq_of_eventual_powerSums_eq (N := 0) ?_ ?_ ?_
  · intro h
    obtain ⟨b,_,hb⟩ := Multiset.mem_bind.mp h
    exact ((B.block x.G x.field_eq b).val z).det_ne_zero
      ((det_eq_prod_roots_charpoly _).trans (Multiset.prod_eq_zero hb))
  · intro h
    exact (σ.val z).det_ne_zero ((det_eq_prod_roots_charpoly _).trans (Multiset.prod_eq_zero h))
  · intro k _
    rw [blockEigenvalues_powerSum, ← htz,
      ← Automorphic.Unramified.trace_pow_eq_sum_roots_charpoly_pow,
      ← Units.val_pow_eq_pow_val, ← map_pow, hz, Units.val_mul, Units.val_mul, trace_units_conj]

theorem Presents.blockDet_eq (p : B.Presents x)
    (σ : ARep nonarchimedean x.G.Weil x.G.degree) (hs : aClassOf σ = x.ψ.val)
    (z : ASource nonarchimedean x.G.Weil) :
    B.blockDet x.G x.field_eq (B.P x).blocks z = (σ.val z).val.det := by
  rw [← blockEigenvalues_prod, p.eigenvalues σ hs, det_eq_prod_roots_charpoly]

private theorem same_det {H : Index (Quadratic V)} (same : G.SameFamily H)
    (ordinary : G.extension = none) (σ : ARep nonarchimedean G.Weil G.degree)
    (τ : ARep nonarchimedean H.Weil H.degree) (hs : G.Fits σ.val) (ht : H.Fits τ.val) (v : V) :
    ∃ w w', ground G w = v ∧ ground H w' = v ∧
      GeneralLinearGroup.det (σ.val ((w,1),1)) = GeneralLinearGroup.det (τ.val ((w',1),1)) := by
  cases G <;> cases H <;> simp only [Index.SameFamily, Index.extension, reduceCtorEq] at same ordinary
  case oddSO.oddSO =>
    exact ⟨v,v,rfl,rfl,(DFunLike.congr_fun hs.2 ((v,1),1)).trans
      (DFunLike.congr_fun ht.2 ((v,1),1)).symm⟩
  case sp.sp =>
    exact ⟨v,v,rfl,rfl,(DFunLike.congr_fun hs.2 ((v,1),1)).trans
      (DFunLike.congr_fun ht.2 ((v,1),1)).symm⟩
  case evenO.evenO n η hn m ξ hm =>
    subst ξ
    exact ⟨v,v,rfl,rfl,(DFunLike.congr_fun hs.2 ((v,1),1)).trans
      (DFunLike.congr_fun ht.2 ((v,1),1)).symm⟩

/-- The catalog characters of two presented keys in the same ordinary
family agree, without a comparison of the individual Jordan blocks. -/
theorem OrdinaryDeterminants.sameFamily (det : B.OrdinaryDeterminants)
    (px : B.Presents x) (py : B.Presents y) (same : x.G.SameFamily y.G) (hk : K = none) :
    B.C.det (B.P y).blocks = B.C.det (B.P x).blocks := by
  obtain ⟨q,surj,hq⟩ := det hk
  obtain ⟨σ,hs,fs⟩ := x.ψ.property
  obtain ⟨τ,ht,ft⟩ := y.ψ.property
  apply MonoidHom.ext
  intro b
  obtain ⟨v,rfl⟩ := surj b
  obtain ⟨w,w',hw,hw',hd⟩ := same_det same (x.field_eq.trans hk) σ τ fs ft v
  apply Units.ext
  have hx := hq x.G x.field_eq (B.P x).blocks w 1 1
  have hy := hq y.G y.field_eq (B.P y).blocks w' 1 1
  rw [hw] at hx
  rw [hw'] at hy
  rw [hy, hx, px.blockDet_eq σ hs, py.blockDet_eq τ ht]
  exact congrArg Units.val hd.symm

end Langlands.Endoscopy.Classification.PacketTable
