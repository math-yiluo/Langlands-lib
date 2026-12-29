import Langlands.Endoscopy.CoTempered.MixedCatalogNames
import Langlands.Automorphic.Unramified.MatrixTraceGeneratingSeriesProof
import Langlands.Cohomology.Weights.PowerSums
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! # Determinants and the mixed block names -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedKeys
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Matrix
open Langlands.VirtualRepresentation.Weil ExactCoefficients Langlands.FiniteRepresentation
open scoped Classical
universe u g r i o w t v k a l m
namespace MixedCatalogNames

private theorem det_mul_copies {m n : ℕ} (A : ComplexGL m) (B : ComplexGL n) (r : ℕ)
    (h : ∀ k : ℕ, trace (A.val ^ k) = (r : ℂ) * trace (B.val ^ k)) :
    A.val.det = B.val.det ^ r := by
  have e : A.val.charpoly.roots = r • B.val.charpoly.roots := by
    refine Cohomology.Weights.multiset_eq_of_eventual_powerSums_eq (N := 0) ?_ ?_ ?_
    · intro hz
      exact A.det_ne_zero ((det_eq_prod_roots_charpoly _).trans (Multiset.prod_eq_zero hz))
    · intro hz
      exact B.det_ne_zero ((det_eq_prod_roots_charpoly _).trans
        (Multiset.prod_eq_zero (Multiset.mem_nsmul.mp hz).2))
    · intro k _
      simpa only [Automorphic.Unramified.trace_pow_eq_sum_roots_charpoly_pow,
        Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul] using h k
  rw [det_eq_prod_roots_charpoly, e, Multiset.prod_nsmul, det_eq_prod_roots_charpoly]

private theorem det_square {Γ : Type t} [Group Γ] {n : ℕ} (D : ConjugationData Γ)
    (P : Γ →* ComplexGL n) (h : IsConjugateSelfDual D P) (z : Γ) (hz : D.c z = z) :
    (P z).val.det ^ 2 = 1 := by
  obtain ⟨A, hA⟩ := h
  have he := congrArg Matrix.det (hA z)
  rw [det_mul, det_mul, det_transpose, hz, mul_comm A.val.det] at he
  have hdet := mul_right_cancel₀ A.det_ne_zero he
  rw [pow_two]
  calc
    _ = ((P z)⁻¹).val.det * (P z).val.det := congrArg (· * (P z).val.det) hdet
    _ = 1 := by rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {Y : Type m} [Group Y] [TopologicalSpace Y] {ρ : ∀ b, ARep nonarchimedean Y (B.C.dim b)}
    {block : W × ℕ+ × ℕ+ → B.C.Block} (tensor : TensorTraces c block)

private theorem surj (G : Index (Quadratic V)) (h : G.extension = none) :
    Function.Surjective (ground G) := by
  cases G <;> first | exact Function.surjective_id | cases h

private theorem fixed (G : Index (Quadratic V)) (h : G.extension = none)
    (z : ASource nonarchimedean G.Weil) : (PacketCoordinates.familyConj G).c z = z := by
  cases G <;> first | rfl | cases h

include tensor in
omit [DecidableEq W] in
private theorem power (b : W) (hb : Relevant c b) (l m : ℕ+) (w : c.pres.residual.G.Weil) :
    ((B.block c.pres.residual.G c.pres.residual.field_eq (block (b, l, m))).val ((w, 1), 1)).val.det =
    ((B.block c.pres.residual.G c.pres.residual.field_eq (block (b, 1, 1))).val ((w, 1), 1)).val.det ^
      (l.val * m.val) := by
  apply det_mul_copies
  intro k
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow]
  have hz : (((w, (1 : SL₂)), (1 : SL₂)) ^ k) = ((w^k, 1), 1) := by simp
  rw [hz, tensor _ hb l m c.pres.residual c.T.field₀ (w^k) 1 1,
    tensor _ hb 1 1 c.pres.residual c.T.field₀ (w^k) 1 1,
    trace_arthurHom_one, map_one, map_one, trace_unit, trace_unit, Nat.cast_mul]
  ring

end MixedCatalogNames
open MixedCatalogNames

/-- Realize the mixed names with the catalog exchange and a single Weil index
for each label across all pairs of positive lengths. -/
theorem mixedCatalogNames : MixedCatalogNamesStatement.{u,g,r,i,o,w,t,v,k,a,l,m} := by
  intro names parity V grp top K B J Λ S R W dec ok c Y grpY topY ρ M A det
  obtain ⟨line, tensor, gl, self⟩ := names c M A
  let block (z : W × ℕ+ × ℕ+) := M.shape.symm (line z.1, z.2)
  change TensorTraces c block at tensor
  obtain ⟨dual, good⟩ := parity c M A block tensor
  let χ (b : W) := B.C.det {block (b, 1, 1)}
  let x := c.pres.residual
  have square (hk : K = none) : ∀ z ∈ c.X.φ₀, χ z.1 ^ 2 = 1 := by
    obtain ⟨q, hq, hd⟩ := det hk
    rintro ⟨b, n⟩ hb
    apply MonoidHom.ext
    intro u
    obtain ⟨v, rfl⟩ := hq u
    obtain ⟨w, rfl⟩ := surj x.G (x.field_eq.trans hk) v
    apply Units.ext
    have he := hd x.G x.field_eq {block (b, 1, 1)} w 1 1
    simp only [PacketTable.blockDet, Multiset.map_singleton, Multiset.prod_singleton] at he
    change ((χ b (q (ground x.G w))) ^ 2 : ℂˣ).val = 1
    rw [Units.val_pow_eq_pow_val, show (χ b (q (ground x.G w))).val = _ from he]
    exact det_square _ _ ((M.self_iff A x _).mp (dual b ⟨n, hb⟩)) _
      (fixed _ (x.field_eq.trans hk) _)
  have determinant (hk : K = none) (T : MixedReplacement.Blocks W)
      (ht : ∀ z ∈ T, allowed c z.1 ((z.2.1.val + z.2.2.val - 1) % 2)) :
      B.C.det (T.map block) = (T.map fun z => χ z.1 ^ (z.2.1.val * z.2.2.val)).prod := by
    obtain ⟨q, hq, hd⟩ := det hk
    apply MonoidHom.ext
    intro u
    obtain ⟨v, rfl⟩ := hq u
    obtain ⟨w, rfl⟩ := surj x.G (x.field_eq.trans hk) v
    apply Units.ext
    refine (hd x.G x.field_eq _ w 1 1).trans ?_
    induction T using Multiset.induction_on with
    | empty => simp [PacketTable.blockDet]
    | @cons z T ih =>
      obtain ⟨b, l, m⟩ := z
      obtain ⟨n, hb, _⟩ := ht (b, l, m) (Multiset.mem_cons_self _ _)
      have he : (χ b (q (ground x.G w))).val =
          ((B.block x.G x.field_eq (block (b, 1, 1))).val ((w, 1), 1)).val.det := by
        simpa only [PacketTable.blockDet, Multiset.map_singleton, Multiset.prod_singleton] using
          hd x.G x.field_eq {block (b, 1, 1)} w 1 1
      have ih' := ih (fun z hz => ht z (Multiset.mem_cons_of_mem hz))
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, MonoidHom.mul_apply,
        MonoidHom.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val, he, ← ih']
      simp only [PacketTable.blockDet, Multiset.map_cons, Multiset.prod_cons]
      exact congrArg (· * _) (power tensor b (Or.inr ⟨n, hb⟩) l m w)
  let I := Names.ofTensor block (starCatalog A M.toBlockModels M.compatible).1 tensor M.exchange
    (fun b x => M.exchange_trace x.G x.field_eq b) gl self good χ square determinant
  exact ⟨I, tensor, rfl, line, fun _ => M.shape.apply_symm_apply _⟩

end Langlands.Endoscopy.CoTempered
