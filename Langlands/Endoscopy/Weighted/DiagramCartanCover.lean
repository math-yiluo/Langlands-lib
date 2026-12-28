import Langlands.Endoscopy.Weighted.DiagramSimplePeriods
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # The covering map in simple coordinates for a reductive root datum -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup.AbsoluteTorus
open Principal Multiplicative
open scoped Classical Matrix
set_option maxHeartbeats 1900000

variable {I X Y : Type} [AddCommGroup X] [AddCommGroup Y] {Q : RootDatum I X Y}
  (b : Q.flip.Base)

/-- Rows are simple roots and columns are simple coroots. -/
def simplePairing : Matrix b.support b.support ℤ :=
  Matrix.of fun i j => Q.pairing i.val j.val

/-- Compute on the root spans so that the central directions can be present. -/
theorem simplePairing_det [Fintype I] : (simplePairing b).det ≠ 0 := by
  intro hd
  obtain ⟨v,hv,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  let y := ∑ j : b.support, v j • Q.coroot j.val
  have h (i : b.support) : Q.root' i.val y = 0 := by
    change Q.root' i.val (∑ j : b.support, v j • Q.coroot j.val) = 0
    rw [map_sum]
    simp only [map_zsmul,RootPairing.root'_coroot_eq_pairing,zsmul_eq_mul,Int.cast_id]
    simpa only [Matrix.mulVec,dotProduct,simplePairing,Matrix.of_apply,Pi.zero_apply,
      mul_comm] using congrFun e i
  have hall (i : I) : Q.flip.coroot' i y = 0 := by
    let f := (Q.toLinearMap.flip y).comp (Q.rootSpan ℤ).subtype
    have hs : Submodule.span ℤ (Q.flip.flip.rootSpanMem ℤ '' b.flip.support) ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,hk,rfl⟩
      exact h ⟨k,hk⟩
    rw [b.flip.spanIntRootSupport] at hs
    exact hs (show Q.rootSpanMem ℤ i ∈ ⊤ from trivial)
  have hy : y = 0 := by
    apply Submodule.disjoint_def.mp Q.flip.disjoint_rootSpan_ker_rootForm
    · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Q.flip.rootSpanMem ℤ j.val).property
    · rw [LinearMap.mem_ker]
      ext z
      simp only [Q.flip.rootForm_apply_apply,hall,zero_mul,Finset.sum_const_zero,LinearMap.zero_apply]
  exact hv (funext (Fintype.linearIndependent_iff.mp b.linearIndepOn_root v hy))

variable {F : Type} [CommGroup F] {J : Type} [Fintype J]

/-- Integer matrices acting on tuples of scalar points. -/
def matrixPower (C : Matrix J J ℤ) (t : J → F) (i : J) : F := ∏ j, t j ^ C i j

omit [Fintype J] in
private theorem prod_exp (x : F) (n : J → ℤ) (s : Finset J) :
    ∏ j ∈ s, x ^ n j = x ^ (∑ j ∈ s, n j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add]

theorem matrixPower_mul (C D : Matrix J J ℤ) (t : J → F) :
    matrixPower C (matrixPower D t) = matrixPower (C * D) t := by
  funext i
  simp only [matrixPower,← Finset.prod_zpow,← zpow_mul]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun j _ => by
    rw [prod_exp,Matrix.mul_apply]
    simp only [mul_comm]

theorem matrixPower_smul [DecidableEq J] (d : ℤ) (t : J → F) (i : J) :
    matrixPower (d • (1 : Matrix J J ℤ)) t i = t i ^ d := by
  rw [matrixPower,Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ h
    simp [Ne.symm h]

variable {Γ A B : Type*} [Group Γ] [CommGroup A] [CommGroup B] {Z : TorusComplex Γ A B}
  (U : AbsoluteTorus Q Z F)

theorem simple_ext {v v' : B} (h : ∀ i : b.support, U.root i.val v = U.root i.val v') : v = v' := by
  apply U.ad.injective
  apply MonoidHom.ext
  intro x
  have hs : Submodule.span ℤ (Q.rootSpanMem ℤ '' b.flip.support) = ⊤ := b.flip.spanIntRootSupport
  have hx : x.toAdd ∈ Submodule.span ℤ (Q.rootSpanMem ℤ '' b.flip.support) := by
    rw [hs]; trivial
  refine Submodule.span_induction (p := fun y _ => U.ad v (ofAdd y) = U.ad v' (ofAdd y))
    ?_ (by simp) ?_ ?_ hx
  · rintro _ ⟨i,hi,rfl⟩
    exact h ⟨i,hi⟩
  · intro u w _ _ hu hw
    rw [ofAdd_add,map_mul,map_mul,hu,hw]
  · intro n u _ hu
    rw [ofAdd_zsmul,map_zpow,map_zpow,hu]

namespace Cover
variable {U} (q : U.Cover)

theorem project_simple (t : b.support → F) (i : b.support) :
    U.root i.val (q.π (U.simpleProduct b t)) = matrixPower (simplePairing b) t i := by
  simp only [simpleProduct_apply,map_prod,q.cartan,matrixPower,simplePairing,Matrix.of_apply]

include b in
theorem surjective_of_divisible [Fintype I]
    (hd : ∀ n : ℤ, n ≠ 0 → Function.Surjective fun x : F => x ^ n) : Function.Surjective q.π := by
  intro v
  let C := simplePairing b
  choose t ht using fun i : b.support => hd C.det (simplePairing_det b) (U.root i.val v)
  refine ⟨U.simpleProduct b (matrixPower C.adjugate t),simple_ext b U fun i => ?_⟩
  rw [q.project_simple,matrixPower_mul,show simplePairing b = C from rfl,Matrix.mul_adjugate,
    matrixPower_smul]
  exact ht i

include b in
theorem surjective_units [Fintype I] {K : Type} [Field K] [IsAlgClosed K]
    {T : AbsoluteTorus Q Z Kˣ} (c : T.Cover) : Function.Surjective c.π := by
  apply c.surjective_of_divisible b
  intro n hn z
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq z.val (Int.natAbs_pos.mpr hn)
  have h : u ≠ 0 := by
    rintro rfl
    rw [zero_pow (Int.natAbs_pos.mpr hn).ne'] at hu
    exact z.ne_zero hu.symm
  have e : (Units.mk0 u h) ^ n.natAbs = z := Units.ext (by simpa using hu)
  rcases Int.natAbs_eq n with he | he
  · exact ⟨Units.mk0 u h,by change _ ^ n = z; rw [he,zpow_natCast,e]⟩
  · exact ⟨(Units.mk0 u h)⁻¹,by change _ ^ n = z; rw [he,zpow_neg,zpow_natCast,inv_pow,e,inv_inv]⟩

include q in
theorem simple_injective [Fintype I]
    (ht : ∀ n : ℤ, n ≠ 0 → Function.Injective fun x : F => x ^ n) :
    Function.Injective (U.simpleProduct b) := by
  intro x y h
  let C := simplePairing b
  have he : matrixPower C x = matrixPower C y := by
    funext i
    rw [← q.project_simple b,← q.project_simple b,h]
  have e := congrArg (matrixPower C.adjugate) he
  rw [matrixPower_mul,matrixPower_mul,Matrix.adjugate_mul] at e
  funext i
  apply ht _ (simplePairing_det b)
  simpa only [matrixPower_smul] using congrFun e i

/-- For torsion-free scalars, recover the weight characters from the cover. -/
def weights [Fintype I] (ht : ∀ n : ℤ, n ≠ 0 → Function.Injective fun x : F => x ^ n) :
    U.Weights b := by
  let e := MulEquiv.ofBijective (U.simpleProduct b) ⟨q.simple_injective b ht,q.simple_surjective b⟩
  refine ⟨fun i => (Pi.evalMonoidHom (fun _ => F) i).comp e.symm.toMonoidHom,?_⟩
  intro i j t
  let x : b.support → F := fun k => if j = k then t else 1
  have he : e x = U.coroot j.val t := by
    change U.simpleProduct b x = _
    rw [simpleProduct_apply,Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [x]
    · intro k _ hk
      simp [x,Ne.symm hk]
  change e.symm (U.coroot j.val t) i = _
  rw [← he,MulEquiv.symm_apply_apply]

end Cover
end Langlands.Endoscopy.Weighted.WeylCup.AbsoluteTorus
