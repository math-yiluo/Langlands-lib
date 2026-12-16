import Langlands.Representation.RealReductive.CartanRegularCoordinatesStatement
import Langlands.Representation.RealReductive.CartanIncidenceCoordinatesProof
import Langlands.Representation.RealReductive.RegularTriangularLiftProof
import Langlands.Representation.RealReductive.CartanFlagDiscriminantProof
import Langlands.Representation.RealReductive.CartanGalleryProductProof
import Langlands.Representation.RealReductive.CartanSliceUniformBound

open Module Topology Langlands.RealReductive.AdjointEnd
open Langlands.LinearAlgebra.WeightedBasis Langlands.RealReductive.AdjointCentralizer
open scoped TensorProduct
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v
attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal

private theorem diagonal_inv {V : Type*} [LieRing V] [LieAlgebra ℂ V]
    [FiniteDimensional ℂ V] {ι : Type} [Fintype ι] (b : Basis ι ℂ V) (w : ι → ℝ)
    (T : (Module.End ℂ V)ˣ) (ht : IsUpper b w T.val) (j : ι)
    (hd : ∃ c : ℂ, gr b w T.val (b j) = c • b j) :
    b.repr (T.val (b j)) j * b.repr ((T⁻¹).val (b j)) j = 1 := by
  classical
  obtain ⟨c,hc⟩ := hd
  have h (U : Module.End ℂ V) : b.repr (U (b j)) j = b.repr (gr b w U (b j)) j := by
    rw [gr_basis,projEq,repr_proj,ite_eq_left rfl]
  have he := LinearMap.congr_fun (gr_mul_gr_inv ht).2 (b j)
  rw [Module.End.mul_apply,hc,map_smul,Module.End.one_apply] at he
  rw [h T.val,h (T⁻¹).val,hc,map_smul,Finsupp.smul_apply,smul_eq_mul,Basis.repr_self,
    Finsupp.single_eq_same,mul_one,← smul_eq_mul,← Finsupp.smul_apply,← map_smul,he,
    Basis.repr_self,Finsupp.single_eq_same]

private theorem cancel_minor {J K Δ a b c m p t : ℝ} (ha : a ≠ 0)
    (hΔ : Δ ^ 2 = m * a) (hh : b * p ^ 2 = a * t ^ 2)
    (hj : J * (K * Δ) = c * p) :
    J ^ 2 * m * K ^ 2 * b = c ^ 2 * t ^ 2 := by
  apply mul_right_cancel₀ ha
  calc
    _ = (J * (K * Δ)) ^ 2 * b := by rw [mul_pow, mul_pow, hΔ]; ring
    _ = c ^ 2 * (b * p ^ 2) := by rw [hj]; ring
    _ = _ := by rw [hh]; ring

set_option maxHeartbeats 3000000 in
theorem cartanRegularCoordinates
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : CartanRegularCoordinatesStatement R := by
  classical
  intro hI hfull h hh B f hf W d a L E ι τ n κ
  obtain ⟨s,S,hS,htri⟩ := regularTriangularLift R hI hfull h hh B f hf
  obtain ⟨φ,σ,l,b,c,hc,hφ,hchart⟩ := cartanIncidenceCoordinates R h hh.1 B f hf W d a
  choose Z hZ using hchart
  let I := (κ → κ) × (Fin W.n → Bool) × ↥s
  let e := Fintype.equivFin I
  refine ⟨_,fun i => Z (e.symm i).1 (e.symm i).2.1 (e.symm i).2.2.val,S,φ,σ,b,‖c‖,
    hS,norm_pos_iff.mpr hc,?_⟩
  intro y x g u hy
  obtain ⟨k,hk,N,T,hNS,hKS,hN,hT,hgr,hlo⟩ := htri d a y hy x
  let K := k * N 0
  let V := T 0
  obtain ⟨hK,_,_,_,ht,hfix,he⟩ := hlo.self_of_nhds
  change K * V = R.complexAdjointUnits (g * R.prodExpG a 0) * K at he
  rw [R.prodExpG_zero, mul_one] at he
  have hlie (X Y : L) : V.val ⁅X,Y⁆ = ⁅V.val X,V.val Y⁆ := by
    have hV : V = K⁻¹ * R.complexAdjointUnits g * K := by
      rw [mul_assoc,← he,inv_mul_cancel_left]
    rw [hV,Units.val_mul,Units.val_mul]
    have hK' := (mem_centralizerGroup.mp hK).lie
    have hi := (mem_centralizerGroup.mp (Subgroup.inv_mem _ hK)).lie
    simp only [Module.End.mul_apply]
    rw [show K.val ⁅X,Y⁆ = ⁅K.val X,K.val Y⁆ from hK' X Y]
    change (K⁻¹).val (R.complexAdjoint g ⁅K.val X,K.val Y⁆) =
      ⁅(K⁻¹).val (R.complexAdjoint g (K.val X)),(K⁻¹).val (R.complexAdjoint g (K.val Y))⁆
    rw [LieEquiv.map_lie]
    exact hi _ _
  obtain ⟨D⟩ := cartanGalleryProduct R h hh B f W V.val hlie hfix
  obtain ⟨hpos,_,hflag⟩ := cartanFlagDiscriminant R h hh B f hf W y V ht hgr
  have hp : ‖B.positiveMinor f V.val‖ ≠ 0 := by
    rw [hpos,norm_ne_zero_iff]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (R.cartanRootCharacter h (B.root (W.order i).val) y).ne_zero
  let Δ := LinearMap.det (1 - (V⁻¹).val * proj B.b (fun i => f (B.root i) < 0))
  have hΔ : B.flagMinor f V = Δ := by
    unfold RealReductiveGroup.CartanRootFrame.flagMinor coordinateMinor Δ
    congr 1
    apply LinearMap.ext
    intro X
    simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply]
    abel
  rw [hΔ] at hflag
  have hd : Δ ≠ 0 := by
    intro hz
    have hn := mul_ne_zero (abs_ne_zero.mpr (show R.weylDiscriminant ((y : R.zeroGroup) : G) ≠ 0 from hy)) hp
    exact hn (by rw [← hflag,hz,norm_zero,zero_pow (by decide : 2 ≠ 0)])
  choose ρ hρ using hφ u
  obtain ⟨J,hreal,hjac⟩ := hZ ρ D.branch k g N T D rfl hN hT (by
    filter_upwards [hlo] with t h'
    exact ⟨h'.1,h'.2.1,h'.2.2.1,h'.2.2.2.1,h'.2.2.2.2.1,h'.2.2.2.2.2.2⟩) hd
  let δ := Sum.elim (fun j => B.b.repr (V.val (B.b j)) j) (fun j => φ (ρ j) j u.val) ∘ l
  let i : I := (ρ,D.branch,⟨k,hk⟩)
  refine ⟨e i,N 0,K,V,D,δ,J,hNS,hKS,he,?_,?_,?_⟩
  · intro t
    dsimp only [δ,Function.comp_apply]
    cases l t with
    | inl j =>
      refine Or.inl ⟨j,rfl,diagonal_inv B.b (f ∘ B.root) V ht j ?_⟩
      change ∃ c : ℂ, gr B.b (f ∘ B.root) (T 0).val (B.b j) = c • B.b j
      rw [hgr]
      by_cases hj : B.root j = 0
      · exact ⟨1, by rw [one_smul]; exact B.fixed y j hj⟩
      · exact ⟨_, B.diagonal y j hj⟩
    | inr j => exact Or.inr ⟨ρ j,j,rfl,hρ j⟩
  · simp only [e.symm_apply_apply]
    exact hreal
  · change J * (LinearMap.det K.val * Δ) = c * (∏ j, D.diag j) * ∏ t, δ t at hjac
    have hn := congrArg norm hjac
    simp only [norm_mul,norm_prod] at hn
    rw [show R.weylDiscriminant g = _ from R.weylDiscriminant_conjugate x ((y : R.zeroGroup) : G)]
    have h := cancel_minor (J := ‖J‖) (K := ‖LinearMap.det K.val‖) (c := ‖c‖ * ∏ t, ‖δ t‖)
      hp hflag D.product (by rw [hn]; ring)
    rw [h]; ring

end Langlands.RealReductive
