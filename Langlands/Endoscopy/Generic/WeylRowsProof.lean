import Langlands.Endoscopy.Generic.WeylRows
import Langlands.Endoscopy.LieTrace.ComparisonReductionProof
import Langlands.Endoscopy.LieKernel.WeilProof

/-! # Transporting a relative kernel identity through Weyl sums -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace MeasureTheory Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances _root_.Topology

universe u o y z
namespace WeylRows
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] {ψ : UnitaryAdditiveCharacter F}
  {D : OrdinaryData G H} {P : Kernel G ψ} {Q : Kernel H ψ}

private theorem linear {J : Type*} [Fintype J] {C : Cartans G}
    (c : J → ℂ) {φ : J → Space G → ℂ} {t : J → ℂ}
    (h : ∀ j, P.WeylSum C (φ j) (t j)) :
    P.WeylSum C (fun v => ∑ j, c j * φ j v) (∑ j, c j * t j) := by
  have hint (i : Fin C.n) (j : J) (_ : j ∈ Finset.univ) :
      Integrable (fun v : Cartan G (C.point i) => c j * φ j v.val) (P.dZ (C.point i)) :=
    ((h j).1 i).const_mul _
  refine ⟨fun i => integrable_finsetSum _ (hint i), ?_⟩
  simp_rw [fun j => (h j).2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (hint i), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, mul_left_comm]

private theorem weighted {I : Type*} (hp : P.IsKernel) (C : Cartans G)
    (R : OrbitalRows G I) (i : I) (h : ∀ j, Regular G (R.point i j))
    (c : ℂ) (f : SchwartzBruhat (Space G)) :
    P.WeylSum C (fun z => P.J z f * (c * R.column P z i)) (c * R.values P (P.hat f) i) := by
  have s := linear (C := C) (fun j => c * R.weight i j)
    (fun j => hp.expansion C _ (h j) f)
  simp only [OrbitalRows.column, OrbitalRows.values, Finset.mul_sum]
  convert s using 1
  · funext z
    exact Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun j _ => by ring

omit [LocallyOfFiniteType G.X.hom] in
private theorem weight (hq : Q.IsKernel) (r : OrdinaryRow K D)
    (hr : ∀ j, Regular H (r.Y.point j))
    (hs : ∀ w v, Regular H w → Regular H v → v ∈ LieKernel.stable H K w →
      (ordinaryTarget K D).column Q v r = (ordinaryTarget K D).column Q w r)
    (hb : ∀ x, Regular H x → ∀ L : Set (Space H), IsCompact L → ∃ M : ℝ, ∀ v ∈ L, ‖Q.iHat x v‖ ≤ M) :
    RegularWeight K H (fun v => (ordinaryTarget K D).column Q v r) := by
  refine ⟨fun w hw => ?_, hs, fun L hL => ?_⟩
  · have h (j : Fin r.Y.n) : ∀ᶠ v in 𝓝 w, Q.iHat (r.Y.point j) v = Q.iHat (r.Y.point j) w :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hq.locallyConstant _ w (hr j) hw)
    filter_upwards [eventually_all.mpr h] with v hv
    exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (hv j)
  · choose M hM using fun j => hb _ (hr j) L hL
    refine ⟨∑ j, M j, fun v hv => ?_⟩
    simp only [OrbitalRows.column, ordinaryTarget, one_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => hM j v hv))

private theorem reindex [CharZero F] [IsAlgClosure F K]
    (hc : OrdinaryComparison K D P Q) (V : ∀ x, Regular G x → Reverse K D x)
    (r : OrdinaryRow K D) (f : SchwartzBruhat (Space G)) :
    (fun z => P.J z f * (P.gamma / Q.gamma * (ordinarySource K D).column P z r)) =
      reverseSum P V (fun v => (ordinaryTarget K D).column Q v r) f := by
  funext x
  by_cases hx : Regular G x
  · simp only [reverseSum, dite_eq_left hx]
    congr 1
    let R := V x hx
    have h := (hc r.y r.mem x hx).2 ⟨r.X, r.Y, R.Z, R.classes⟩
    have hn := ComparisonReduction.gamma_ne weil Q
    rw [div_mul_eq_mul_div, div_eq_iff hn, mul_comm _ Q.gamma]
    simp only [OrdinaryAt] at h
    conv_rhs at h =>
      arg 2
      rw [Finset.sum_comm]
    simpa only [OrbitalRows.column, ordinarySource, ordinaryTarget, one_mul, Finset.mul_sum] using! h
  · simp only [reverseSum, dite_eq_right hx, Kernel.J, zero_mul]

end WeylRows
open WeylRows

set_option maxHeartbeats 1500000 in
theorem weylRows : WeylRowsStatement.{u,o,y,z} := by
  intro F K _ _ _ _ _ _ _ _ G H _ _ _ _ D ψ P Q C E V Ω _ _ m p Y _ Z _ A B T U a b
    hp hq hc hd hx hy hr hcont hs hb hA hB hT hU
  have hw (i : OrdinaryRow K D) := weight hq i (hy i) (hs i) hb
  refine ⟨div_ne_zero (ComparisonReduction.gamma_ne weil P) (ComparisonReduction.gamma_ne weil Q),
    (fun i w => (hcont.tendsto w).eventually ((hw i).1 _ (hr w))), ?_, ?_⟩
  · intro i f
    have s := weighted hp C (ordinarySource K D) i (hx i) (P.gamma / Q.gamma) (a f)
    rw [reindex hc V i (a f)] at s
    simp only [hA, hT]
    exact (hd _ (hw i)).1 _ _ s
  · intro i g
    have s := weighted hq E (ordinaryTarget K D) i (hy i) 1 (b g)
    simp only [one_mul] at s
    simp only [hB, hU]
    exact (hd _ (hw i)).2 _ _ s

end Langlands.Endoscopy.Generic
