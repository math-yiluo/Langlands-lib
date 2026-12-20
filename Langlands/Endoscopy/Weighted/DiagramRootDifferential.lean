import Langlands.Endoscopy.Weighted.DiagramRootChart
import Langlands.Endoscopy.Weighted.RootFieldExponential
import Langlands.LinearAlgebra.RootDatumEllipticDescent

/-! # Differentials of the active norm characters -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard Langlands.LinearAlgebra.RootDatumEllipticDescent

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}

namespace DiagramRootOrbit
variable (o : DiagramRootOrbit C)

/-- Orbit length for the twist on the ambient root. -/
def length : ℕ := Function.minimalPeriod T.θ.indexEquiv o.α

theorem length_pos : 0 < o.length :=
  Function.minimalPeriod_pos_of_mem_periodicPts (T.θ.indexEquiv.injective.mem_periodicPts o.α)

theorem length_dvd : o.length ∣ T.n := by
  apply Function.IsPeriodicPt.minimalPeriod_dvd
  apply D.datum.coroot.injective
  have h (l : ℕ) : D.datum.coroot (T.θ.indexEquiv^[l] o.α) =
      (diagramTwist (D := D) T.θ ^ l) (D.datum.coroot o.α) := by
    rw [LinearEquiv.pow_apply]
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coroot_indexEquiv, ih]
      rfl
  rw [h, T.quotient.period]
  rfl

theorem even_length (hm : o.Multipliable) : 2 ∣ o.length := by
  obtain ⟨β, hβ⟩ := hm
  exact ⟨_, o.period β hβ⟩

open scoped Classical in
/-- The coefficient of the centralizer root in the norm differential.
For an active negative sign, the centralizer root is doubled. -/
def scale {L : Type*} [Field L] (z : L) : ℕ :=
  if z = -1 ∧ 2 ∣ o.length then o.length / 2 else o.length

variable {L : Type*} [Field L]

theorem scale_dvd (z : L) : o.scale z ∣ o.length := by
  unfold scale
  split
  · next h => exact Nat.div_dvd_of_dvd h.2
  · exact dvd_refl _

theorem scale_pos (z : L) : 0 < o.scale z := Nat.pos_of_dvd_of_pos (o.scale_dvd z) o.length_pos

def scaleUnit [CharZero L] (z : L) : Lˣ := Units.mk0 (o.scale z : L) (by
  exact_mod_cast (o.scale_pos z).ne')

theorem scale_norm {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime] (z : K) (hp : ‖(p : K)‖ < 1) (hn : ¬p ∣ T.n) :
    ‖(o.scaleUnit z : K)‖ = 1 :=
  norm_natCast_eq_one_of_not_dvd hp fun he => hn (he.trans ((o.scale_dvd z).trans o.length_dvd))

/-- Integral pairing identity extended to the toral Lie algebras. -/
theorem differential_eq {j : G.I} (d : ℕ)
    (hd : ∀ y, (o.length : ℤ) * diagramRestriction C o.α y = (d : ℤ) * G.datum.root' j y)
    {K : Type} [Field K] (Z : K ⊗[ℤ] G.Y) :
    diagramToralPoint D' K (T.π.toIntLinearMap.baseChange K (C.g.baseChange K Z)) o.χ =
      (d : K) * diagramToralPoint G K Z (G.datum.root j) := by
  induction Z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, mul_add]
  | tmul k y =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
    change k * algebraMap ℤ K (D'.datum.toLinearMap o.χ (T.π (C.g y))) =
      (d : K) * (k * algebraMap ℤ K (G.datum.root' j y))
    rw [o.norm.on_fixed C, ← length, hd, map_mul, map_natCast, mul_left_comm]

end DiagramRootOrbit

namespace DiagramRootChart
variable {F K : Type} [Field F] [NormedField K] [CharZero K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom S.toGrp.X.hom]
  (R : DiagramRootChart C K S) (ε : rationalPoints S.toGrp)

/-- The norm differential divided by the orbit multiplier. -/
def lieValue (X : Additive (lieKernel S.toGrp F)) (i : R.Index) : R.rootField i :=
  rootFieldDifferential K S (R.character i) X / ((R.orbit i).scaleUnit (R.value ε i)).val

/-- After rescaling, each active value is the value of a root of the
connected centralizer on the corresponding toral Lie element. -/
theorem lieValue_root (hC : HasDiagramCentralizerRoots C (R.point ε))
    (s : D.Y →+ Additive ℂˣ) (i : R.Index) (r : RootFactor (R.rootField i))
    (hk : r.kind = (R.orbit i).kind s) (ha : r.active (R.value ε i))
    (X : Additive (lieKernel S.toGrp F)) (Z : K ⊗[ℤ] G.Y)
    (hx : ∀ χ, torusDifferential K S (R.coord χ) X =
      diagramToralPoint D' K (T.π.toIntLinearMap.baseChange K (C.g.baseChange K Z)) χ) :
    ∃ j, (R.lieValue ε X i : K) = diagramToralPoint G K Z (G.datum.root j) := by
  let o := R.orbit i
  let z := R.value ε i
  suffices ∃ j, ∀ y, (o.length : ℤ) * diagramRestriction C o.α y =
      (o.scale z : ℤ) * G.datum.root' j y by
    obtain ⟨j, hj⟩ := this
    refine ⟨j, ?_⟩
    have hn : (o.scale z : K) ≠ 0 := by exact_mod_cast (o.scale_pos z).ne'
    change (R.rootField i).val (rootFieldDifferential K S (R.character i) X /
      (o.scale z : R.rootField i)) = _
    rw [map_div₀, map_natCast]
    change torusDifferential K S (R.coord o.χ) X / (o.scale z : K) = _
    rw [hx, o.differential_eq _ hj, mul_div_cancel_left₀ _ hn]
  have hsign : (1 : R.rootField i) ≠ -1 := by norm_num
  rcases o.active_root hC R.norms s (R.rootField i).val.toRingHom (z := z)
      (R.value_eq ε i) r hk ha with ⟨he, j, hj⟩ | ⟨he, j, hj⟩
  · refine ⟨j, fun y => ?_⟩
    rw [hj, DiagramRootOrbit.scale, ite_eq_right (fun h => hsign (he.symm.trans h.1))]
  · have hm : o.Multipliable := by
      rcases ((o.active_iff s r hk z).mp ha).2 with h | h
      · exact (hsign (h.1.symm.trans he)).elim
      · exact h.2
    refine ⟨j, fun y => ?_⟩
    have hd : (o.scale z : ℤ) * 2 = (o.length : ℤ) := by
      rw [DiagramRootOrbit.scale, ite_eq_left ⟨he, o.even_length hm⟩]
      exact_mod_cast Nat.div_mul_cancel (o.even_length hm)
    rw [hj, LinearMap.smul_apply, two_smul, ← two_mul, ← mul_assoc, hd]

open CentralProjection

omit [CharZero K] in
private theorem root_eq_zero_on_center (j : G.I) (w : K ⊗[ℤ] centralLattice G) :
    diagramToralPoint G K ((centralLattice G).subtype.baseChange K w) (G.datum.root j) = 0 := by
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | tmul k y =>
    rw [LinearMap.baseChange_tmul]
    change k * algebraMap ℤ K (G.datum.root' j y.val) = 0
    rw [DiagramCentersProof.mem_centralLattice.mp y.property j, map_zero, mul_zero]

/-- In the splitting of the diagram one centralizer root works for every
choice of the last central coordinate. -/
theorem lieValue_split (hC : HasDiagramCentralizerRoots C (R.point ε))
    (s : D.Y →+ Additive ℂˣ) (i : R.Index) (r : RootFactor (R.rootField i))
    (hk : r.kind = (R.orbit i).kind s) (ha : r.active (R.value ε i))
    {u : (K ⊗[ℤ] A.Y) ≃ₗ[K] K ⊗[ℤ] B.Y}
    {v : DiagramCenter K D' ≃ₗ[K] DiagramCenter K H × DiagramCenter K G}
    (hs : IsDiagramSplitting K C u v) (X : Additive (lieKernel S.toGrp F))
    (x : K ⊗[ℤ] A.Y) (y : DiagramCenter K D')
    (hx : ∀ χ, torusDifferential K S (R.coord χ) X =
      diagramToralPoint D' K (diagramFirstCoordinates K T (x, y)) χ) :
    ∃ j, ∀ w, (R.lieValue ε X i : K) = diagramToralPoint G K
      (diagramSecondCoordinates K C (u x, (v y).1, w)) (G.datum.root j) := by
  obtain ⟨j, hj⟩ := R.lieValue_root ε hC s i r hk ha X
    (diagramSecondCoordinates K C (u x, v y)) (fun χ => by rw [hs, hx])
  refine ⟨j, fun w => ?_⟩
  rw [hj]
  simp only [diagramSecondCoordinates, diagramCentralSum, LinearMap.coprod_apply,
    map_add, LinearMap.add_apply, root_eq_zero_on_center]

end DiagramRootChart
end Langlands.Endoscopy.Weighted
