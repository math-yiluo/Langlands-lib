import Langlands.Algebra.HarishChandra.RankOneCartanArc

/-!
# Comparing the full and rank-one chart values
-/

namespace Langlands.Algebra.HarishChandra.LieRootChart.RootPair

open RootExponentialChart GenericRootArc RootArcLocalization
open scoped TensorProduct

noncomputable section

variable {k L ι : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L] [Fintype ι]
  [DecidableEq ι] {C : Data k L ι} {i j : ι} (R : RootPair C i j)

local notation "U" => MvPolynomial ι k

variable {A : Type*} [CommRing A] [Algebra k A]

/-- In the partial chart the value of a reflection invariant is polynomial
in the wall coordinates and in the rank-one quadratic invariant. -/
def partialValue (q : U) (f : U →+* A) (z : ι → PowerSeries A) : PowerSeries A :=
  let v := slice R.active (PowerSeries.C ∘ base C.roots f) z
  RankOneSlice.value q (algebraMap k (PowerSeries A)) (R.wallPart v)
    (C.basis.repr R.coroot) (R.parameter v) (v i) (R.oppositeCoord v)

omit [Fintype ι] in
private theorem constantCoeff_slice {B : Type*} [CommRing B]
    (active : List ι) (h : ι → B) (z : ι → PowerSeries B)
    (hz : ∀ l, PowerSeries.constantCoeff (z l) = 0) :
    PowerSeries.constantCoeff ∘ slice active (PowerSeries.C ∘ h) z = h := by
  funext l
  by_cases hl : l ∈ active <;> simp [slice, hl, hz]

variable {B : Type*} [Field B] [CharZero B] [Algebra k B] [Algebra ℚ A] [Algebra ℚ B]

/-- Over a common coefficient field, evaluating the partial chart agrees
with evaluating on the Cartan arc in the full chart. -/
theorem map_partialValue {V : Type*} [AddCommGroup V] [Module k V]
    (τ : L →ₗ[k] V) (hτ : ∀ x y : L, τ ⁅x, y⁆ = 0)
    (hsep : ∀ x : L, (∀ y : L, ⁅x, y⁆ = 0) → τ x = 0 → x = 0)
    (f : U →+* A) (hf : f.comp MvPolynomial.C = algebraMap k A) (g : A →ₐ[k] B)
    (hunit : IsUnit ((g.toRingHom.comp f) (rootFactor C.matrix C.roots i)))
    (q : U) (hq : ∀ v : ι → k,
      q.eval (RankOneSlice.reflection (RingHom.id k) (C.weight i) (C.basis.repr R.coroot) v) =
        q.eval v)
    {z : ι → PowerSeries A} {zFull : ι → PowerSeries B}
    (hz : Solves (matrices C.matrix f) C.exponent R.active (base C.roots f) (arc C.roots f) z)
    (hFull : Solves (matrices C.matrix (g.toRingHom.comp f)) C.exponent C.roots
      (base C.roots (g.toRingHom.comp f)) (arc C.roots (g.toRingHom.comp f)) zFull) :
    PowerSeries.map g.toRingHom (R.partialValue q f z) =
      sliceValue C.roots (g.toRingHom.comp f) q C.roots zFull := by
  let ψ := PowerSeries.map g.toRingHom
  let f' := g.toRingHom.comp f
  have hf' : f'.comp MvPolynomial.C = algebraMap k B := by
    change g.toRingHom.comp (f.comp MvPolynomial.C) = _
    rw [hf]
    exact RingHom.ext g.commutes
  let z' := ψ ∘ z
  have hmap := hz.map g.toRingHom ψ (PowerSeries.map_C _) (fun p hp => by
    change PowerSeries.constantCoeff (PowerSeries.map g.toRingHom p) = 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hp, map_zero])
  have hb' : g.toRingHom ∘ base C.roots f = base C.roots f' := by
    funext l
    by_cases hl : l ∈ C.roots <;> simp [base, hl, f']
  have ha' : ψ ∘ arc C.roots f = arc C.roots f' := by
    funext l
    simp [ψ, arc, f']
  rw [hb', ha'] at hmap
  change Solves (matrices C.matrix f') C.exponent R.active (base C.roots f')
    (arc C.roots f') z' at hmap
  let v := slice R.active (PowerSeries.C ∘ base C.roots f') z'
  have hvC := constantCoeff_slice R.active (base C.roots f') z' hmap.1
  have hv (l : ι) (hl : l ∈ C.roots) (hli : l ≠ i) (hlj : l ≠ j) : v l = 0 := by
    change slice R.active (PowerSeries.C ∘ base C.roots f') z' l = 0
    rw [slice, ite_eq_left ((R.mem_active l).mpr ⟨hl, hli, hlj⟩)]
    simp [base, hl]
  have hbi : PowerSeries.constantCoeff (v i) = 0 := by
    simpa [base, R.left_mem] using congrFun hvC i
  have hcj : PowerSeries.constantCoeff (v j) = 0 := by
    simpa [base, R.right_mem] using congrFun hvC j
  have hpar : IsUnit (PowerSeries.constantCoeff (R.parameter v)) := by
    have hC : PowerSeries.constantCoeff.comp (algebraMap k (PowerSeries B)) = algebraMap k B := by
      ext a
      simp [PowerSeries.algebraMap_apply]
    have hbase : PowerSeries.constantCoeff ∘ R.cartanPart v = base C.roots f' := by
      rw [R.map_cartanPart, show PowerSeries.constantCoeff ∘ v = _ from hvC]
      funext l
      by_cases hl : l ∈ C.roots <;> simp [RootPair.cartanPart, base, hl]
    rw [parameter, map_mul, Data.weightValue, RankOneSlice.map_linearForm, hC, hbase]
    change IsUnit (algebraMap k B (2 : k)⁻¹ * C.weightValue i (base C.roots f'))
    have hw : -(f' (rootFactor C.matrix C.roots i)) = C.weightValue i (base C.roots f') := by
      rw [C.map_rootFactor f' hf' R.left_mem, neg_neg]
    rw [← hw]
    exact ((isUnit_iff_ne_zero.mpr (inv_ne_zero two_ne_zero)).map (algebraMap k B)).mul hunit.neg
  obtain ⟨r, hr, E, hEv, hE0, hEτ⟩ := R.exists_cartanArc τ hτ v hv hpar hbi hcj
  let s := slice C.roots (PowerSeries.C ∘ base C.roots f') zFull
  let w := R.wallPart v + r • R.corootCoords
  let F := C.chartEquiv zFull C.roots
  let G := C.chartEquiv z' R.active
  have hFs : F (C.vector s) = C.vector (arc C.roots f') :=
    C.chartEquiv_apply f' hf' _ hFull
  have hGw : G (E (C.vector w)) = C.vector (arc C.roots f') := by
    rw [hEv]
    exact C.chartEquiv_apply f' hf' _ hmap
  have hs0 (l : ι) (hl : l ∈ C.roots) : s l = 0 := by simp [s, slice, base, hl]
  have hw0 (l : ι) (hl : l ∈ C.roots) : w l = 0 := by simp [w, hl]
  have hEq : s = w := by
    apply C.vector.injective
    refine eq_of_conjugate_cartan_arcs C.basis τ hsep F (E.trans G)
      (hFs.trans hGw.symm) (fun y l => C.chartEquiv_constantCoeff _ _ (fun t _ => hFull.1 t) y l)
      (fun y l => ?_) (C.chartEquiv_projection τ hτ _ _ _) (?_)
      (fun l => C.weightValue l s) (fun l => C.weightValue l w)
      (C.adjointMatrix_cartan s hs0) (C.adjointMatrix_cartan w hw0)
    · rw [LieEquiv.trans_apply]
      exact (C.chartEquiv_constantCoeff _ _ (fun t _ => hmap.1 t) (E y) l).trans (hE0 y l)
    · rw [LieEquiv.trans_apply]
      exact (C.chartEquiv_projection τ hτ _ _ _).trans (hEτ _)
  let vA := slice R.active (PowerSeries.C ∘ base C.roots f) z
  have hvMap : ψ ∘ vA = v := by
    dsimp only [vA]
    rw [map_slice]
    have hh : ψ ∘ (PowerSeries.C ∘ base C.roots f) = PowerSeries.C ∘ base C.roots f' := by
      funext l
      have h := congrFun hb' l
      simpa only [Function.comp_apply, ψ, PowerSeries.map_C] using congrArg PowerSeries.C h
    rw [hh]
  have hψ : ψ.comp (algebraMap k (PowerSeries A)) = algebraMap k (PowerSeries B) := by
    apply RingHom.ext
    intro a
    simp [ψ, PowerSeries.algebraMap_apply]
  have hr' : r ^ 2 = ψ ((R.parameter vA) ^ 2 + vA i * R.oppositeCoord vA) := by
    rw [map_add, map_pow, map_mul, R.map_parameter ψ hψ, R.map_oppositeCoord ψ hψ, hvMap]
    rw [show ψ (vA i) = v i from congrFun hvMap i]
    exact hr
  let : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  let : CharZero (PowerSeries B) := Algebra.charZero_of_charZero B (PowerSeries B)
  have hval := RankOneSlice.map_value hq R.weight_coroot ψ (algebraMap k (PowerSeries A))
    (R.wallPart vA) (R.weightValue_wallPart vA) (R.parameter vA) (vA i) (R.oppositeCoord vA) r hr'
  rw [hψ] at hval
  change ψ (R.partialValue q f z) = _
  change ψ (R.partialValue q f z) = _ at hval
  rw [hval]
  change _ = q.eval₂ (PowerSeries.C.comp (f'.comp MvPolynomial.C)) s
  rw [hf', hEq]
  rw [show PowerSeries.C.comp (algebraMap k B) = algebraMap k (PowerSeries B) by
    ext a
    simp [PowerSeries.algebraMap_apply]]
  congr 1
  funext l
  have hwl := congrFun ((R.map_wallPart ψ hψ vA).trans (congrArg R.wallPart hvMap)) l
  have hh := congrFun (R.map_corootCoords ψ hψ) l
  exact congrArg₂ (fun a c => a + r * c) hwl hh

end
end Langlands.Algebra.HarishChandra.LieRootChart.RootPair
