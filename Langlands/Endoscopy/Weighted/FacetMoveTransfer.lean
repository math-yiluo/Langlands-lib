import Langlands.Endoscopy.Weighted.FacetMoveMatrix
import Langlands.Endoscopy.Weighted.FacetMotionExtension
import Langlands.Endoscopy.Weighted.FacetPairedMoveAll

/-! # Comparing inverse actions before and after moving both positions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Move

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard FixerTopology
open scoped CategoryTheory.MonObj RationalLie GeometricLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {v w v' w' x y : ToralPoint D ℚ} {q d : ℚ}

local notation "Ω" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "ι" => Fin (Module.finrank ℤ D.X) ⊕ R
local notation "read" L => readBasis (R := R) L (Module.finBasis ℤ D.X)

attribute [local instance] Chart.rootsFinite

private theorem slice_apply {L : Type*} [Field L] (z : ToralPoint D L × (R → L))
    (x : ToralPoint D ℚ) (q : ℚ) (i : ι) :
    (read L) (weightSlice x q z) i = if coordShift x (block i) = q then (read L) z i else 0 := by
  cases i with
  | inl j => by_cases h : q = 0 <;> simp [readBasis, weightSlice, coordShift, block, h, eq_comm]
  | inr a => rfl

/-- On one output displacement level, deleting the other input levels changes
all coefficients by terms strictly above their cuts. -/
private theorem strict_discarded {m : GeometricLie.Points Ω C.G}
    (hm : Sends C m w v)
    (ht : ∀ a b, Tight C m w v a b → coordShift y a = coordShift x b)
    {X : Additive (lieKernel C.G Ω)} (hX : C.splitBound w d X)
    (j : ι) (hj : coordShift x (block j) = q) :
    (((d - coordShift v (block j) : ℚ) : ℝ) : WithTop ℝ) <
      ν (coords C (adjoint C.G Ω m X) j -
        coords C (adjoint C.G Ω m (C.directionProjection y q X)) j) := by
  rw [← Pi.sub_apply, ← map_sub, ← map_sub, ← sum_axis C (X - _), map_sum, map_sum,
    Finset.sum_apply]
  apply (ν).map_lt_sum WithTop.coe_ne_top
  intro i _
  have hi : coords C (C.directionProjection y q X) i =
      if coordShift y (block i) = q then coords C X i else 0 := by
    simp only [Chart.directionProjection, coords, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, slice_apply]
  rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, map_sub, Pi.sub_apply, hi]
  by_cases h : coordShift y (block i) = q
  · rw [ite_eq_left h, sub_self, zero_mul, AddValuation.map_zero]
    exact WithTop.coe_lt_top _
  rw [ite_eq_right h, sub_zero, AddValuation.map_mul]
  have hstrict := lt_of_le_of_ne ((sends_iff C m w v).mp hm i j) (fun he =>
    h ((ht _ _ (.inr ⟨i, j, rfl, rfl, he.symm⟩)).trans hj))
  have he : d - coordShift v (block j) =
      (d - coordShift w (block i)) + (coordShift w (block i) - coordShift v (block j)) := by ring
  rw [he, Rat.cast_add, WithTop.coe_add]
  exact WithTop.add_lt_add_of_le_of_lt WithTop.coe_ne_top ((bound_iff C _ _ _).mp hX i) hstrict

private theorem reduce_eq {d d' : ℚ} (hd : d = d') (z : P.graded.piece d)
    (z' : P.graded.piece d') (hz : ((d : ℝ) : WithTop ℝ) < ν (z.val.val - z'.val.val)) :
    P.graded.reduce d z = P.graded.reduce d' z' := by
  subst d'
  rw [← sub_eq_zero, ← map_sub, P.graded.ker_reduce]
  change ((d : ℝ) : WithTop ℝ) < ν (z - z').val.val at hz
  rw [← P.val_eq] at hz
  exact (ratToRealTop_lt_iff (a := (d : WithTop ℚ)) (b := P.graded.val (z - z').val)).mp hz

private theorem leading_eq_at (f : C.Coordinates) {d' : ℚ} (X : f.lattice v d) (Y : f.lattice v' d')
    (j : ι) (he : d - coordShift v (block j) = d' - coordShift v' (block j))
    (hz : (((d - coordShift v (block j) : ℚ) : ℝ) : WithTop ℝ) <
      ν (coords C (GeometricLie.extend Ω C.G X.val).val j -
        coords C (GeometricLie.extend Ω C.G Y.val).val j)) :
    (read (AlgebraicClosure k)) (f.leading v d X) j = (read (AlgebraicClosure k)) (f.leading v' d' Y) j := by
  rw [← f.spec, ← f.spec] at hz
  simp only [coords, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at hz
  cases j with
  | inl j =>
    simp only [block, Sum.elim_inl, coordShift, sub_zero] at he hz
    exact reduce_eq he (f.toralPiece v d X (Module.finBasis ℤ D.X j))
      (f.toralPiece v' d' Y (Module.finBasis ℤ D.X j)) hz
  | inr a =>
    exact reduce_eq (P := P) (d := rootDepth v d a) (d' := rootDepth v' d' a) he
      ⟨_, X.property.2 a⟩ ⟨_, Y.property.2 a⟩ hz

variable {s : Transport R k} {e : ℕ}

private theorem inverse_ext (g : GeometricLie.Points Ω C.G) (n : rationalPoints C.G)
    (X : RationalLie.Space C.G) :
    adjoint C.G Ω (g⁻¹ * geometricPoint C.G n)⁻¹
      (adjoint C.G Ω g⁻¹ (GeometricLie.extend Ω C.G X).val) =
      (GeometricLie.extend Ω C.G (n⁻¹ • X)).val := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, inv_inv, mul_inv_cancel_right,
    ← map_inv, C.extend_smul]
  rfl

/-- Project the input in the conjugate chart, then pull it back by the inverse
move. At the adjusted depth the selected part of the output has the same
leading term as at the original depth. -/
private theorem projected {g : GeometricLie.Points Ω C.G} {n : rationalPoints C.G}
    (hs : (C.rechart g).Realizes s) (hw : s.Position w) (hw' : s.Position w')
    (ha : Wild.Adjustment R (ringChar k) e w v w' v')
    (hl : Wild.Link (ringChar k) w v (Tight C (g⁻¹ * geometricPoint C.G n)⁻¹ w v))
    (hn : C.CarriesTo g v w n) (hk : C.CarriesTo g v' w' n)
    (f : C.Coordinates) (f' : (C.rechart g).Coordinates) (q : ℚ)
    (X : RationalLie.Space C.G) (hX : X ∈ f'.lattice w d) (hY : n⁻¹ • X ∈ f.lattice v d) :
    ∃ (U : RationalLie.Space C.G) (hU : U ∈ f'.lattice w' (d - q))
        (hV : n⁻¹ • U ∈ f.lattice v' (d - q)),
      f'.leading w' (d - q) ⟨U, hU⟩ = weightSlice (w - w') q (f'.leading w d ⟨X, hX⟩) ∧
      weightSlice (v - v') q (f.leading v d ⟨n⁻¹ • X, hY⟩) =
        weightSlice (v - v') q (f.leading v' (d - q) ⟨n⁻¹ • U, hV⟩) := by
  obtain ⟨U, hu⟩ := Chart.exists_directionProjection hs (hw'.sub_root hw) q X
  have hX₀ : X ∈ f'.lattice (w' + (w - w')) d := by rwa [show w' + (w - w') = w by abel]
  have hU := f'.mem_directionProjection hX₀ hu
  refine ⟨U, hU, (hk.inv_smul_mem_lattice_iff f f' _ _).mpr hU, ?_, ?_⟩
  · have hc (a : ToralPoint D ℚ) (e : a = w) (h : X ∈ f'.lattice a d) :
        f'.leading a d ⟨X, h⟩ = f'.leading w d ⟨X, hX⟩ := by subst a; rfl
    exact (f'.leading_directionProjection hX₀ hU hu).trans
      (congrArg (weightSlice (w - w') q) (hc (w' + (w - w')) (by abel) hX₀))
  apply readBasis_injective (AlgebraicClosure k) (Module.finBasis ℤ D.X)
  funext j
  rw [slice_apply, slice_apply]
  split_ifs with hj
  · apply leading_eq_at
    · have he : coordShift (v - v') (block j) =
          coordShift v (block j) - coordShift v' (block j) := by
        cases block j <;> simp [coordShift]
      rw [he] at hj
      linarith only [hj]
    · have he : adjoint C.G Ω g⁻¹ (GeometricLie.extend Ω C.G U).val =
          C.directionProjection (w - w') q
            (adjoint C.G Ω g⁻¹ (GeometricLie.extend Ω C.G X).val) := by
        have hu₀ : (GeometricLie.extend Ω C.G U).val = adjoint C.G Ω g
            (C.directionProjection (w - w') q
              (adjoint C.G Ω g⁻¹ (GeometricLie.extend Ω C.G X).val)) := hu
        rw [hu₀, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      have hb := ((sends_both_iff g n).mpr hn.bounds).2
      rw [← inverse_ext g n X, ← inverse_ext g n U, he]
      exact strict_discarded hb (ha.matchOn _ hl) ((f'.splitBound_iff w d X).mpr hX) j hj
  · rfl

private theorem leading_zero (hv : TamePoint (ringChar k) v) (hd : ringChar k ∣ d.den)
    (f : C.Coordinates) (X : f.lattice v d) : f.leading v d X = 0 := by
  refine Prod.ext (LinearMap.ext fun χ => P.reduce_of_untame d hd (f.toralPiece v d X χ))
    (funext fun a => P.reduce_of_untame _ ?_ ⟨_, X.property.2 a⟩)
  by_contra h
  have h' := not_dvd_den_add h (hv (D.datum.root a))
  rw [rootDepth, sub_add_cancel] at h'
  exact h' hd

variable {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}
  {E : Chart R Q}

/-- A paired comparison at the adjusted positions and tame depths gives the
comparison at the original positions and all rational depths. The moves must
carry both pairs of positions and the tight inverse entries must form links. -/
theorem inverse_transfer {g : GeometricLie.Points Ω C.G} {n : rationalPoints C.G}
    {g' : GeometricLie.Points (SeparableClosure L) E.G} {n' : rationalPoints E.G}
    (hs : (C.rechart g).Realizes s) (hs' : (E.rechart g').Realizes s)
    (hw : s.Position w) (hw' : s.Position w') (hv' : TamePoint (ringChar k) v')
    (ha : Wild.Adjustment R (ringChar k) e w v w' v')
    (hl : Wild.Link (ringChar k) w v (Tight C (g⁻¹ * geometricPoint C.G n)⁻¹ w v))
    (hl' : Wild.Link (ringChar k) w v (Tight E (g'⁻¹ * geometricPoint E.G n')⁻¹ w v))
    (hn : C.CarriesTo g v w n) (hn' : E.CarriesTo g' v w n')
    (hk : C.CarriesTo g v' w' n) (hk' : E.CarriesTo g' v' w' n')
    (f : C.Coordinates) (b : E.Coordinates)
    (f' : (C.rechart g).Coordinates) (b' : (E.rechart g').Coordinates)
    (hm : ∀ (d : ℚ), ¬ ringChar k ∣ d.den →
      ∀ (X : RationalLie.Space C.G) (Y : RationalLie.Space E.G)
        (hX : X ∈ f'.lattice w' d) (hY : Y ∈ b'.lattice w' d)
        (hX' : n⁻¹ • X ∈ f.lattice v' d) (hY' : n'⁻¹ • Y ∈ b.lattice v' d),
        f'.leading w' d ⟨X, hX⟩ = b'.leading w' d ⟨Y, hY⟩ →
        f.leading v' d ⟨n⁻¹ • X, hX'⟩ = b.leading v' d ⟨n'⁻¹ • Y, hY'⟩) :
    ∀ (d : ℚ) (X : RationalLie.Space C.G) (Y : RationalLie.Space E.G)
      (hX : X ∈ f'.lattice w d) (hY : Y ∈ b'.lattice w d)
      (hX' : n⁻¹ • X ∈ f.lattice v d) (hY' : n'⁻¹ • Y ∈ b.lattice v d),
      f'.leading w d ⟨X, hX⟩ = b'.leading w d ⟨Y, hY⟩ →
      f.leading v d ⟨n⁻¹ • X, hX'⟩ = b.leading v d ⟨n'⁻¹ • Y, hY'⟩ := by
  intro d X Y hX hY hX' hY' he
  apply weightSlice_ext (v - v')
  intro q
  obtain ⟨U, hU, hU', eu, eu'⟩ := projected hs hw hw' ha hl hn hk f f' q X hX hX'
  obtain ⟨V, hV, hV', ev, ev'⟩ := projected hs' hw hw' ha hl' hn' hk' b b' q Y hY hY'
  refine eu'.trans (Eq.trans (congrArg (weightSlice (v - v') q) ?_) ev'.symm)
  by_cases hd : ringChar k ∣ (d - q).den
  · exact (leading_zero hv' hd f ⟨_, hU'⟩).trans (leading_zero hv' hd b ⟨_, hV'⟩).symm
  · exact hm _ hd U V hU hV hU' hV' (eu.trans ((congrArg (weightSlice (w - w') q) he).trans ev.symm))

end Langlands.Endoscopy.Weighted.Facet.Move
