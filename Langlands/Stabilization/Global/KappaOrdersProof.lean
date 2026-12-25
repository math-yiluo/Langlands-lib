import Langlands.Stabilization.Global.KappaOrders
import Langlands.Stabilization.Global.EvenCentreProof
import Mathlib.Analysis.Complex.Convex
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-! # The component factor for the global twists: proof

The fixed centre `fixedG L` is computed from one lift of each element of `W`. It is the
continuous image of the scalar group `ℂˣ` in the two general linear cases and a finite
group in the even orthogonal and unitary cases, the former by `evenFixedCentre`.
-/

noncomputable section
namespace Langlands.Stabilization.Global

open Endoscopy Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Coefficient

universe u

/-! ### Finite subgroups of the matrix group -/

/-- A finite Hausdorff group has trivial identity component. -/
private theorem connectedComponentOfOne_eq_bot (A : Type*) [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [T1Space A] [Finite A] :
    Subgroup.connectedComponentOfOne A = ⊥ := by
  ext x
  change x ∈ connectedComponent (1 : A) ↔ x ∈ (⊥ : Subgroup A)
  rw [connectedComponent_eq_singleton, Set.mem_singleton_iff, Subgroup.mem_bot]

/-- For a finite Hausdorff group the component order is the order. -/
private theorem componentOrder_of_finite (A : Type*) [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [T1Space A] [Finite A] :
    componentOrder A = Nat.card A := by
  rw [componentOrder, connectedComponentOfOne_eq_bot, Subgroup.index_bot]

/-- A finite subgroup of a complex matrix group has trivial identity component. -/
private theorem neutral_eq_bot {n : ℕ} (U : Subgroup (ComplexGL n)) [Finite U] :
    neutral U = ⊥ := by
  rw [neutral, connectedComponentOfOne_eq_bot, Subgroup.map_bot]

/-! ### The fixed centre from one lift of each element -/

section Lifts

variable {W : Type u} [Group W] {L : TwistedMatrixLGroup W}

private theorem mem_fixedG_iff {z : ComplexGL L.n} :
    z ∈ fixedG L ↔ z ∈ L.dual ∧ ∀ x ∈ L.group, x.1 * z = z * x.1 := by
  simp only [fixedG, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_centralizer_iff,
    MonoidHom.inl_apply]
  constructor
  · rintro ⟨hz, h⟩
    exact ⟨hz, fun x hx => congrArg Prod.fst (h x hx)⟩
  · rintro ⟨hz, h⟩
    exact ⟨hz, fun x hx => Prod.ext (h x hx) (by simp)⟩

variable {D : Type} [Group D] (e : D ≃* L.dual) (act : W → D → D)

/-- An element of the fixed centre comes from a central element of `D` fixed by every `w`. -/
private theorem exists_of_mem_fixedG (hL : HasLifts L e act) {z : ComplexGL L.n}
    (hz : z ∈ fixedG L) :
    ∃ y : D, (e y).val = z ∧ y ∈ Subgroup.center D ∧ ∀ w, act w y = y := by
  obtain ⟨hzd, hc⟩ := mem_fixedG_iff.mp hz
  refine ⟨e.symm ⟨z, hzd⟩, by simp, ?_, fun w => ?_⟩
  · refine Subgroup.mem_center_iff.mpr fun x => e.injective (Subtype.ext ?_)
    have hx : ((e x).val, (1 : W)) ∈ L.group := (e x).property
    simp only [map_mul, Subgroup.coe_mul, MulEquiv.apply_symm_apply]
    exact hc _ hx
  · obtain ⟨g, hg, hact⟩ := hL w
    refine e.injective (Subtype.ext ?_)
    rw [← hact, MulEquiv.apply_symm_apply]
    have hgz : g * z = z * g := hc _ hg
    rw [hgz, mul_inv_cancel_right]

/-- Conversely a central element of `D` fixed by every `w` lies in the fixed centre. -/
private theorem mem_fixedG_of_central (hL : HasLifts L e act) {y : D}
    (hy : y ∈ Subgroup.center D) (hw : ∀ w, act w y = y) : (e y).val ∈ fixedG L := by
  refine mem_fixedG_iff.mpr ⟨(e y).property, fun x hx => ?_⟩
  obtain ⟨g, hg, hact⟩ := hL x.2
  have hd : x.1 * g⁻¹ ∈ L.dual := by
    show MonoidHom.inl (ComplexGL L.n) W (x.1 * g⁻¹) ∈ L.group
    have hm := L.group.mul_mem hx (L.group.inv_mem hg)
    convert hm using 1
    ext <;> simp
  set d := e.symm ⟨_, hd⟩
  have hde : (e d).val = x.1 * g⁻¹ := by simp [d]
  have hx1 : x.1 = (e d).val * g := by rw [hde, inv_mul_cancel_right]
  have hgz : g * (e y).val * g⁻¹ = (e y).val := by rw [hact, hw]
  have hdy : (e d).val * (e y).val = (e y).val * (e d).val := by
    have h := congrArg (fun t => (e t).val) (Subgroup.mem_center_iff.mp hy d)
    simpa using h
  rw [hx1]
  calc (e d).val * g * (e y).val = (e d).val * (g * (e y).val * g⁻¹) * g := by group
    _ = (e y).val * ((e d).val * g) := by rw [hgz, hdy, mul_assoc]

/-- A finite set of fixed central elements gives a finite fixed centre. -/
private theorem finite_fixedG (hL : HasLifts L e act)
    (hZ : {y : D | y ∈ Subgroup.center D ∧ ∀ w, act w y = y}.Finite) : Finite (fixedG L) := by
  have hsub : (fixedG L : Set (ComplexGL L.n)) ⊆
      (fun y => (e y).val) '' {y : D | y ∈ Subgroup.center D ∧ ∀ w, act w y = y} := by
    intro z hz
    obtain ⟨y, hy, hc, hw⟩ := exists_of_mem_fixedG e act hL hz
    exact ⟨y, ⟨hc, hw⟩, hy⟩
  exact ((hZ.image _).subset hsub).to_subtype

end Lifts

/-- Finite fixed centre: κ and its component group are trivial. -/
private theorem kappa_of_finite {W : Type u} [Group W] (L : TwistedMatrixLGroup W)
    [Finite (fixedG L)] : kappaG L = ⊥ ∧ componentOrder (kappaG L) = 1 := by
  have h : kappaG L = ⊥ := by rw [kappaG, neutral_eq_bot, bot_inf_eq]
  refine ⟨h, ?_⟩
  have : Finite (kappaG L) := by rw [h]; infer_instance
  rw [componentOrder_of_finite, h, Subgroup.card_bot]

/-! ### Scalars -/

private theorem continuous_scalar (N : ℕ) :
    Continuous (Matrix.GeneralLinearGroup.scalar (Fin N) : ℂˣ → ComplexGL N) := by
  apply Continuous.units_map
  change Continuous fun a : ℂ => Matrix.scalar (Fin N) a
  simp only [Matrix.scalar_apply]
  exact (continuous_pi fun _ => continuous_id).matrix_diagonal

private theorem scalar_injective {N : ℕ} (hN : 0 < N) :
    Function.Injective (Matrix.GeneralLinearGroup.scalar (Fin N) : ℂˣ → ComplexGL N) := by
  intro a b h
  have h' := congrArg (fun g : ComplexGL N => (g : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩) h
  simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq] at h'
  exact Units.ext h'

private theorem exists_scalar {N : ℕ} {y : ComplexGL N} (hy : y ∈ Subgroup.center (ComplexGL N)) :
    ∃ c : ℂˣ, Matrix.GeneralLinearGroup.scalar (Fin N) c = y := by
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hy
  exact hy

private theorem scalar_mem_center (N : ℕ) (c : ℂˣ) :
    Matrix.GeneralLinearGroup.scalar (Fin N) c ∈ Subgroup.center (ComplexGL N) := by
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
  exact ⟨c, rfl⟩

/-- The pinned inverse transpose inverts scalars. -/
private theorem theta_scalar (N : ℕ) (c : ℂˣ) :
    UnitaryExtension.theta N (Matrix.GeneralLinearGroup.scalar (Fin N) c) =
      Matrix.GeneralLinearGroup.scalar (Fin N) c⁻¹ := by
  rw [UnitaryExtension.theta, glTwist_one, Shimura.KottwitzDual.twist_apply]
  have h : Shimura.KottwitzDual.transposeInv N ℂ (Matrix.GeneralLinearGroup.scalar (Fin N) c) =
      Matrix.GeneralLinearGroup.scalar (Fin N) c⁻¹ := by
    ext : 1
    rw [Shimura.KottwitzDual.transposeInv_val, ← map_inv, Matrix.GeneralLinearGroup.coe_scalar]
    simp [Matrix.scalar_apply]
  rw [h, ← Matrix.GeneralLinearGroup.scalar_commute, mul_inv_cancel_right]

private theorem eq_one_or_eq_neg_one {c : ℂˣ} (h : c⁻¹ = c) : c = 1 ∨ c = -1 := by
  have h2 : (c : ℂ) * c = 1 := by
    have := congrArg (fun u : ℂˣ => (u : ℂ)) (inv_eq_iff_mul_eq_one.mp h)
    simpa using this
  rcases mul_self_eq_one_iff.mp h2 with h' | h'
  · exact Or.inl (Units.ext h')
  · exact Or.inr (Units.ext (by simpa using h'))

/-! ### A connected scalar fixed centre on which the twist acts by inversion -/

private theorem kappa_of_scalars {W : Type u} [Group W] (L : TwistedMatrixLGroup W)
    (S : ℂˣ →* ComplexGL L.n) (hS : Continuous S) (hinj : Function.Injective S)
    (hfix : ∀ z, z ∈ fixedG L ↔ ∃ c, S c = z)
    (htw : ∀ c, L.twist * S c * L.twist⁻¹ = S c⁻¹) :
    Nat.card (kappaG L) = 2 ∧ componentOrder (kappaG L) = 2 := by
  have hmemS : ∀ c, S c ∈ fixedG L := fun c => (hfix _).2 ⟨c, rfl⟩
  -- The fixed centre is connected, as the image of `ℂˣ`.
  let f : ℂˣ → fixedG L := fun c => ⟨S c, hmemS c⟩
  have hf : Continuous f := hS.subtype_mk _
  have hf1 : f 1 = 1 := Subtype.ext (map_one S)
  have hneutral : ∀ c, S c ∈ neutral (fixedG L) := fun c =>
    Subgroup.mem_map.mpr ⟨f c,
      (isPreconnected_range hf).subset_connectedComponent ⟨1, hf1⟩ ⟨c, rfl⟩, rfl⟩
  have hneutral_le : neutral (fixedG L) ≤ fixedG L := by
    rintro _ ⟨u, -, rfl⟩
    exact u.property
  -- The twist-fixed elements are the images of the two square roots of unity.
  have hmem : ∀ z, z ∈ kappaG L ↔ z = S 1 ∨ z = S (-1) := by
    intro z
    constructor
    · rintro ⟨hz, ht⟩
      obtain ⟨c, rfl⟩ := (hfix z).1 (hneutral_le hz)
      have hc : L.twist * S c = S c * L.twist :=
        Subgroup.mem_centralizer_iff.mp ht _ rfl
      have hinv : c⁻¹ = c := hinj (by rw [← htw, hc, mul_inv_cancel_right])
      rcases eq_one_or_eq_neg_one hinv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · have hneg : (-1 : ℂˣ)⁻¹ = -1 := Units.ext (by simp)
      rintro (rfl | rfl)
      · rw [map_one]; exact (kappaG L).one_mem
      · refine ⟨hneutral _, Subgroup.mem_centralizer_iff.mpr ?_⟩
        rintro _ rfl
        have h := htw (-1)
        rw [hneg] at h
        conv_rhs => rw [← h]
        rw [inv_mul_cancel_right]
  have hset : (kappaG L : Set (ComplexGL L.n)) = {S 1, S (-1)} := by
    ext z
    simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact hmem z
  have hne : S 1 ≠ S (-1) := fun h => by
    have h' := congrArg (fun u : ℂˣ => (u : ℂ)) (hinj h)
    norm_num at h'
  have hcard : Nat.card (kappaG L) = 2 := by
    rw [← SetLike.coe_sort_coe, hset, Nat.card_coe_set_eq, Set.ncard_pair hne]
  have : Finite (kappaG L) := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  exact ⟨hcard, by rw [componentOrder_of_finite, hcard]⟩

/-! ### The four cases -/

private theorem exists_not_mem {W : Type u} [Group W] {H : Subgroup W} (hH : H.index = 2) :
    ∃ w, w ∉ H := by
  by_contra h
  have htop : H = ⊤ := eq_top_iff.mpr fun x _ => by
    by_contra hx
    exact h ⟨x, hx⟩
  rw [htop, Subgroup.index_top] at hH
  exact absurd hH (by norm_num)

/-- Twisted split `GL_N`: the scalar torus is connected and the twist inverts it. -/
theorem splitGLKappa : SplitGLKappa.{u} := by
  intro W _ L N hN e he hL hT
  let S : ℂˣ →* ComplexGL L.n :=
    L.dual.subtype.comp (e.toMonoidHom.comp (Matrix.GeneralLinearGroup.scalar (Fin N)))
  have hS : Continuous S := continuous_subtype_val.comp (he.comp (continuous_scalar N))
  have hinj : Function.Injective S :=
    Subtype.val_injective.comp (e.injective.comp (scalar_injective hN))
  refine kappa_of_scalars L S hS hinj (fun z => ⟨fun hz => ?_, ?_⟩) (fun c => ?_)
  · obtain ⟨y, rfl, hy, -⟩ := exists_of_mem_fixedG e _ hL hz
    obtain ⟨c, rfl⟩ := exists_scalar hy
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact mem_fixedG_of_central e _ hL (scalar_mem_center N c) (fun _ => rfl)
  · change L.twist * (e _).val * L.twist⁻¹ = (e _).val
    rw [hT, theta_scalar]

/-- Twisted `GL_N × GL_N`: the diagonal scalar torus is connected and the twist inverts it. -/
theorem quadraticGLKappa : QuadraticGLKappa.{u} := by
  classical
  intro W _ L N hN H hH e he hL hT
  obtain ⟨w₀, hw₀⟩ := exists_not_mem hH
  let sc := Matrix.GeneralLinearGroup.scalar (Fin N) (R := ℂ)
  let S : ℂˣ →* ComplexGL L.n :=
    L.dual.subtype.comp (e.toMonoidHom.comp (sc.prod sc))
  have hS : Continuous S := continuous_subtype_val.comp
    (he.comp ((continuous_scalar N).prodMk (continuous_scalar N)))
  have hinj : Function.Injective S := by
    intro a b h
    have h' := e.injective (Subtype.val_injective h)
    exact scalar_injective hN (congrArg Prod.fst h')
  refine kappa_of_scalars L S hS hinj (fun z => ⟨fun hz => ?_, ?_⟩) (fun c => ?_)
  · obtain ⟨y, rfl, hy, hfix⟩ := exists_of_mem_fixedG e _ hL hz
    have hy1 : y.1 ∈ Subgroup.center (ComplexGL N) := Subgroup.mem_center_iff.mpr fun g =>
      congrArg Prod.fst (Subgroup.mem_center_iff.mp hy (g, 1))
    obtain ⟨c, hc⟩ := exists_scalar hy1
    have hswap : y.swap = y := by simpa [hw₀] using hfix w₀
    have h21 : y.2 = y.1 := congrArg Prod.fst hswap
    refine ⟨c, ?_⟩
    change (e (sc c, sc c)).val = (e y).val
    congr 2
    exact Prod.ext hc (hc.trans h21.symm)
  · rintro ⟨c, rfl⟩
    refine mem_fixedG_of_central e _ hL (y := (sc c, sc c)) ?_ (fun w => ?_)
    · refine Subgroup.mem_center_iff.mpr fun g => Prod.ext ?_ ?_
      · exact (Matrix.GeneralLinearGroup.scalar_commute c g.1).symm
      · exact (Matrix.GeneralLinearGroup.scalar_commute c g.2).symm
    · split_ifs <;> rfl
  · change L.twist * (e (sc c, sc c)).val * L.twist⁻¹ = (e (sc c⁻¹, sc c⁻¹)).val
    rw [hT]
    simp only [sc, theta_scalar]

/-- Even orthogonal dual: the fixed centre is finite by `evenFixedCentre`. -/
theorem evenOrthogonalKappa : EvenOrthogonalKappa.{u} := by
  intro W _ L m η hη e hL
  obtain ⟨h2, -⟩ := evenFixedCentre.{u} W m η hη
  have hZ : {y : EvenOrthogonal.dual m |
      y ∈ Subgroup.center (EvenOrthogonal.dual m) ∧ ∀ w, EvenOrthogonal.twist m η w y = y}.Finite := by
    have : Finite {y : EvenOrthogonal.dual m |
        y ∈ Subgroup.center (EvenOrthogonal.dual m) ∧ ∀ w, EvenOrthogonal.twist m η w y = y} :=
      Nat.finite_of_card_ne_zero (by rw [h2]; norm_num)
    exact Set.toFinite _
  have := finite_fixedG e _ hL hZ
  exact kappa_of_finite L

/-- Unitary dual: the fixed centre lies in `{I, -I}`. -/
theorem unitaryKappa : UnitaryKappa.{u} := by
  intro W _ L N hN H i e hL
  obtain ⟨w₀, hw₀⟩ := exists_not_mem i
  have haction : UnitaryExtension.action H i N w₀ = UnitaryExtension.theta N := by
    simp [UnitaryExtension.action, hw₀]
  have hZ : {y : ComplexGL N |
      y ∈ Subgroup.center (ComplexGL N) ∧ ∀ w, UnitaryExtension.action H i N w y = y}.Finite := by
    refine (Set.toFinite {Matrix.GeneralLinearGroup.scalar (Fin N) (1 : ℂˣ),
      Matrix.GeneralLinearGroup.scalar (Fin N) (-1 : ℂˣ)}).subset ?_
    rintro y ⟨hy, hfix⟩
    obtain ⟨c, rfl⟩ := exists_scalar hy
    have h := hfix w₀
    rw [haction, theta_scalar] at h
    rcases eq_one_or_eq_neg_one (scalar_injective hN h) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have := finite_fixedG e _ hL hZ
  exact kappa_of_finite L

/-- The orders of κ and its component group in the four classical cases. -/
theorem kappaOrders : KappaOrdersStatement.{u} :=
  ⟨splitGLKappa, quadraticGLKappa, evenOrthogonalKappa, unitaryKappa⟩

end Langlands.Stabilization.Global
