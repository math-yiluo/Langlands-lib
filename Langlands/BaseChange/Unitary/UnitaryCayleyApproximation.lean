import Langlands.Algebra.CentralSimple.LandherrNormOneUnit
import Langlands.BaseChange.FiniteAlgebraUnits
import Langlands.Global.GlobalCompletionWeakApproximation
import Langlands.Shimura.Unitary.SimilitudeScalarProduct
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Flat.Basic

/-! # Finite weak approximation in the multiplier-one unitary group -/

noncomputable section

open _root_.Algebra Langlands.Global Langlands.Shimura
open Langlands.CentralSimple.Landherr Langlands.GroupScheme.SU3Root
open scoped TensorProduct IsMulCommutative
open Topology

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

/-- In a finite algebra, only finitely many values of a central field coordinate can
make a given element singular after addition. -/
private theorem finite_bad_central_translate {F E D : Type} [Field F] [Field E] [Ring D]
    [Algebra F D] [Module.Finite F D] (j : E →+* D)
    (hj : ∀ (a : E) (x : D), Commute (j a) x) (x : D) :
    {a : E | ¬ IsUnit (x + j a)}.Finite := by
  classical
  let S := Algebra.adjoin F (insert x (Set.range j))
  let : IsMulCommutative S := Algebra.isMulCommutative_adjoin F (by
    intro a ha b hb hab
    rcases Set.mem_insert_iff.mp ha with rfl | ⟨a, rfl⟩
    · rcases Set.mem_insert_iff.mp hb with rfl | ⟨b, rfl⟩
      · exact (hab rfl).elim
      · exact (hj b _).symm
    · exact hj a b)
  let : CommRing S := inferInstance
  let : IsArtinianRing S := IsArtinianRing.of_finite F S
  let y : S := ⟨x, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let i : E →+* S := j.codRestrict S.toSubring (fun a =>
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_range_self a)))
  have finiteBad (M : MaximalSpectrum S) : {a : E | y + i a ∈ M.asIdeal}.Finite := by
    let q := Ideal.Quotient.mk M.asIdeal
    have hinj : Function.Injective (q.comp i) := (q.comp i).injective
    apply Set.Subsingleton.finite
    intro a ha b hb
    apply hinj
    have ha' : q (y + i a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    have hb' : q (y + i b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
    rw [map_add] at ha' hb'
    exact add_left_cancel (ha'.trans hb'.symm)
  apply (Set.finite_iUnion finiteBad).subset
  intro a ha
  have h : ¬ IsUnit (y + i a) := fun hu => ha (hu.map S.val.toMonoidHom)
  obtain ⟨M, hM, hm⟩ := exists_max_ideal_of_mem_nonunits h
  exact Set.mem_iUnion.mpr ⟨⟨M, hM⟩, hm⟩

section Cayley

variable {F D : Type} [Field F] [CharZero F] [Ring D] [Algebra F D]
  (s : AlgebraInvolution F D)

/-- The symmetric part of the denominator is one. -/
private def cayleyDenominator (x : D) : D := 1 + (x - s x)

omit [CharZero F] in
private theorem cayleyDenominator_involution (x : D) :
    s (cayleyDenominator s x) = 2 - cayleyDenominator s x := by
  change s (1 + (x - s x)) = _
  rw [s.apply_add, s.apply_one, show s (x - s x) = s x - x by
    rw [map_sub, show s.linear (s x) = x from s.apply_apply x]]
  rw [cayleyDenominator, ← one_add_one_eq_two]
  abel

private def cayleyPoint (x : D) (hx : IsUnit (cayleyDenominator s x)) : s.similitudes := by
  let a := hx.unit
  let u := s.units a * a⁻¹
  have hc : Commute a (s.units a) := by
    apply Units.ext
    change (a : D) * s a = s a * a
    rw [show (a : D) = cayleyDenominator s x from hx.unit_spec,
      cayleyDenominator_involution]
    noncomm_ring
  refine s.unitaryInclusion ⟨u, (s.mem_unitary_iff u).mpr ?_⟩
  have h : u * s.units u = 1 := by
    change (s.units a * a⁻¹) * s.units (s.units a * a⁻¹) = 1
    rw [s.units_mul, s.units_inv, s.units_units]
    calc
      _ = s.units a * (a⁻¹ * (s.units a)⁻¹) * a := by group
      _ = s.units a * ((s.units a)⁻¹ * a⁻¹) * a := by rw [hc.inv_inv.eq]
      _ = 1 := by group
  exact congrArg Units.val h

private theorem exists_cayleyPoint (g : s.unitary) (hg : IsUnit ((g.val : D) + 1)) :
    ∃ (x : D) (hx : IsUnit (cayleyDenominator s x)),
      cayleyPoint s x hx = s.unitaryInclusion g := by
  let a := hg.unit
  have ha : (a : D) = (g.val : D) + 1 := hg.unit_spec
  have hg1 : s.units g.val = g.val⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    have h := (s.mem_unitary_iff g.val).mp g.2
    exact Units.ext h
  have hs : s.units a = g.val⁻¹ * a := by
    apply Units.ext
    change s (a : D) = (↑(g.val⁻¹) : D) * a
    rw [ha, s.apply_add, s.apply_one, show s (g.val : D) = (↑(g.val⁻¹) : D) from
      congrArg Units.val hg1, mul_add, Units.inv_mul, mul_one, add_comm]
  let v := AlgebraInvolution.scalarUnits (A := D) (Units.mk0 (2 : F) two_ne_zero) * a⁻¹
  have hcomm : Commute a g.val := by
    apply Units.ext
    change (a : D) * (g.val : D) = (g.val : D) * a
    rw [ha]
    noncomm_ring
  have hs' : s.units v = g.val * v := by
    change s.units (AlgebraInvolution.scalarUnits (A := D) (Units.mk0 (2 : F) two_ne_zero) * a⁻¹) = _
    rw [s.units_mul, s.units_inv, hs, mul_inv_rev, inv_inv]
    have hn : s.units (AlgebraInvolution.scalarUnits (A := D) (Units.mk0 (2 : F) two_ne_zero)) =
        AlgebraInvolution.scalarUnits (A := D) (Units.mk0 (2 : F) two_ne_zero) := by
      apply Units.ext
      exact s.apply_algebraMap _
    rw [hn]
    let t := AlgebraInvolution.scalarUnits (A := D) (Units.mk0 (2 : F) two_ne_zero)
    change (a⁻¹ * g.val) * t = g.val * (t * a⁻¹)
    rw [hcomm.inv_left.eq, mul_assoc, (AlgebraInvolution.scalarUnits_commute _ a⁻¹).eq.symm]
  have hv : (v : D) + s (v : D) = 2 := by
    change (v : D) + ((s.units v : Dˣ) : D) = 2
    rw [hs']
    change (v : D) + (g.val : D) * (v : D) = 2
    rw [← one_add_mul]
    have he : (1 + (g.val : D)) = (a : D) := by rw [ha, add_comm]
    rw [he]
    change (a : D) * (algebraMap F D 2 * (↑a⁻¹ : D)) = 2
    rw [← mul_assoc, ← Algebra.commutes (2 : F) (a : D), mul_assoc, Units.mul_inv, mul_one,
      map_ofNat]
  let x := (1 / 2 : F) • (v : D)
  have hx : cayleyDenominator s x = (v : D) := by
    change 1 + ((1 / 2 : F) • (v : D) - s ((1 / 2 : F) • (v : D))) = _
    rw [s.apply_smul, ← smul_sub, show s (v : D) = 2 - (v : D) from eq_sub_of_add_eq' hv]
    rw [Algebra.smul_def]
    have h2 : algebraMap F D (1 / 2) * (2 : D) = 1 := by
      rw [← map_ofNat (algebraMap F D) 2, ← map_mul, one_div_mul_cancel two_ne_zero, map_one]
    rw [show (v : D) - (2 - v) = 2 * (v : D) - 2 by noncomm_ring,
      mul_sub, ← mul_assoc, h2, one_mul]
    noncomm_ring
  have hunit : IsUnit (cayleyDenominator s x) := hx.symm ▸ v.isUnit
  have hval : hunit.unit = v := Units.ext (hunit.unit_spec.trans hx)
  refine ⟨x, hunit, Subtype.ext (Prod.ext ?_ rfl)⟩
  change s.units hunit.unit * hunit.unit⁻¹ = g.val
  rw [hval, hs', mul_assoc, mul_inv_cancel, mul_one]

end Cayley

section Coordinates

variable {k : Type} [Field k] [NumberField k] (S : Finset (FinitePlace k))

/-- Weak approximation in any finite tuple of coordinates at the selected finite places. -/
theorem exists_finiteCoordinates_mem_open {ι : Type} (U : ∀ v : S, Set (ι → FiniteCompletion k v.val))
    (hU : ∀ v, IsOpen (U v)) (hn : ∀ v, (U v).Nonempty) :
    ∃ a : ι → k, ∀ v : S, (fun i => algebraMap k (FiniteCompletion k v.val) (a i)) ∈ U v := by
  have hd : DenseRange (fun a : k => fun v : S => algebraMap k (FiniteCompletion k v.val) a) :=
    Prod.snd_surjective.denseRange.comp (denseRange_numberFieldFiniteCompletionDiagonal k S)
      continuous_snd
  let transpose (x : ι → ∀ v : S, FiniteCompletion k v.val) := fun v i => x i v
  have ht : Function.Surjective transpose := fun x => ⟨fun i v => x v i, rfl⟩
  have hc : Continuous transpose :=
    continuous_pi fun v => continuous_pi fun i => (continuous_apply v).comp (continuous_apply i)
  obtain ⟨a, ha⟩ := (ht.denseRange.comp (DenseRange.piMap fun _ : ι => hd) hc).exists_mem_open
    (isOpen_set_pi Set.finite_univ fun v _ => hU v) (Set.univ_pi_nonempty_iff.mpr hn)
  exact ⟨a, fun v => ha v (Set.mem_univ _)⟩

end Coordinates

section CayleyTopology

variable {k A L : Type} [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
    [Field L] [Algebra k L] [TopologicalSpace L] [IsTopologicalDivisionRing L] [T1Space L]
    (s : AlgebraInvolution k A)

local notation "D" => L ⊗[k] A
local notation "τ" => s.baseChange L
local instance : TopologicalSpace D := moduleTopology L D
local instance : IsModuleTopology L D := ⟨rfl⟩
local instance : IsTopologicalRing D := IsModuleTopology.isTopologicalRing L D

omit [T1Space L] in
private theorem continuous_cayleyDenominator : Continuous (cayleyDenominator τ) :=
  continuous_const.add (continuous_id.sub (IsModuleTopology.continuous_of_linearMap (τ).linear))

private theorem isOpen_cayleyDenominator : IsOpen {x : D | IsUnit (cayleyDenominator τ x)} :=
  (finiteAlgebra_isOpenEmbedding_unitsVal (F := L) (A := D)).isOpen_range.preimage
    (continuous_cayleyDenominator s)

private theorem continuous_cayleyPoint :
    Continuous (fun x : {x : D // IsUnit (cayleyDenominator τ x)} =>
      (cayleyPoint τ x.val x.property : s.Points L)) := by
  let u := fun x : {x : D // IsUnit (cayleyDenominator τ x)} => x.property.unit
  have hu : Continuous u := by
    apply (finiteAlgebra_isOpenEmbedding_unitsVal (F := L) (A := D)).isEmbedding.continuous_iff.mpr
    exact ((continuous_cayleyDenominator s).comp continuous_subtype_val).congr
      (fun x => x.property.unit_spec.symm)
  have hτ : Continuous (τ : D → D) := IsModuleTopology.continuous_of_linearMap (τ).linear
  have ht : Continuous (τ).units := Units.continuous_iff.mpr
    ⟨hτ.comp Units.continuous_val, hτ.comp Units.continuous_coe_inv⟩
  have hpair : Continuous (fun x => ((τ).units (u x) * (u x)⁻¹, (1 : Lˣ))) :=
    ((ht.comp hu).mul hu.inv).prodMk continuous_const
  change Continuous (fun x : {x : D // IsUnit (cayleyDenominator τ x)} => cayleyPoint τ x.val x.property)
  refine (hpair.subtype_mk ?_).congr (fun _ => rfl)
  exact fun x => (cayleyPoint τ x.val x.property).property

private def translateCayley (l : s.Points L) (x : D)
    (hx : IsUnit (cayleyDenominator τ x)) : s.Points L :=
  let c : s.Points L := cayleyPoint τ x hx
  l * c

private def cayleyCoordinates {d : ℕ} (b : Module.Basis (Fin d) k A) (l : s.Points L)
    (U : Set (s.Points L)) : Set (Fin d → L) :=
  {a | ∃ hx : IsUnit (cayleyDenominator τ ((b.baseChange L).equivFun.symm a)),
    translateCayley s l _ hx ∈ U}

private theorem isOpen_cayleyCoordinates {d : ℕ} (b : Module.Basis (Fin d) k A) (l : s.Points L)
    {U : Set (s.Points L)} (hU : IsOpen U) : IsOpen (cayleyCoordinates s b l U) := by
  let dom := {x : D | IsUnit (cayleyDenominator τ x)}
  let c (x : dom) : s.Points L := cayleyPoint τ x.val x.property
  let W : Set dom := (fun x => l * c x) ⁻¹' U
  have hw : IsOpen W := hU.preimage (continuous_const.mul (continuous_cayleyPoint s))
  have he := (isOpen_cayleyDenominator (L := L) s).isOpenEmbedding_subtypeVal.isOpenMap W hw
  have hlin : Continuous ((b.baseChange L).equivFun.symm : (Fin d → L) → D) :=
    IsModuleTopology.continuous_of_linearMap ((b.baseChange L).equivFun.symm.toLinearMap)
  convert he.preimage hlin using 1
  ext a
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨⟨_, hx⟩, h, rfl⟩
  · rintro ⟨⟨x, hx⟩, hxU, hxa⟩
    change x = (b.baseChange L).equivFun.symm a at hxa
    subst x
    exact ⟨hx, hxU⟩

end CayleyTopology

section DiagonalCayley

variable {k A L : Type} [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
    [Field L] [Algebra k L] (s : AlgebraInvolution k A)

local notation "D" => L ⊗[k] A
local notation "j" => (Algebra.TensorProduct.includeRight : A →ₐ[k] D)

omit [Module.Finite k A] in
private theorem cayleyDenominator_diagonal (x : A) :
    cayleyDenominator (s.baseChange L) (j x) = j (cayleyDenominator s x) := by
  simp [cayleyDenominator, ← map_one (j), TensorProduct.tmul_add, TensorProduct.tmul_sub]

omit [Module.Finite k A] in
private theorem diagonalPoints_cayleyPoint (x : A) (hx : IsUnit (cayleyDenominator s x))
    (hL : IsUnit (cayleyDenominator (s.baseChange L) (j x))) :
    s.diagonalPoints L (cayleyPoint s x hx) = cayleyPoint (s.baseChange L) (j x) hL := by
  have he : Units.map (j).toMonoidHom hx.unit = hL.unit := by
    apply Units.ext
    change j hx.unit.val = hL.unit.val
    rw [hx.unit_spec, hL.unit_spec, cayleyDenominator_diagonal]
  apply Subtype.ext
  apply Prod.ext
  · change Units.map (j).toMonoidHom (s.units hx.unit * hx.unit⁻¹) =
      (s.baseChange L).units hL.unit * hL.unit⁻¹
    have hs : Units.map (j).toMonoidHom (s.units hx.unit) =
        (s.baseChange L).units (Units.map (j).toMonoidHom hx.unit) := by
      apply Units.ext
      exact (s.baseChange_tmul L (1 : L) hx.unit.val).symm
    rw [map_mul, map_inv, hs, he]
  · exact map_one (Units.map (algebraMap k L).toMonoidHom)

private theorem isUnit_of_includeRight {a : A} (ha : IsUnit (j a)) : IsUnit a := by
  let : IsArtinianRing A := IsArtinianRing.of_finite k A
  apply isUnit_iff_exists_inv.mpr
  have hi : Function.Injective (Algebra.lmul k A a) := by
    intro x y heq
    apply Algebra.TensorProduct.includeRight_injective (algebraMap k L).injective
    change a * x = a * y at heq
    apply ha.mul_right_injective
    simpa only [← map_mul] using congrArg j heq
  exact LinearMap.surjective_of_injective hi 1

end DiagonalCayley

section Approximation

variable {k P A : Type} [Field k] [NumberField k] [Field P] [Algebra k P]
    [IsQuadraticExtension k P] [Algebra.IsSeparable k P]
    [Ring A] [Algebra k A] [Algebra P A] [IsScalarTower k P A]
    (s : AlgebraInvolution k A)
    (hs : ∀ a : P, s (algebraMap P A a) = algebraMap P A (conjugation k P a))

omit [NumberField k] [Algebra k P] [IsQuadraticExtension k P] [Algebra.IsSeparable k P]
  [IsScalarTower k P A] in
private theorem central_tmul_commute (L : Type) [Field L] [Algebra k L] (p : P) (y : L ⊗[k] A) :
    Commute ((1 : L) ⊗ₜ[k] algebraMap P A p) y := by
  induction y using TensorProduct.inductionOn with
  | tmul t a =>
    change ((1 : L) ⊗ₜ[k] algebraMap P A p) * (t ⊗ₜ[k] a) = (t ⊗ₜ[k] a) * (1 ⊗ₜ[k] algebraMap P A p)
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Algebra.commutes]
  | add y z hy hz => exact hy.add_right hz

private def centralNormOneSimilitude {p : P} (hp : p * conjugation k P p = 1) : s.similitudes := by
  have h : p ≠ 0 := by
    intro he
    rw [he, zero_mul] at hp
    exact zero_ne_one hp
  let u := Units.map (algebraMap P A).toMonoidHom (Units.mk0 p h)
  refine s.unitaryInclusion ⟨u, (s.mem_unitary_iff u).mpr ?_⟩
  change algebraMap P A p * s (algebraMap P A p) = 1
  rw [hs, ← map_mul, hp, map_one]

omit [IsScalarTower k P A] in
include hs in
/-- A single rational multiplier-one point meets simultaneous open conditions around
prescribed local multiplier-one points. -/
theorem exists_unitarySimilitude_mem_open {d : ℕ} (b : Module.Basis (Fin d) k A)
    (S : Finset (FinitePlace k)) (U : ∀ v : S, Set (s.Points (FiniteCompletion k v.val)))
    (hU : ∀ v, IsOpen (U v)) (q : ∀ v : S, (s.baseChange (FiniteCompletion k v.val)).unitary)
    (hq : ∀ v, (s.baseChange (FiniteCompletion k v.val)).unitaryInclusion (q v) ∈ U v) :
    ∃ g : s.similitudes, s.multiplier g = 1 ∧
      ∀ v : S, s.diagonalPoints (FiniteCompletion k v.val) g ∈ U v := by
  classical
  by_cases hS : S.Nonempty
  · let K (v : S) := FiniteCompletion k v.val
    let : Module.Finite k A := Module.Finite.of_basis b
    let j (v : S) : P →+* K v ⊗[k] A :=
      (Algebra.TensorProduct.includeRight : A →ₐ[k] K v ⊗[k] A).toRingHom.comp (algebraMap P A)
    let bad (v : S) := {a : P | ¬ IsUnit ((q v).val.val + j v a)}
    have hb (v : S) : (bad v).Finite :=
      finite_bad_central_translate (F := K v) (j v) (central_tmul_commute (k := k) (A := A) (K v)) _
    obtain ⟨p, ⟨n, rfl⟩, hbad⟩ :=
      (Set.infinite_range_of_injective (normOneSeq_injective k P)).exists_notMem_finset
        (Set.finite_iUnion hb).toFinset
    let w := normOneSeq k P n
    let h := centralNormOneSimilitude s hs (normOneSeq_mul_conj k P n)
    let hloc (v : S) := s.diagonalPoints (K v) h
    have hu (v : S) : AlgebraInvolution.Points.multiplier s (K v) (hloc v) = 1 := by
      rw [AlgebraInvolution.diagonalPoints_multiplier]
      change (Units.map (algebraMap k (K v)).toMonoidHom) 1 = 1
      exact map_one _
    let qloc (v : S) : s.Points (K v) := (s.baseChange (K v)).unitaryInclusion (q v)
    let q' (v : S) : s.Points (K v) := (hloc v)⁻¹ * qloc v
    have hq' (v : S) : q' v ∈ (s.baseChange (K v)).multiplier.ker := by
      change AlgebraInvolution.Points.multiplier s (K v) (q' v) = 1
      dsimp only [q']
      rw [map_mul, map_inv, hu]
      exact inv_mul_cancel (1 : (K v)ˣ)
    let u (v : S) := (s.baseChange (K v)).unitaryEquivKernel.symm ⟨q' v, hq' v⟩
    let uloc (v : S) : s.Points (K v) := (s.baseChange (K v)).unitaryInclusion (u v)
    have he (v : S) : uloc v = q' v :=
      congrArg Subtype.val ((s.baseChange (K v)).unitaryEquivKernel.apply_symm_apply ⟨q' v, hq' v⟩)
    have hchart (v : S) : IsUnit ((u v).val.val + 1) := by
      have hw : w ∉ bad v := fun hm => hbad ((Set.finite_iUnion hb).mem_toFinset.mpr
        (Set.mem_iUnion.mpr ⟨v, hm⟩))
      have hw' : IsUnit ((q v).val.val + j v w) := not_not.mp hw
      have hx := congrArg (fun x : s.Points (K v) => x.val.1.val) (he v)
      change (u v).val.val = (↑((hloc v).val.1⁻¹) : K v ⊗[k] A) * (q v).val.val at hx
      have hh : (hloc v).val.1.val = j v w := rfl
      rw [← hh] at hw'
      rw [hx]
      have eq : ((↑((hloc v).val.1⁻¹) : K v ⊗[k] A) * (q v).val.val + 1) =
          ((↑((hloc v).val.1⁻¹) : K v ⊗[k] A) * ((q v).val.val + (hloc v).val.1.val)) := by
        rw [mul_add, Units.inv_mul]
      rw [eq]
      exact ((hloc v).val.1⁻¹).isUnit.mul hw'
    have chart (v : S) := by
      let : CharZero (K v) := charZero_of_injective_algebraMap (algebraMap k (K v)).injective
      exact exists_cayleyPoint (s.baseChange (K v)) (u v) (hchart v)
    choose x hx hxq using chart
    let W (v : S) := cayleyCoordinates s b (hloc v) (U v)
    have hxW (v : S) : (W v).Nonempty := by
      let a := (b.baseChange (K v)).equivFun (x v)
      have ha : (b.baseChange (K v)).equivFun.symm a = x v :=
        (b.baseChange (K v)).equivFun.symm_apply_apply _
      refine ⟨a, ?_⟩
      change ∃ hDen : IsUnit (cayleyDenominator (s.baseChange (K v)) ((b.baseChange (K v)).equivFun.symm a)),
        translateCayley s (hloc v) _ hDen ∈ U v
      rw [ha]
      refine ⟨hx v, ?_⟩
      have hc : (cayleyPoint (s.baseChange (K v)) (x v) (hx v) : s.Points (K v)) = uloc v := hxq v
      unfold translateCayley
      rw [hc, he]
      change hloc v * ((hloc v)⁻¹ * qloc v) ∈ U v
      rw [← mul_assoc, mul_inv_cancel, one_mul]
      exact hq v
    obtain ⟨a, ha⟩ := exists_finiteCoordinates_mem_open S W
      (fun v => isOpen_cayleyCoordinates s b (hloc v) (hU v)) hxW
    let y := b.equivFun.symm a
    have hy' (v : S) : ∃ hy : IsUnit (cayleyDenominator (s.baseChange (K v)) ((1 : K v) ⊗ₜ[k] y)),
        translateCayley s (hloc v) _ hy ∈ U v := by
      have heq : (b.baseChange (K v)).equivFun ((1 : K v) ⊗ₜ[k] y) =
          fun i => algebraMap k (K v) (a i) := by
        funext i
        change (b.baseChange (K v)).repr ((1 : K v) ⊗ₜ[k] y) i = _
        rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
        exact congrArg (algebraMap k (K v)) (congrFun (b.equivFun.apply_symm_apply a) i)
      have hv := ha v
      rw [← heq] at hv
      change ∃ hy : IsUnit (cayleyDenominator (s.baseChange (K v))
          ((b.baseChange (K v)).equivFun.symm ((b.baseChange (K v)).equivFun ((1 : K v) ⊗ₜ[k] y)))),
        translateCayley s (hloc v) _ hy ∈ U v at hv
      simpa only [LinearEquiv.symm_apply_apply] using hv
    obtain ⟨v, hv⟩ := hS
    have hyu : IsUnit (cayleyDenominator s y) := by
      apply isUnit_of_includeRight (k := k) (L := K ⟨v, hv⟩)
      rw [← cayleyDenominator_diagonal]
      exact (hy' ⟨v, hv⟩).choose
    refine ⟨h * cayleyPoint s y hyu, ?_, fun v => ?_⟩
    · rw [map_mul]
      exact one_mul 1
    · obtain ⟨hyv, hyvU⟩ := hy' v
      rw [map_mul, diagonalPoints_cayleyPoint s y hyu hyv]
      exact hyvU
  · exact ⟨1, map_one _, fun v => (hS ⟨v.val, v.property⟩).elim⟩

end Approximation

end Langlands.BaseChange.Unitary
