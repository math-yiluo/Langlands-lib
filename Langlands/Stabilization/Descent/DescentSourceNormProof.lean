import Langlands.Stabilization.Descent.DescentSourceNorm
import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsSystems
import Langlands.Stabilization.TwistedElliptic.EndoscopicSpaceReduction
import Langlands.Stabilization.TwistedElliptic.PairTateCoroot
import Langlands.Stabilization.TwistedElliptic.CentralRootKernel
import Langlands.Stabilization.TwistedElliptic.WeylComparisonPoints
import Langlands.GroupScheme.Torus.EquivariantCharacterValueDescent
import Langlands.Representation.CommutatorTwistModel
import Mathlib.Data.Nat.Periodic
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! # The source norm criterion in geometric torus coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme TwistedElliptic GaloisH1 PrenormParameters GeometricRoot

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SourceNorm

open Function in
/-- Multiply along a path to a chosen representative of each cycle. The product
is independent of the number of complete circuits on the way there. -/
private theorem cycle_quotient {J M : Type*} [Finite J] [CommGroup M]
    (p : Equiv.Perm J) (a : J → M) (hp : ∀ i, 0 < minimalPeriod p i)
    (ha : ∀ i, ∏ k ∈ Finset.range (minimalPeriod p i), a (p^[k] i) = 1) :
    ∃ b : J → M, ∀ i, a i = b i / b (p i) := by
  let q := Quotient.mk (Equiv.Perm.SameCycle.setoid p)
  have reach (i : J) : ∃ n : ℕ, p^[n] i = (q i).out := by
    have h : p.SameCycle i (q i).out := Quotient.exact (Quotient.out_eq (q i)).symm
    exact h.exists_nat_pow_eq
  choose n hn using reach
  let path (i : J) (m : ℕ) := ∏ k ∈ Finset.range m, a (p^[k] i)
  refine ⟨fun i => path i (n i), fun i => ?_⟩
  have periodic : Periodic (path i) (minimalPeriod p i) := by
    intro m
    unfold path
    rw [add_comm m, Finset.prod_range_add, ha, one_mul]
    exact Finset.prod_congr rfl fun k _ => by
      rw [add_comm _ k, iterate_add_apply, iterate_minimalPeriod]
  have hq : q i = q (p i) := Quotient.sound
    (show p.SameCycle i (p i) from Equiv.Perm.sameCycle_apply_right.mpr .rfl)
  have he : n i % minimalPeriod p i = (n (p i) + 1) % minimalPeriod p i := by
    apply (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (Nat.mod_lt _ (hp i)) (Nat.mod_lt _ (hp i))).mp
    rw [iterate_mod_minimalPeriod_eq, iterate_mod_minimalPeriod_eq, iterate_succ_apply, hn, hn, hq]
  have hpath : path i (n i) = path i (n (p i) + 1) := by
    rw [← periodic.map_mod_nat (n i), he, periodic.map_mod_nat]
  change a i = path i (n i) / path (p i) (n (p i))
  rw [hpath, eq_div_iff_mul_eq'']
  simp only [path, Finset.prod_range_succ', iterate_succ_apply, iterate_zero_apply]

variable {F : Type} [Field F] {L : QuasiSplitChart F} {T : EndoscopicTorus L}

local notation "K" => AlgebraicClosure F

/-- Independent characters may be assigned arbitrary values over the algebraic closure. -/
private theorem prescribe {J : Type} (r : J → Ch T.R.T) (hr : LinearIndependent ℤ r)
    (c : J → Kˣ) : ∃ w : T.Points, ∀ i, value (r i) w = c i := by
  let B := Module.Basis.span hr
  let f := B.constr ℤ (fun i => Additive.ofMul (c i))
  let : DivisibleBy (Additive Kˣ) ℤ := CommutatorTwistModel.divisibleBy_additive_units
  obtain ⟨v, hv⟩ := (Module.Baer.of_divisible (Additive Kˣ)).extension_property_addMonoidHom
    (Submodule.span ℤ (Set.range r)).subtype.toAddMonoidHom Subtype.val_injective f.toAddMonoidHom
  have hs : IsSplitTorus (geometric T.R.T).toGrp :=
    toriAreSplit_of_isSepClosed K _ T.R.maxT.1.baseChange
  obtain ⟨w, hw⟩ := EquivariantCharacterValueDescent.exists_characterValue_eq
    (k := F) (L := K) (T := T.R.T) hs v
  refine ⟨Lie.affineBaseChangeEquiv F K T.R.T.toGrp K w, fun i => ?_⟩
  rw [value, MulEquiv.symm_apply_apply, hw]
  have hi : v (B i).val = f (B i) := DFunLike.congr_fun hv (B i)
  rw [show (B i).val = r i from Module.Basis.coe_span_apply hr i,
    show f (B i) = Additive.ofMul (c i) from B.constr_basis ℤ _ i] at hi
  exact congrArg Additive.toMul hi

private theorem inverse_twist (T : EndoscopicTorus L) :
    ⇑(onPoints T.twistT.inv) = ⇑T.twist.symm := by
  funext x
  exact (InnerFormTransport.geomAut_apply T.twistT.symm x).symm

private theorem norm_product (t : T.Points) (a : T.OrbitRoot) :
    value a.normRoot (T.conorm t) = ∏ j ∈ Finset.range a.toRoot.period,
      value a.α ((⇑T.twist.symm)^[j] t) := by
  have hn : geomTorusMap T.norm ≫ a.normRoot = a.toRoot.rootSum := a.norms.1
  rw [EndoscopicTorus.conorm, ← value_comp, hn, EndoscopicTorus.Root.rootSum, value_sum_range]
  exact Finset.prod_congr rfl fun j _ => by rw [value_iterate, inverse_twist]

/-- Read the same orbit sum in the finite root datum. -/
private theorem norm_cycle [CharZero F] (g : T.Geom) (t : T.Points) (i : g.J) :
    value (g.orbitOf i).normRoot (T.conorm t) =
      ∏ k ∈ Finset.range (Function.minimalPeriod g.σ i), value (g.P.root ((⇑g.σ)^[k] i)) t := by
  change value (g.normsOf i).1 (onPoints T.norm t) = _
  rw [← value_comp, g.norm_normsOf, RootOrbit.Twist.N, value_sum_range]
  simp only [Equiv.Perm.iterate_eq_pow]
  rfl

private theorem root_quotient [CharZero F] (g : T.Geom) (t : T.Points)
    (h : ∀ a : T.OrbitRoot, value a.normRoot (T.conorm t) = 1) :
    ∃ b : g.J → Kˣ, ∀ i, value (g.P.root i) t = b i / b (g.σ i) := by
  apply cycle_quotient g.σ (fun i => value (g.P.root i) t) g.twist.per_pos
  intro i
  exact (norm_cycle g t i).symm.trans (h (g.orbitOf i))

private theorem central_of_simple (g : T.Geom) (B : g.P.Base) (z : T.Points)
    (hz : ∀ i ∈ B.support, value (g.P.root i) z = 1) : IsCentralPoint (T.incl z) := by
  let e := (evAdd z).toIntLinearMap
  have hspan : Submodule.span ℤ (g.P.root '' (B.support : Set g.J)) ≤ LinearMap.ker e := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    apply LinearMap.mem_ker.mpr
    exact congrArg Additive.ofMul (hz i hi)
  apply (centralRootKernel L.quasiSplit.isConnectedReductive T.R.t T.R.maxT z).mpr
  rw [g.pairs_eq]
  rintro _ ⟨i, rfl⟩
  exact congrArg Additive.toMul (LinearMap.mem_ker.mp (hspan (B.root_mem_span_int i)))

/-- Match the simple root values of `t` with those of a twisted difference. -/
private theorem match_simple [CharZero F] (g : T.Geom) (t : T.Points)
    (h : ∀ a : T.OrbitRoot, value a.normRoot (T.conorm t) = 1) :
    ∃ y : T.Points, IsCentralPoint (T.incl (t / (y / T.twist y))) := by
  classical
  have := g.reduced
  let B := g.twist.signBase
  obtain ⟨b, hb⟩ := root_quotient g t h
  obtain ⟨w, hw⟩ := prescribe (T := T) (fun i : B.support => g.P.root i)
    B.linearIndepOn_root (fun i => b i)
  let y := (T.twist.symm w)⁻¹
  have hy : y / T.twist y = w / T.twist.symm w := by
    simp [y, div_eq_mul_inv, mul_comm]
  refine ⟨y, central_of_simple g B _ ?_⟩
  intro i hi
  have hw' : value (g.P.root i) (T.twist.symm w) = b (g.σ i) := by
    have he : value (g.P.root (g.σ i)) w = b (g.σ i) :=
      hw ⟨g.σ i, g.twist.signBase_stable i hi⟩
    rw [g.root_σ, value_comp] at he
    exact (congrArg (value (g.P.root i)) (congrFun (inverse_twist T) w).symm).trans he
  rw [hy, ev_div, ev_div, hb, hw', show value (g.P.root i) w = b i from hw ⟨i, hi⟩,
    div_self']

private theorem mem_centre (A : MW.Frame L) (z : A.T.Points) :
    z ∈ centre A ↔ IsCentralPoint (A.T.incl z) := by
  change A.T.incl z ∈ Subgroup.center (Geom L.group) ↔ _
  rw [Subgroup.mem_center_iff]
  exact ⟨fun h => InnerFormCochain.isCentralPoint_of_commute L.quasiSplit.isConnectedReductive
    (fun g => (h g).symm), fun h g => (InnerFormTransport.commute_of_isCentralPoint h g).eq.symm⟩

private theorem central_norm [CharZero F] {z : T.Points} (hz : IsCentralPoint (T.incl z))
    (a : T.OrbitRoot) : value a.normRoot (T.conorm z) = 1 := by
  obtain ⟨g⟩ := T.nonempty_geom
  have hc := (centralRootKernel L.quasiSplit.isConnectedReductive T.R.t T.R.maxT z).mp hz
  rw [g.pairs_eq] at hc
  have hr (i : g.J) : value (g.P.root i) z = 1 := by
    have hi := hc (g.P.root i, g.P.coroot i) ⟨i, rfl⟩
    exact hi
  rw [← g.orbitOf_idx a, norm_cycle]
  exact Finset.prod_eq_one fun _ _ => hr _

end SourceNorm

open SourceNorm in
/-- The simultaneous kernel of the one-period root norms on the geometric source torus. -/
theorem descentSourceNorm : DescentSourceNormStatement := by
  intro F _ _ L A t
  refine ⟨norm_product t, ?_, ?_⟩
  · intro h
    obtain ⟨g⟩ := A.T.nonempty_geom
    obtain ⟨y, hy⟩ := match_simple g t h
    exact ⟨⟨_, (mem_centre A _).mpr hy⟩, y, (div_mul_cancel _ _).symm⟩
  · rintro ⟨z, y, rfl⟩ a
    rw [map_mul, map_div, A.T.conorm_twist A.geometric, div_self', mul_one]
    exact central_norm ((mem_centre A _).mp z.property) a

end Langlands.Stabilization.Descent
