import Langlands.Ngo.Counting.SchemeCocycle
import Langlands.Ngo.Counting.GeometricStabilizerProof
import Langlands.Ngo.Counting.TwistedClassProof
import Langlands.AlgebraicGeometry.PointTopology.FiniteFieldProof
import Langlands.Cohomology.Profinite.H1TorsionProof
import Langlands.GaloisCohomology.FiniteField.GeometricEvaluationProof

/-! # Continuous descent cocycles of Frobenius-twisted points -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupTheory Langlands.GroupoidCardinality Langlands.ProfiniteCohomology

universe u

namespace SchemeCocycle

section Procyclic

variable {R Γ : Type u} [CommRing R] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  (A : Rep.{u} R Γ) [IsSmoothRep A] {σ : Γ}

/-- Two continuous cocycles agreeing at the generator agree everywhere. -/
private theorem unique (hσ : IsTopologicalGenerator σ) {z w : cocycles A 1}
    (he : cocycleFun A z (fun _ => σ) = cocycleFun A w (fun _ => σ)) : z = w := by
  apply cocycleFun_injective A
  apply sub_eq_zero.mp
  refine hσ.cocycle_eq_zero ((isLocallyConstant_cocycleFun A z).sub
    (isLocallyConstant_cocycleFun A w)) ?_ ?_
  · rw [map_sub, d_cocycleFun, d_cocycleFun, sub_self]
  · exact sub_eq_zero.mpr he

/-- Subtracting the coboundary of `b` preserves the class. It suffices to
check the relation between the two cocycles at a topological generator. -/
private theorem change_by_boundary (hσ : IsTopologicalGenerator σ) (z w : cocycles A 1) (b : A)
    (he : cocycleFun A w (fun _ => σ) = cocycleFun A z (fun _ => σ) - (A.ρ σ b - b)) :
    (cohomologyπ A 1).hom z = (cohomologyπ A 1).hom w ∧
    ∀ g, cocycleFun A w (fun _ => g) = cocycleFun A z (fun _ => g) - (A.ρ g b - b) := by
  let c : locallyConstantCochains A 0 := ⟨fun _ => b, IsLocallyConstant.const _⟩
  let c₀ : (cochains A).X 0 := c
  let d : cocycles A 1 := ((cochains A).toCycles 0 1).hom c₀
  have hd (g : Γ) : cocycleFun A (z - d) (fun _ => g) =
      cocycleFun A z (fun _ => g) - (A.ρ g b - b) := by
    have h : cocycleFun A (z - d) = cocycleFun A z - cocycleFun A d :=
      congrArg (fun f : locallyConstantCochains A 1 => (f : (Fin 1 → Γ) → A))
        (map_sub ((cochains A).iCycles 1).hom z d)
    unfold d at h ⊢
    rw [h, Pi.sub_apply, cocycleFun_toCycles, inhomogeneousD_zero_apply]
  have hw : w = z - d := unique A hσ (he.trans (hd σ).symm)
  rw [hw, map_sub]
  have hd0 : (cohomologyπ A 1).hom d = 0 :=
    congrArg (fun φ => ModuleCat.Hom.hom φ c₀) ((cochains A).toCycles_comp_homologyπ 0 1)
  exact ⟨by rw [hd0, sub_zero], hd⟩

end Procyclic

variable (k : Type u) [Field k] (G : CommGroupScheme (Spec (CommRingCat.of k)))
  [IsSmoothRep (pointModule k G)]

/-- A torsion multiplicative class gives an actual cocycle with the given value. -/
private theorem realize [Finite k] (σ : Gal(AlgebraicClosure k/k)) (hσ : IsZHatGenerator σ)
    (p : geometricPoints k G)
    (hp : IsOfFinOrder (twistClass (MulDistribMulAction.toMulEquiv _ σ) p)) :
    ∃ z : pointCocycles k G, cocycleValue k G z σ = p := by
  let A := pointModule k G
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hp
  rw [← map_pow] at he
  obtain ⟨b, hb⟩ := (QuotientGroup.eq_one_iff
    (N := (twistChange (MulDistribMulAction.toMulEquiv (geometricPoints k G) σ)).range)
    (p ^ n)).mp he
  let a : A := Additive.ofMul p
  let v : A := Additive.ofMul b
  have ht : IsOfFinAddOrder
      (Submodule.Quotient.mk a : A ⧸ LinearMap.range (A.ρ σ - 1)) := by
    rw [isOfFinAddOrder_iff_nsmul_eq_zero, ← Submodule.mkQ_apply]
    refine ⟨n, hn, ?_⟩
    rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨-v, ?_⟩
    rw [map_neg, LinearMap.sub_apply, Module.End.one_apply, neg_sub]
    change Additive.ofMul b - Additive.ofMul (σ • b) = n • Additive.ofMul p
    rw [← ofMul_pow, ← hb, ← ofMul_div, div_eq_mul_inv]
    rfl
  obtain ⟨z, hz⟩ := hσ.exists_cocycle_of_hasVanishingNorm A
    ((hasVanishingNorm_iff_isOfFinAddOrder A σ _).mpr ht)
  exact ⟨z, congrArg (fun x : A => Additive.toMul (show Additive (geometricPoints k G) from x)) hz⟩

private theorem on_arrow {σ : Gal(AlgebraicClosure k/k)} (hσ : IsTopologicalGenerator σ)
    (z w : pointCocycles k G) (h : geometricPoints k G)
    (he : cocycleValue k G w σ = h * cocycleValue k G z σ * (σ • h)⁻¹) :
    pointClass k G z = pointClass k G w ∧
    ∀ g, cocycleValue k G w g = h * cocycleValue k G z g * (g • h)⁻¹ := by
  let A := pointModule k G
  let b : A := Additive.ofMul h
  have formula (g : Gal(AlgebraicClosure k/k)) :
      cocycleFun A w (fun _ => g) = cocycleFun A z (fun _ => g) - (A.ρ g b - b) ↔
      cocycleValue k G w g = h * cocycleValue k G z g * (g • h)⁻¹ := by
    change Additive.ofMul (cocycleValue k G w g) = Additive.ofMul (cocycleValue k G z g) -
      (Additive.ofMul (g • h) - Additive.ofMul h) ↔ _
    rw [sub_sub_eq_add_sub, add_comm, ← ofMul_mul, ← ofMul_div, div_eq_mul_inv]
    exact Additive.ofMul.injective.eq_iff
  obtain ⟨hc, hh⟩ := change_by_boundary A hσ z w b ((formula σ).mpr he)
  exact ⟨congrArg Multiplicative.ofAdd hc, fun g => (formula g).mp (hh g)⟩

variable {X : Over (Spec (CommRingCat.of k))}

private theorem coefficient_mul (g g' : Gal(AlgebraicClosure k/k))
    (x : RingPoint k X (AlgebraicClosure k)) :
    RingPoint.coefficientEquiv X (g * g') x =
      RingPoint.coefficientEquiv X g (RingPoint.coefficientEquiv X g' x) := by
  unfold RingPoint at x
  change ringTestMap k (g.toAlgHom.comp g'.toAlgHom) ≫ x =
    ringTestMap k g.toAlgHom ≫ ringTestMap k g'.toAlgHom ≫ x
  rw [ringTestMap_comp, Category.assoc]

private theorem coefficient_one (x : RingPoint k X (AlgebraicClosure k)) :
    RingPoint.coefficientEquiv X (1 : Gal(AlgebraicClosure k/k)) x = x := by
  unfold RingPoint at x
  change ringTestMap k (AlgHom.id k (AlgebraicClosure k)) ≫ x = x
  rw [ringTestMap_id, Category.id_comp]

private theorem orbit_lc (x : RingPoint k X (AlgebraicClosure k))
    (ho : IsOpen {g : Gal(AlgebraicClosure k/k) | RingPoint.coefficientEquiv X g x = x}) :
    IsLocallyConstant (fun g : Gal(AlgebraicClosure k/k) => RingPoint.coefficientEquiv X g x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hc : Continuous fun y : Gal(AlgebraicClosure k/k) => g⁻¹ * y :=
    continuous_const.mul continuous_id
  have hn : ∀ᶠ y in nhds g, RingPoint.coefficientEquiv X (g⁻¹ * y) x = x :=
    hc.continuousAt.preimage_mem_nhds
      (ho.mem_nhds (by rw [inv_mul_cancel]; exact coefficient_one k x))
  filter_upwards [hn] with y hy
  simpa only [← coefficient_mul, mul_inv_cancel_left] using congrArg (RingPoint.coefficientEquiv X g) hy

/-- The twisted orbit is locally constant, and its value is `x` at every
nonnegative power of the generator by the cocycle law. -/
private theorem fixes [Finite k] (a : SchemeAction G.toGrp X)
    (x : RingPoint k X (AlgebraicClosure k)) (z : pointCocycles k G)
    {σ : Gal(AlgebraicClosure k/k)} (hσ : IsTopologicalGenerator σ)
    (ho : IsOpen {g : Gal(AlgebraicClosure k/k) | RingPoint.coefficientEquiv X g x = x}) :
    letI := geometricAction k G a
    cocycleValue k G z σ • RingPoint.coefficientEquiv X σ x = x →
    ∀ g, cocycleValue k G z g • RingPoint.coefficientEquiv X g x = x := by
  let _ := geometricAction k G a
  intro hf
  have hm (g g' : Gal(AlgebraicClosure k/k)) :
      cocycleValue k G z (g * g') = cocycleValue k G z g * (g • cocycleValue k G z g') := by
    rw [mul_comm]
    exact congrArg (fun y : pointModule k G => Additive.toMul (show Additive (geometricPoints k G) from y))
      (cocycle_mul_of_d_eq_zero (d_cocycleFun (pointModule k G) z) g g')
  have he (h : geometricPoints k G) (y : RingPoint k X (AlgebraicClosure k)) :
      RingPoint.coefficientEquiv X σ (h • y) = (σ • h) • RingPoint.coefficientEquiv X σ y :=
    a.naturality (ringTestMap k σ.toAlgHom) h y
  have hz : IsLocallyConstant (cocycleValue k G z) :=
    ((isLocallyConstant_cocycleFun (pointModule k G) z).comp_continuous
      (continuous_pi fun _ : Fin 1 => continuous_id)).comp Additive.toMul
  have hd : DenseRange (fun i : ℕ => σ ^ i) := denseRange_zpow_iff_pow.mp hσ
  have hall := IsLocallyConstant.eq_of_eqOn_dense
    (IsLocallyConstant.comp₂ hz (orbit_lc k x ho) (· • ·)) (IsLocallyConstant.const x) hd
  suffices h : ∀ n : ℕ, cocycleValue k G z (σ ^ n) • RingPoint.coefficientEquiv X (σ ^ n) x = x by
    exact congrFun (hall (by rintro _ ⟨n, rfl⟩; exact h n))
  intro n
  induction n with
  | zero =>
    have h1 : cocycleValue k G z 1 = 1 := by simpa using hm 1 1
    rw [pow_zero, h1, coefficient_one, one_smul]
  | succ n ih =>
    rw [pow_succ', hm, coefficient_mul, mul_smul, ← he, ih, hf]

end SchemeCocycle

open SchemeCocycle

/-- Each twisted geometric point determines a continuous descent cocycle
with the prescribed geometric Frobenius value and an invariant class. -/
theorem schemeCocycle : SchemeCocycleStatement.{u} := by
  intro k _ _ G _ X _ a hqc
  have hs : IsSmoothRep (pointModule k G) := by
    refine IsSmoothRep.of_isOpen_stabilizer _ fun b => ?_
    exact ((finiteFieldPoint k G.X).2.1
      (Additive.toMul (show Additive (geometricPoints k G) from b))).1
  refine ⟨hs, ?_⟩
  let _ := geometricAction k G a
  let σ := FiniteField.geometricFrobenius k (AlgebraicClosure k)
  have hσ : IsZHatGenerator σ := isZHatGenerator_geometricFrobenius k
  have hx := (finiteFieldPoint k X).2.1
  obtain ⟨c, hc, -⟩ := twistedClass.{u, u, 0} (geometricPoints k G)
    (RingPoint k X (AlgebraicClosure k)) (geometricFrobeniusOnPoints k G.toGrp)
    (pointFrobenius k X) (geometricAction_frobenius k G a)
    (fun x => (hx x).2) (fun x => (geometricStabilizer k G X a hqc x).2.1)
  have exists_z (x : SchemeTwists k G a) :
      ∃ z : pointCocycles k G, cocycleValue k G z σ = x.back.twist := by
    apply realize k G σ hσ
    change IsOfFinOrder (twistClass (geometricFrobeniusOnPoints k G.toGrp) x.back.twist)
    rw [← hc x]
    exact (c.val x).property
  choose z hz using exists_z
  have arrow (x y : SchemeTwists k G a) (f : x ⟶ y) :
      pointClass k G (z x) = pointClass k G (z y) ∧
      ∀ g, let h : geometricPoints k G := f.hom
           cocycleValue k G (z y) g = h * cocycleValue k G (z x) g * (g • h)⁻¹ := by
    apply on_arrow k G hσ.dense (z x) (z y) f.hom
    rw [hz, hz]
    exact (congrArg TwistedPoint.twist f.map_val).symm
  let cl : Weight (SchemeTwists k G a) (pointH1 k G) := {
    val x := pointClass k G (z x)
    invariant {x y} f := (arrow x y f).1 }
  refine ⟨z, cl, ?_, ?_, fun x y f => (arrow x y f).2, fun _ => rfl⟩
  · intro x t
    constructor
    · rintro rfl
      exact hz x
    · intro ht
      apply SchemeCocycle.unique (pointModule k G) hσ.dense
      exact congrArg Additive.ofMul ((hz x).trans ht.symm)
  · intro x
    apply fixes k G a x.back.point (z x) hσ.dense (hx x.back.point).1
    rw [hz]
    exact x.back.fixed

end Langlands.Ngo.Counting
