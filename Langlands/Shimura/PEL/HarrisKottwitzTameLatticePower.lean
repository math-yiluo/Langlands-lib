import Langlands.AbelianScheme.Tate.AdelicScalarTopology
import Langlands.AbelianScheme.Tate.GeometricAdelicMonodromy
import Langlands.AbelianScheme.Tate.GeometricAdelicRankProof
import Langlands.Shimura.PEL.HarrisKottwitzPrimeToLevel
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Integral lattice preservation by a power at tame level -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct Topology

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Shimura.PEL
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)
open Langlands.GroupScheme.Tate (Index)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p} {P : Prerequisites.{0}}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {S : Scheme.{0}} [IsLocallyNoetherian S]
    {s : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {X : HarrisKottwitzPrimeLocalTuple Dat P s} {a : HarrisGeometricPoint S}

local notation "R" => Global.PrimeToFiniteAdeles p
local notation "V" => R ⊗[ℚ] A
local notation "G" => TameGroup D p

/-- A tensor-linear compatible frame is linear over the away adeles themselves. -/
def AwayFrame.awayLinearEquiv (η : X.AwayFrame hAway compatibility a) :
    let := Tate.primeToFiniteAdeleModule X.abelian (Over.mk a.hom) hAway
    V ≃ₗ[R] X.AwayTate a := by
  let T := Over.mk a.hom
  let := scalarExtensionAlgebraModule A A R
  let := Tate.primeToFiniteAdeleAlgebraModule X.abelian T hAway X.rationalAction
  let := Tate.primeToFiniteAdeleModule X.abelian T hAway
  exact
    { toEquiv := η.1.toEquiv
      map_add' := η.1.map_add
      map_smul' := fun r x => by
        change η.1 (r • x) = r • η.1 x
        rw [← scalarExtensionAlgebraModule_one_tmul_smul A A R r x, η.1.map_smul]
        change Tate.primeToFiniteAdeleAlgebraAction X.abelian T hAway X.rationalAction
          ((1 : A) ⊗ₜ[ℚ] r) (η.1 x) = _
        rw [Tate.primeToFiniteAdeleAlgebraAction_tmul, map_one, map_one]
        rfl }

/-- Right multiplication gives the regular source action of the opposite tame group. -/
def tameRegular : G →* (V ≃ₗ[R] V) where
  toFun g := g.unop.val.1.mulRightLinearEquiv R
  map_one' := LinearEquiv.ext mul_one
  map_mul' g k := LinearEquiv.ext fun x => (mul_assoc x
    (k.unop.val.1 : V) (g.unop.val.1 : V)).symm

private def conjugateRegular (η : X.AwayFrame hAway compatibility a) :
    let := Tate.primeToFiniteAdeleModule X.abelian (Over.mk a.hom) hAway
    G →* (X.AwayTate a ≃ₗ[R] X.AwayTate a) := by
  let := Tate.primeToFiniteAdeleModule X.abelian (Over.mk a.hom) hAway
  let e := η.awayLinearEquiv
  refine
    { toFun := fun g => (e.symm.trans (tameRegular g)).trans e
      map_one' := LinearEquiv.ext fun x => ?_
      map_mul' := fun g k => LinearEquiv.ext fun x => ?_ }
  · change e (tameRegular (1 : G) (e.symm x)) = x
    simp
  · change e (tameRegular (g * k) (e.symm x)) =
      e (tameRegular g (e.symm (e (tameRegular k (e.symm x)))))
    simp

attribute [local instance] Tate.rationalTopology

/-- Some positive power of a compact tame-level element and its inverse preserve
the integral lattice in the actual away Tate module. -/
theorem exists_pow_preserving_awayLattice (η : X.AwayFrame hAway compatibility a)
    {W : TameLevel D p} (w : W.subgroup) :
    let ι := GroupScheme.Tate.toRational X.abelian.toGrp (Over.mk a.hom) (fun k => k.Coprime p)
    ∃ k : ℕ, 0 < k ∧
      (∀ x : V, η.1 x ∈ Set.range ι →
        η.1 (x * ((w.val ^ k).unop.val.1 : V)) ∈ Set.range ι) ∧
      (∀ x : V, η.1 x ∈ Set.range ι →
        η.1 (x * (((w.val ^ k)⁻¹).unop.val.1 : V)) ∈ Set.range ι) := by
  classical
  let T := Over.mk a.hom
  let ι := GroupScheme.Tate.toRational X.abelian.toGrp T (fun k => k.Coprime p)
  let M := X.AwayTate a
  let I := Set.range ι
  let R₀ := Global.PrimeToProfiniteIntegerRing p
  let := Tate.primeToFiniteAdeleModule X.abelian T hAway
  let : TopologicalSpace V := moduleTopology R V
  let : FiniteDimensional K A := D.finite
  let : Module.Finite ℚ A := Module.Finite.trans K A
  let : IsTopologicalRing V := IsModuleTopology.isTopologicalRing R _
  let : IsTopologicalAddGroup M := Tate.rationalAway_topologicalAddGroup X.abelian T p
  let : ContinuousSMul R M := Tate.primeToFiniteAdeleModule_continuousSMul X.abelian T hAway
  let : CompactSpace W.subgroup := isCompact_iff_compactSpace.mp W.isCompact
  let ρ := (conjugateRegular η).comp W.subgroup.subtype
  let e := η.awayLinearEquiv
  let g := Module.finrank ℚ E * n ^ 2
  let b := (Pi.basisFun R₀ (Fin (2 * g))).map
    (TateAdelicRank.geometricAwayIntegral X.abelian g X.dimension a.hom p
      (fun q hq hqp => awayIndex_isUnit s ⟨q, hq, hqp⟩))
  have hι (r : R₀) (x : GroupScheme.Tate.Away X.abelian.toGrp T p) :
      ι (r • x) = (Global.PrimeToRationalProfiniteIntegerAdeleComparison.integralEquiv hAway r :
        R) • ι x :=
    (GroupScheme.Tate.primeToFiniteAdeleAction_integral_tmul
      X.abelian.toGrp T hAway r 1 x).symm
  have hgen (u : W.subgroup) (hu : ∀ i, ρ u (ι (b i)) ∈ I) :
      Set.MapsTo (ρ u) I I := by
    rintro _ ⟨x, rfl⟩
    choose y hy using hu
    refine ⟨∑ i, b.repr x i • y i, ?_⟩
    calc
      ι (∑ i, b.repr x i • y i) =
          ρ u (ι (∑ i, b.repr x i • b i)) := by
            simp only [map_sum, hι, map_smul, hy]
      _ = ρ u (ι x) := by rw [b.sum_repr]
  have hI : IsOpen I :=
    (Tate.Geometric.rationalAway_compactOpen_integral a.hom X.abelian p (awayIndex_isUnit s)).2
  have hcont (x : M) : Continuous (fun u : W.subgroup => ρ u x) := by
    have he := IsModuleTopology.continuous_of_linearMap e.toLinearMap
    have hv : Continuous (fun u : W.subgroup => (u.val.unop.val.1 : V)) :=
      Units.continuous_val.comp (continuous_fst.comp
        (continuous_subtype_val.comp (MulOpposite.continuous_unop.comp continuous_subtype_val)))
    exact he.comp (continuous_const.mul hv)
  have ho : IsOpen {u : W.subgroup | ∀ i, ρ u (ι (b i)) ∈ I} := by
    rw [show {u : W.subgroup | ∀ i, ρ u (ι (b i)) ∈ I} =
      ⋂ i, (fun u : W.subgroup => ρ u (ι (b i))) ⁻¹' I by ext u; simp]
    exact isOpen_iInter_of_finite fun i => hI.preimage (hcont _)
  have hnear : ∀ᶠ u : W.subgroup in 𝓝 1, ∀ i, ρ u (ι (b i)) ∈ I :=
    ho.mem_nhds (show ∀ i, ρ 1 (ι (b i)) ∈ I from fun i => by
      rw [map_one]
      exact Set.mem_range_self _)
  have hnearInv : ∀ᶠ u : W.subgroup in 𝓝 1, ∀ i, ρ u⁻¹ (ι (b i)) ∈ I := by
    have hc := continuous_inv.tendsto (1 : W.subgroup)
    rw [inv_one] at hc
    exact hc.eventually hnear
  let J : Subgroup W.subgroup :=
    { carrier := {u | Set.MapsTo (ρ u) I I ∧ Set.MapsTo (ρ u⁻¹) I I}
      one_mem' := by
        change Set.MapsTo (ρ 1) I I ∧ Set.MapsTo (ρ ((1 : W.subgroup)⁻¹)) I I
        rw [inv_one, map_one]
        exact ⟨fun _ h => h, fun _ h => h⟩
      mul_mem' := by
        rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
        constructor
        · intro x hx
          simpa only [map_mul, LinearEquiv.mul_apply] using hu (hv hx)
        · intro x hx
          simpa only [mul_inv_rev, map_mul, LinearEquiv.mul_apply] using hv' (hu' hx)
      inv_mem' := by
        rintro u ⟨hu, hu'⟩
        exact ⟨hu', by simpa only [inv_inv] using hu⟩ }
  have hJ : IsOpen (J : Set W.subgroup) := J.isOpen_of_mem_nhds (by
    filter_upwards [hnear, hnearInv] with u hu hu'
    exact ⟨hgen u hu, hgen u⁻¹ hu'⟩)
  obtain ⟨k, hk, -, hkw⟩ := J.exists_pow_mem_of_index_ne_zero
    (J.index_ne_zero_iff_finite.mpr (J.quotient_finite_of_isOpen hJ)) w
  obtain ⟨hp, hm⟩ : Set.MapsTo (ρ (w ^ k)) I I ∧ Set.MapsTo (ρ (w ^ k)⁻¹) I I := hkw
  have happly (u : W.subgroup) (x : V) :
      ρ u (η.1 x) = η.1 (x * (u.val.unop.val.1 : V)) := by
    change e (tameRegular u.val (e.symm (e x))) = _
    rw [e.symm_apply_apply]
    rfl
  exact ⟨k, hk, fun x hx => by simpa only [happly, Subgroup.coe_pow] using hp hx,
    fun x hx => by simpa only [happly, Subgroup.coe_inv, Subgroup.coe_pow] using hm hx⟩

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
