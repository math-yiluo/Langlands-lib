import Langlands.Global.PrimeToIntegralAdeleMultiples
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalSourceResidues
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Cofinality of principal congruence for a prime-local Harris datum -/

noncomputable section

open Filter Topology
open scoped TensorProduct BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum

open NumberField _root_.Algebra Langlands.Global Langlands.Shimura.PEL
open Langlands.GroupScheme.Tate (Index)
open HarrisKottwitzPrimeLocalTuple (TameGroup TameLevel)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    [Dat.ReferenceLattice]

local notation "R" => PrimeToFiniteAdeles p
local notation "R₀" => primeToIntegralFiniteAdeles p
local notation "V" => R ⊗[ℚ] A
local notation "Λ" => Dat.awayReferenceLattice
local notation "G" => TameGroup D p
local notation "Ixs" => Fin (Module.finrank ℤ Dat.referenceLattice)
local notation "basis" => Dat.referenceAwayBasis
local notation "Γₘ" => Dat.awayPrincipalCongruence

local instance : TopologicalSpace V := moduleTopology R V
local instance : IsModuleTopology R V := ⟨rfl⟩

private def pointUnit (g : G) : Vˣ := g.unop.val.1

private def latticeMultiples (m : ℕ) : Set V :=
  (m • ·) '' (Λ : Set V)

private theorem latticeMultiples_eq (m : ℕ) :
    latticeMultiples Dat m =
      ⋂ i : Ixs, (fun v => (basis).repr v i) ⁻¹' primeToIntegralAdeleMultiples p m := by
  let e := (basis).equivFun
  ext v
  simp only [Set.mem_iInter, Set.mem_preimage]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    exact ⟨e x i, (Dat.mem_awayReferenceLattice_iff x).mp hx i,
      (congrFun (map_nsmul e m x) i).symm⟩
  · intro hv
    choose r hr he using hv
    have hx : e.symm r ∈ Λ := (Dat.mem_awayReferenceLattice_iff _).mpr fun i => by
      change e (e.symm r) i ∈ R₀
      rw [e.apply_symm_apply]
      exact hr i
    refine ⟨e.symm r, hx, e.injective ?_⟩
    rw [map_nsmul e, e.apply_symm_apply]
    exact funext he

private theorem referenceAwayBasis_mem (i : Ixs) : (basis) i ∈ Λ := by
  rw [Dat.awayReferenceLattice_eq_span_basis]
  exact Submodule.subset_span (Set.mem_range_self i)

private theorem difference_mem_latticeMultiples (m : ℕ) (u : V)
    (h : ∀ i : Ixs, (basis) i * u - (basis) i ∈ latticeMultiples Dat m)
    {v : V} (hv : v ∈ Λ) : v * u - v ∈ latticeMultiples Dat m := by
  let := referenceAwayScalarModule (A := A) (p := p)
  let f := (LinearMap.mulRight R u - LinearMap.id).restrictScalars R₀
  let M := (Λ).map (m • (LinearMap.id : V →ₗ[R₀] V))
  have hM : (M : Set V) = latticeMultiples Dat m := by
    ext x
    change (∃ w ∈ Λ, (m • (LinearMap.id : V →ₗ[R₀] V)) w = x) ↔ ∃ w ∈ Λ, m • w = x
    simp only [LinearMap.smul_apply, LinearMap.id_apply]
  have hsub : Λ ≤ M.comap f := by
    rw [Dat.awayReferenceLattice_eq_span_basis, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change (basis) i * u - (basis) i ∈ (M : Set V)
    rw [hM]
    exact h i
  rw [← hM]
  exact hsub hv

private theorem mem_awayPrincipalCongruence_iff_basis (m : ℕ) (g : G) :
    g ∈ Γₘ m ↔
      (∀ i : Ixs, (basis) i * (pointUnit g : V) - (basis) i ∈ latticeMultiples Dat m) ∧
      (∀ i : Ixs, (basis) i * (pointUnit g⁻¹ : V) - (basis) i ∈ latticeMultiples Dat m) := by
  constructor
  · intro hg
    refine ⟨fun i => ?_, fun i => ?_⟩
    · obtain ⟨x, hx⟩ := ((Dat.mem_awayPrincipalCongruence m g).mp hg).2 _
        (Dat.referenceAwayBasis_mem i)
      exact ⟨x, x.property, hx⟩
    · obtain ⟨x, hx⟩ := ((Dat.mem_awayPrincipalCongruence m g⁻¹).mp ((Γₘ m).inv_mem hg)).2 _
        (Dat.referenceAwayBasis_mem i)
      exact ⟨x, x.property, hx⟩
  · rintro ⟨hg, hi⟩
    have hmem {v : V} (hv : v ∈ Λ) : v * (pointUnit g : V) ∈ Λ := by
      obtain ⟨w, hw, he⟩ := Dat.difference_mem_latticeMultiples m _ hg hv
      rw [← sub_add_cancel (v * (pointUnit g : V)) v, ← he]
      exact (Λ).add_mem ((Λ).toAddSubgroup.nsmul_mem hw m) hv
    have hinv {v : V} (hv : v ∈ Λ) : v * (pointUnit g⁻¹ : V) ∈ Λ := by
      obtain ⟨w, hw, he⟩ := Dat.difference_mem_latticeMultiples m _ hi hv
      rw [← sub_add_cancel (v * (pointUnit g⁻¹ : V)) v, ← he]
      exact (Λ).add_mem ((Λ).toAddSubgroup.nsmul_mem hw m) hv
    apply (Dat.mem_awayPrincipalCongruence m g).mpr
    refine ⟨fun v => ⟨fun hv => ?_, hmem⟩, fun v hv => ?_⟩
    · have h := hinv hv
      change v * (pointUnit g : V) * (↑(pointUnit g)⁻¹ : V) ∈ Λ at h
      simpa only [mul_assoc, Units.mul_inv, mul_one] using h
    · obtain ⟨w, hw, he⟩ := Dat.difference_mem_latticeMultiples m _ hg hv
      exact ⟨⟨w, hw⟩, he⟩

/-- The principal congruence subgroup of positive index is open in the actual tame group. -/
def awayPrincipalOpenSubgroup (m : ℕ) (hm : m ≠ 0) : OpenSubgroup G where
  toSubgroup := Γₘ m
  isOpen' := by
    let := D.finite
    let : Module.Finite ℚ A := Module.Finite.trans K A
    let : IsTopologicalRing V := IsModuleTopology.isTopologicalRing R V
    have hc : Continuous (pointUnit (D := D) (p := p)) :=
      (continuous_fst.comp continuous_subtype_val).comp MulOpposite.continuous_unop
    have ho : IsOpen (latticeMultiples Dat m) := by
      rw [latticeMultiples_eq]
      apply isOpen_iInter_of_finite
      intro i
      exact (isOpen_primeToIntegralAdeleMultiples p m hm).preimage
        (IsModuleTopology.continuous_of_linearMap ((basis).coord i))
    have he : (Γₘ m : Set G) =
        (⋂ i : Ixs, {g : G | (basis) i * (pointUnit g : V) - (basis) i ∈ latticeMultiples Dat m}) ∩
        (⋂ i : Ixs, {g : G | (basis) i * (pointUnit g⁻¹ : V) - (basis) i ∈ latticeMultiples Dat m}) := by
      ext g
      simpa only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe] using
        Dat.mem_awayPrincipalCongruence_iff_basis m g
    change IsOpen (Γₘ m : Set G)
    rw [he]
    refine IsOpen.inter (isOpen_iInter_of_finite fun i => ?_) (isOpen_iInter_of_finite fun i => ?_)
    · exact ho.preimage ((continuous_const.mul (Units.continuous_val.comp hc)).sub continuous_const)
    · have hi : Continuous (fun g : G => (pointUnit g⁻¹ : V)) :=
        Units.continuous_coe_inv.comp hc
      exact ho.preimage ((continuous_const.mul hi).sub continuous_const)

/-- Congruence subgroup inclusion is contravariant in the divisibility of the indices. -/
theorem awayPrincipalCongruence_le_of_dvd {m q : ℕ} (hmq : m ∣ q) : Γₘ q ≤ Γₘ m := by
  obtain ⟨d, rfl⟩ := hmq
  intro g hg
  obtain ⟨hs, hc⟩ := (Dat.mem_awayPrincipalCongruence (m * d) g).mp hg
  refine (Dat.mem_awayPrincipalCongruence m g).mpr ⟨hs, fun v hv => ?_⟩
  obtain ⟨w, hw⟩ := hc v hv
  exact ⟨d • w, (mul_smul m d (w : V)).symm.trans hw⟩

variable {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)

include hAway in
private theorem exists_latticeMultiples_subset {W : Set V} (hW : W ∈ 𝓝 0) :
    ∃ m : PrimeToModulus p, latticeMultiples Dat m.val.val ⊆ W := by
  let : ContinuousAdd V := IsModuleTopology.toContinuousAdd R V
  let e := (basis).equivFun.symm
  have he : e ⁻¹' W ∈ 𝓝 (0 : Ixs → R) :=
    (IsModuleTopology.continuous_of_linearMap e.toLinearMap).continuousAt.preimage_mem_nhds
      ((map_zero e).symm ▸ hW)
  rw [nhds_pi, Filter.mem_pi] at he
  obtain ⟨I, _, U, hU, hUW⟩ := he
  obtain ⟨m, hm⟩ := exists_primeToIntegralAdeleMultiples_subset hAway (Filter.iInter_mem.mpr hU)
  refine ⟨m, fun v hv => ?_⟩
  have hv := Set.mem_iInter.mp (Dat.latticeMultiples_eq m.val.val ▸ hv)
  have hpre : (basis).equivFun v ∈ I.pi U := fun i _ => Set.mem_iInter.mp (hm (hv i)) i
  exact (basis).equivFun.symm_apply_apply v ▸ hUW hpre

private def congruenceFilter : Filter G :=
  ⨅ m : PrimeToModulus p, 𝓟 (Γₘ m.val.val : Set G)

private theorem congruenceFilter_basis : (Dat.congruenceFilter).HasBasis
    (fun _ : PrimeToModulus p => True) (fun m => (Γₘ m.val.val : Set G)) := by
  let : Nonempty (PrimeToModulus p) := ⟨⟨1, Nat.coprime_one_left p⟩⟩
  apply Filter.hasBasis_iInf_principal
  intro m k
  exact ⟨⟨m.val * k.val, Nat.Coprime.mul_left m.property k.property⟩,
    Dat.awayPrincipalCongruence_le_of_dvd (dvd_mul_right m.val.val k.val.val),
    Dat.awayPrincipalCongruence_le_of_dvd (dvd_mul_left k.val.val m.val.val)⟩

include hAway in
/-- Prime-to-`p` principal congruence subgroups generate the identity neighborhood filter. -/
theorem congruenceFilter_eq_nhds : Dat.congruenceFilter = 𝓝 (1 : G) := by
  let F := Dat.congruenceFilter
  let := D.finite
  let : Module.Finite ℚ A := Module.Finite.trans K A
  let : IsSimpleRing A := D.simple
  let : IsTopologicalRing V := IsModuleTopology.isTopologicalRing R V
  let : ContinuousSMul R V := IsModuleTopology.toContinuousSMul R V
  have hΓ (m : PrimeToModulus p) : (Γₘ m.val.val : Set G) ∈ F :=
    Dat.congruenceFilter_basis.mem_iff.mpr ⟨m, trivial, Set.Subset.rfl⟩
  have hi : Tendsto (fun g : G => g⁻¹) F F := by
    refine tendsto_def.mpr fun W hW => ?_
    obtain ⟨m, _, hm⟩ := Dat.congruenceFilter_basis.mem_iff.mp hW
    exact Filter.mem_of_superset (hΓ m) (fun g hg => hm ((Γₘ m.val.val).inv_mem hg))
  let op (g : G) := LinearMap.mulRight R (pointUnit g : V)
  have hvec (v : V) (hv : v ∈ Λ) : Tendsto (fun g : G => op g v) F (𝓝 v) := by
    have hs : Tendsto (fun g : G => op g v - v) F (𝓝 0) := by
      refine tendsto_def.mpr fun W hW => ?_
      obtain ⟨m, hm⟩ := Dat.exists_latticeMultiples_subset hAway hW
      refine Filter.mem_of_superset (hΓ m) fun g hg => hm ?_
      obtain ⟨x, hx⟩ := ((Dat.mem_awayPrincipalCongruence m.val.val g).mp hg).2 v hv
      exact ⟨x, x.property, hx⟩
    simpa only [zero_add, sub_add_cancel] using hs.add (tendsto_const_nhds (x := v))
  have hop (v : V) : Tendsto (fun g : G => op g v) F (𝓝 v) := by
    have hs (i : Ixs) : Tendsto (fun g : G => (basis).repr v i • op g ((basis) i)) F
        (𝓝 ((basis).repr v i • (basis) i)) :=
      tendsto_const_nhds.smul (hvec _ (Dat.referenceAwayBasis_mem i))
    have ht := tendsto_finsetSum Finset.univ (fun i _ => hs i)
    rw [(basis).sum_repr v] at ht
    refine ht.congr (fun g => ?_)
    simp only [← (op g).map_smul, ← map_sum, (basis).sum_repr]
  have hu : Tendsto (fun g : G => (pointUnit g : V)) F (𝓝 1) := by
    simpa only [op, LinearMap.mulRight_apply, one_mul] using hop 1
  let σ := D.rationalInvolution.baseChange R
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : A) ≠ 0)
  let τ : V →ₗ[R] R := l.baseChange R
  have hτ (r : R) : τ (algebraMap R V r) = r := by
    change l.baseChange R (r ⊗ₜ[ℚ] (1 : A)) = r
    rw [Module.Dual.baseChange_apply_tmul, hl, one_smul]
  have hval (g : G) : τ ((pointUnit g : V) * σ (pointUnit g : V)) = g.unop.val.2 := by
    have hg := (σ.mem_similitudes_iff g.unop.val).mp g.unop.property
    exact (congrArg τ hg).trans (hτ _)
  have hlσ : Tendsto (fun g : G => σ (pointUnit g : V)) F (𝓝 1) := by
    have htσ : Tendsto σ.linear (𝓝 (1 : V)) (𝓝 1) := by
      have hσ1 : σ.linear 1 = 1 := σ.map_one
      simpa only [hσ1] using
        ((IsModuleTopology.continuous_of_linearMap σ.linear).continuousAt (x := (1 : V))).tendsto
    exact htσ.comp hu
  have hm : Tendsto (fun g : G => (g.unop.val.2 : R)) F (𝓝 1) := by
    have htτ : Tendsto τ (𝓝 (1 : V)) (𝓝 1) := by
      have hτ1 : τ 1 = 1 := by simpa only [map_one] using hτ 1
      simpa only [hτ1] using
        ((IsModuleTopology.continuous_of_linearMap τ).continuousAt (x := (1 : V))).tendsto
    have huv : Tendsto (fun g : G => (pointUnit g : V) * σ (pointUnit g : V)) F (𝓝 1) := by
      simpa only [one_mul] using hu.mul hlσ
    exact (htτ.comp huv).congr hval
  have hUnits {B : Type} [Monoid B] [TopologicalSpace B] (f : G → Bˣ)
      (hf : Tendsto (fun g => (f g : B)) F (𝓝 1))
      (hInv : ∀ g, f g⁻¹ = (f g)⁻¹) : Tendsto f F (𝓝 1) := by
    apply Units.isInducing_embedProduct.tendsto_nhds_iff.mpr
    have hinv : Tendsto (fun g => (↑(f g)⁻¹ : B)) F (𝓝 1) :=
      (hf.comp hi).congr (fun g => congrArg Units.val (hInv g))
    exact hf.prodMk_nhds (MulOpposite.continuous_op.continuousAt.tendsto.comp hinv)
  have hι : IsInducing (fun g : G => g.unop.val) :=
    IsInducing.subtypeVal.comp MulOpposite.opHomeomorph.symm.isInducing
  have ht : Tendsto (fun g : G => g) F (𝓝 1) :=
    hι.tendsto_nhds_iff.mpr ((hUnits pointUnit hu (fun _ => rfl)).prodMk_nhds
      (hUnits (fun g => g.unop.val.2) hm (fun _ => rfl)))
  apply le_antisymm (tendsto_id'.mp ht)
  refine le_iInf fun m => le_principal_iff.mpr ?_
  exact (Dat.awayPrincipalOpenSubgroup m.val.val m.val.property.ne').isOpen.mem_nhds
    (Subgroup.one_mem _)

include hAway in
/-- Every tame level contains a principal compact open level of arbitrarily large
prime-to-`p` index. -/
theorem exists_awayPrincipalLevel_le (U : TameLevel D p) (N : ℕ) :
    ∃ (k : Index (fun m : ℕ => Nat.Coprime m p)) (W : TameLevel D p),
      N ≤ k.val ∧ W.subgroup = Γₘ k.val ∧ W.subgroup ≤ U.subgroup := by
  have hU : (U.subgroup : Set G) ∈ Dat.congruenceFilter := by
    rw [Dat.congruenceFilter_eq_nhds hAway]
    exact U.openSubgroup.isOpen.mem_nhds (Subgroup.one_mem _)
  obtain ⟨m, _, hm⟩ := Dat.congruenceFilter_basis.mem_iff.mp hU
  let d := 1 + p * N
  have hdpos : 0 < d := by omega
  have hdcop : d.Coprime p := (Nat.coprime_add_mul_left_left 1 p N).mpr (Nat.coprime_one_left p)
  let k : Index (fun m : ℕ => Nat.Coprime m p) :=
    ⟨m.val.val * d, Nat.mul_pos m.val.property hdpos, Nat.Coprime.mul_left m.property hdcop⟩
  have hle : Γₘ k.val ≤ U.subgroup :=
    (Dat.awayPrincipalCongruence_le_of_dvd (dvd_mul_right m.val.val d)).trans hm
  let Wₒ := Dat.awayPrincipalOpenSubgroup k.val k.property.1.ne'
  let W : TameLevel D p := ⟨Wₒ, by
    let := D.finite
    let : Module.Finite ℚ A := Module.Finite.trans K A
    have he : (Wₒ : Set G) = (U.subgroup : Set G) ∩ (Wₒ : Set G) :=
      (Set.inter_eq_right.mpr hle).symm
    rw [he]
    exact U.isCompact.inter_right Wₒ.isClosed⟩
  refine ⟨k, W, ?_, rfl, hle⟩
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hNd : N ≤ d := Nat.le_trans (Nat.le_mul_of_pos_left N hp) (Nat.le_add_left _ _)
  exact hNd.trans (Nat.le_mul_of_pos_left d m.val.property)

#print axioms latticeMultiples_eq
#print axioms referenceAwayBasis_mem
#print axioms difference_mem_latticeMultiples
#print axioms mem_awayPrincipalCongruence_iff_basis
#print axioms awayPrincipalOpenSubgroup
#print axioms awayPrincipalCongruence_le_of_dvd
#print axioms exists_latticeMultiples_subset
#print axioms congruenceFilter_basis
#print axioms congruenceFilter_eq_nhds
#print axioms exists_awayPrincipalLevel_le

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum
