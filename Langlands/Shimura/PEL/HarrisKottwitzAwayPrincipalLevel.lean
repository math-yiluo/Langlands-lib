import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalCongruenceTopology
import Langlands.Shimura.Unitary.FiniteAdelicCompactOpenLevels

/-! # Principal congruence tame levels -/

noncomputable section

open Topology
open scoped TensorProduct BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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
local notation "coords" => Dat.awayReferenceCoordinates
local notation "Γₘ" => Dat.awayPrincipalCongruence

attribute [local instance] referenceAwayScalarModule

private theorem basis_mem (i : Ixs) : (basis) i ∈ Λ := by
  rw [Dat.awayReferenceLattice_eq_span_basis]
  exact Submodule.subset_span (Set.mem_range_self i)

private theorem mul_mem_of_mem {m : ℕ} {g : G} (hg : g ∈ Γₘ m) {x : V} (hx : x ∈ Λ) :
    x * (g.unop.val.1 : V) ∈ Λ :=
  (((Dat.mem_awayPrincipalCongruence m g).mp hg).1 x).mpr hx

/-- If two elements of a principal congruence subgroup act on the basis of the away reference
lattice with the same differences modulo `q`, they act with the same differences modulo `q` on the
whole lattice. -/
private theorem exists_nsmul_eq_mul_sub_mul (q : ℕ) (u u' : V)
    (h : ∀ i : Ixs, ∃ y : Λ, q • (y : V) = (basis) i * u - (basis) i * u')
    {x : V} (hx : x ∈ Λ) : ∃ y : Λ, q • (y : V) = x * u - x * u' := by
  let f := (LinearMap.mulRight R u - LinearMap.mulRight R u').restrictScalars R₀
  let M := (Λ).map (q • (LinearMap.id : V →ₗ[R₀] V))
  have hM (z : V) : z ∈ M ↔ ∃ y : Λ, q • (y : V) = z := by
    change (∃ w ∈ Λ, (q • (LinearMap.id : V →ₗ[R₀] V)) w = z) ↔ _
    simp only [LinearMap.smul_apply, LinearMap.id_apply]
    exact ⟨fun ⟨w, hw, he⟩ => ⟨⟨w, hw⟩, he⟩, fun ⟨y, hy⟩ => ⟨y, y.property, hy⟩⟩
  have hsub : Λ ≤ M.comap f := by
    rw [Dat.awayReferenceLattice_eq_span_basis, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change (basis) i * u - (basis) i * u' ∈ M
    exact (hM _).mpr (h i)
  exact (hM _).mp (hsub hx)

variable {h : RationalProfiniteIntegerAdeleComparison}

/-- The residues modulo `q` of the coordinates of the images of the basis vectors. -/
private def basisResidues (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    {m : ℕ} (q : Index (fun k : ℕ => Nat.Coprime k p)) (g : Γₘ m) :
    Ixs → Ixs → ZMod q.val :=
  fun i j => awayIntegralResidue hAway q
    ((coords) ⟨(basis) i * ((g : G).unop.val.1 : V), Dat.mul_mem_of_mem g.property
      (Dat.basis_mem i)⟩ j)

private theorem exists_nsmul_eq_of_basisResidues_eq
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p) {m : ℕ}
    (q : Index (fun k : ℕ => Nat.Coprime k p)) (g g' : Γₘ m)
    (he : Dat.basisResidues hAway q g = Dat.basisResidues hAway q g') (i : Ixs) :
    ∃ y : Λ, q.val • (y : V) =
      (basis) i * ((g : G).unop.val.1 : V) - (basis) i * ((g' : G).unop.val.1 : V) := by
  let a : Λ := ⟨(basis) i * ((g : G).unop.val.1 : V), Dat.mul_mem_of_mem g.property
      (Dat.basis_mem i)⟩
  let b : Λ := ⟨(basis) i * ((g' : G).unop.val.1 : V),
      Dat.mul_mem_of_mem g'.property (Dat.basis_mem i)⟩
  let w : Λ := a - b
  have hw (j : Ixs) : ∃ s : R₀, (q.val : R₀) * s = (coords) w j := by
    apply (awayIntegralResidue_eq_zero_iff hAway q _).mp
    have hij : awayIntegralResidue hAway q ((coords) a j) =
        awayIntegralResidue hAway q ((coords) b j) := congrFun (congrFun he i) j
    have hsub : (coords) w j = (coords) a j - (coords) b j := congrFun (map_sub (coords) a b) j
    exact ((congrArg (awayIntegralResidue hAway q) hsub).trans (map_sub _ _ _)).trans
      (sub_eq_zero.mpr hij)
  choose s hs using hw
  refine ⟨(coords).symm s, ?_⟩
  have hy : q.val • (coords).symm s = w := by
    apply (coords).injective
    rw [map_nsmul, LinearEquiv.apply_symm_apply]
    funext j
    rw [Pi.smul_apply, nsmul_eq_mul, hs]
  exact congrArg Subtype.val hy

private theorem inv_mul_mem_of_basisResidues_eq
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p) {m : ℕ}
    (q : Index (fun k : ℕ => Nat.Coprime k p)) (g g' : Γₘ m)
    (he : Dat.basisResidues hAway q g = Dat.basisResidues hAway q g') :
    (g' : G)⁻¹ * (g : G) ∈ Γₘ q.val := by
  have hu : (g' : G)⁻¹ * (g : G) ∈ Γₘ m := (Γₘ m).mul_mem ((Γₘ m).inv_mem g'.property) g.property
  refine (Dat.mem_awayPrincipalCongruence q.val _).mpr ⟨((Dat.mem_awayPrincipalCongruence m _).mp
    hu).1, fun x hx => ?_⟩
  obtain ⟨z, hz⟩ := Dat.exists_nsmul_eq_mul_sub_mul q.val _ _
    (Dat.exists_nsmul_eq_of_basisResidues_eq hAway q g g' he) hx
  have hginv : (g' : G)⁻¹ ∈ Γₘ m := (Γₘ m).inv_mem g'.property
  refine ⟨⟨(z : V) * (((g' : G)⁻¹).unop.val.1 : V), Dat.mul_mem_of_mem hginv z.property⟩, ?_⟩
  have hcancel : x * ((g' : G).unop.val.1 : V) * (((g' : G)⁻¹).unop.val.1 : V) = x := by
    have h1 : ((g' : G)⁻¹ * (g' : G)) = 1 := inv_mul_cancel _
    have h2 : (((g' : G)⁻¹ * (g' : G)).unop.val.1 : V) =
        ((g' : G).unop.val.1 : V) * (((g' : G)⁻¹).unop.val.1 : V) := rfl
    rw [mul_assoc, ← h2, h1]
    exact mul_one x
  have h3 : ((((g' : G)⁻¹ * (g : G))).unop.val.1 : V) =
      ((g : G).unop.val.1 : V) * (((g' : G)⁻¹).unop.val.1 : V) := rfl
  change q.val • ((z : V) * (((g' : G)⁻¹).unop.val.1 : V)) =
    x * ((((g' : G)⁻¹ * (g : G))).unop.val.1 : V) - x
  rw [h3, ← mul_assoc, ← smul_mul_assoc, hz, sub_mul, hcancel]

/-- **Principal congruence subgroups are compact.** For a level index `m` prime to `p`, the
principal congruence subgroup of level `m` of the away reference lattice is compact. -/
theorem isCompact_awayPrincipalCongruence
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (m : Index (fun k : ℕ => Nat.Coprime k p)) :
    IsCompact (Γₘ m.val : Set G) := by
  classical
  have : Module.Finite ℚ A := D.finite_rat
  obtain ⟨U₁⟩ : Nonempty (TameLevel D p) := inferInstance
  obtain ⟨k, W, -, hW, -⟩ := Dat.exists_awayPrincipalLevel_le hAway U₁ 0
  let q : Index (fun k : ℕ => Nat.Coprime k p) :=
    ⟨k.val * m.val, Nat.mul_pos k.property.1 m.property.1,
      Nat.Coprime.mul_left k.property.2 m.property.2⟩
  have : NeZero q.val := ⟨q.property.1.ne'⟩
  have hq : IsCompact (Γₘ q.val : Set G) := by
    refine IsCompact.of_isClosed_subset W.isCompact
      (Dat.awayPrincipalOpenSubgroup q.val q.property.1.ne').isClosed ?_
    intro g hg
    change g ∈ W.subgroup
    rw [hW]
    exact Dat.awayPrincipalCongruence_le_of_dvd (dvd_mul_right k.val m.val) hg
  let rep : (Ixs → Ixs → ZMod q.val) → G := fun c =>
    if hc : ∃ g : Γₘ m.val, Dat.basisResidues hAway q g = c then (hc.choose : G) else 1
  have hcover : (Γₘ m.val : Set G) ⊆ ⋃ c, (fun x => rep c * x) '' (Γₘ q.val : Set G) := by
    intro g hg
    let c := Dat.basisResidues hAway q ⟨g, hg⟩
    have hc : ∃ g' : Γₘ m.val, Dat.basisResidues hAway q g' = c := ⟨⟨g, hg⟩, rfl⟩
    have hrep : rep c = (hc.choose : G) := by
      simp only [rep]
      split_ifs with h0
      · rfl
      · exact absurd hc h0
    refine Set.mem_iUnion.mpr ⟨c, (rep c)⁻¹ * g, ?_, mul_inv_cancel_left (rep c) g⟩
    rw [hrep]
    exact Dat.inv_mul_mem_of_basisResidues_eq hAway q ⟨g, hg⟩ hc.choose hc.choose_spec.symm
  refine IsCompact.of_isClosed_subset (isCompact_iUnion fun c => hq.image
    (continuous_const.mul continuous_id)) (Dat.awayPrincipalOpenSubgroup m.val
      m.property.1.ne').isClosed hcover

/-- **The principal congruence tame level.** For a level index `m` prime to `p`, the tame level
whose subgroup is the principal congruence subgroup of level `m` of the away reference lattice. -/
def awayPrincipalLevel (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (m : Index (fun k : ℕ => Nat.Coprime k p)) : TameLevel D p where
  openSubgroup := Dat.awayPrincipalOpenSubgroup m.val m.property.1.ne'
  isCompact := Dat.isCompact_awayPrincipalCongruence hAway m

@[simp] theorem awayPrincipalLevel_subgroup
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (m : Index (fun k : ℕ => Nat.Coprime k p)) :
    (Dat.awayPrincipalLevel hAway m).subgroup = Γₘ m.val :=
  rfl

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum
