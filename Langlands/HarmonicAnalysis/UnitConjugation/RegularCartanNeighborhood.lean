import Langlands.HarmonicAnalysis.UnitConjugation.EllipticElement
import Langlands.HarmonicAnalysis.UnitConjugation.OrbitalDistribution
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCentralizerStructure
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Regular Cartan neighborhoods -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Module Filter Set
open scoped _root_.Topology

universe u v

section Topology

attribute [local instance 100] LieRing.ofAssociativeRing

variable (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A]
  [TopologicalSpace A] [IsModuleTopology F A]

/-- The distinguished coefficient of the adjoint characteristic polynomial
is continuous for the module topology. -/
theorem continuous_adjointEta : Continuous (adjointEta F : A → F) := by
  classical
  let b := Module.finBasis F A
  let L := (LieAlgebra.ad F A).toLinearMap
  let P := (LinearMap.polyCharpoly L b).coeff (lieAlgebraRank F A)
  have hEta (x : A) : adjointEta F x = MvPolynomial.eval (b.equivFun x) P := by
    have h := LinearMap.polyCharpoly_coeff_eval L b x (lieAlgebraRank F A)
    simpa only [P, Basis.equivFun_apply, adjointEta, L, LieHom.coe_toLinearMap,
      adjointEndomorphism_eq_ad] using h.symm
  rw [funext hEta]
  exact (MvPolynomial.continuous_eval P).comp
    (IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap)

/-- The regular locus is open over a Hausdorff topological field. -/
theorem isOpen_regularSet [T2Space F] : IsOpen (regularSet F A) :=
  isOpen_compl_singleton.preimage (continuous_adjointEta F A)

end Topology

section Algebra

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A]
  [FiniteDimensional F A]

/-- The span of central powers gives a basis of the centralizer by such powers. -/
theorem exists_basis_centralPowers (x : A)
    (h : Submodule.span F (centralPowers F x) =
      (Subalgebra.centralizer F ({x} : Set A)).toSubmodule) :
    let C := Subalgebra.centralizer F ({x} : Set A)
    let xC : C := ⟨x, (IdempotentCentralizer.mem_centralizer_singleton_iff F).2 rfl⟩
    ∃ (ι : Type v) (_ : Fintype ι) (b : Basis ι F C) (z : ι → C) (n : ι → ℕ),
      (∀ i, (z i : A) ∈ Subalgebra.center F A) ∧ ∀ i, b i = z i * xC ^ n i := by
  classical
  let C := Subalgebra.centralizer F ({x} : Set A)
  let S : Set C := {y | (y : A) ∈ centralPowers F x}
  have hS : C.val '' S = centralPowers F x := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro hy
      exact ⟨⟨y, centralPowers_subset_centralizer x hy⟩, hy, rfl⟩
  have hMap : (Submodule.span F S).map C.val.toLinearMap = C.toSubmodule := by
    rw [← Submodule.span_image]
    exact (congrArg (Submodule.span F) hS).trans h
  have hTop : ⊤ ≤ Submodule.span F S := by
    intro y _
    have hy : (y : A) ∈ (Submodule.span F S).map C.val.toLinearMap := hMap.symm ▸ y.property
    obtain ⟨t, ht, hty⟩ := hy
    exact (Subtype.ext hty) ▸ ht
  let b := Basis.ofSpan hTop
  have hb i : ∃ z ∈ Subalgebra.center F A, ∃ n : ℕ, (b i : A) = z * x ^ n :=
    Basis.ofSpan_subset hTop ⟨i, rfl⟩
  choose z hz n hn using hb
  have hzC (i) : z i ∈ C := (IdempotentCentralizer.mem_centralizer_singleton_iff F).2
    (Subalgebra.mem_center_iff.mp (hz i) x)
  exact ⟨_, FiniteDimensional.fintypeBasisIndex b, b, fun i => ⟨z i, hzC i⟩,
    n, hz, fun i => Subtype.ext (hn i)⟩

variable [CharZero F] [IsSemisimpleRing A]

/-- Two commuting regular elements have equal algebra centralizers. -/
theorem centralizer_eq_of_commuting_regular {x y : A} (hx : x ∈ regularSet F A)
    (hy : y ∈ regularSet F A) (hxy : x * y = y * x) :
    Subalgebra.centralizer F ({x} : Set A) = Subalgebra.centralizer F ({y} : Set A) := by
  let C (a : A) := Subalgebra.centralizer F ({a} : Set A)
  have h (a b : A) (ha : a ∈ regularSet F A) (hab : a * b = b * a) : C a ≤ C b := by
    intro z hz
    let b₀ : C a := ⟨b, (IdempotentCentralizer.mem_centralizer_singleton_iff F).2 hab⟩
    let z₀ : C a := ⟨z, hz⟩
    exact (IdempotentCentralizer.mem_centralizer_singleton_iff F).2
      (congrArg Subtype.val ((regularCentralizerStructure F A a ha).2.2.1 b₀ z₀))
  exact le_antisymm (h x y hx hxy) (h y x hy hxy.symm)

/-- A regular Cartan slice has a basis by central multiples of powers. All
its regular points have the same unit stabilizer and the same ellipticity. -/
def RegularCartanNeighborhoodStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (A : Type v) [Ring A] [Algebra F A]
    [FiniteDimensional F A] [IsSemisimpleRing A]
    (x : A), x ∈ regularSet F A →
    let C := Subalgebra.centralizer F ({x} : Set A)
    let xC : C := ⟨x, (IdempotentCentralizer.mem_centralizer_singleton_iff F).2 rfl⟩
    (∃ (ι : Type v) (_ : Fintype ι) (b : Basis ι F C) (z : ι → C) (n : ι → ℕ),
      (∀ i, (z i : A) ∈ Subalgebra.center F A) ∧ ∀ i, b i = z i * xC ^ n i) ∧
    ∀ y : C, (y : A) ∈ regularSet F A →
      Subalgebra.centralizer F ({(y : A)} : Set A) = C ∧
        conjugationCentralizer (y : A) = conjugationCentralizer x ∧
        (IsEllipticElement (y : A) ↔ IsEllipticElement x)

theorem regularCartanNeighborhood : RegularCartanNeighborhoodStatement.{u, v} := by
  intro F _ _ A _ _ _ _ x hx
  refine ⟨exists_basis_centralPowers x (regularCentralizerStructure F A x hx).2.1, fun y hy => ?_⟩
  have h := (centralizer_eq_of_commuting_regular hx hy
    ((IdempotentCentralizer.mem_centralizer_singleton_iff F).1 y.property)).symm
  have hcomm (z : A) : (y : A) * z = z * y ↔ x * z = z * x := by
    rw [← IdempotentCentralizer.mem_centralizer_singleton_iff F,
      ← IdempotentCentralizer.mem_centralizer_singleton_iff F, h]
  refine ⟨h, ?_, ?_⟩
  · ext g
    rw [mem_conjugationCentralizer_iff, mem_conjugationCentralizer_iff, eq_comm, hcomm,
      eq_comm]
  · unfold IsEllipticElement
    constructor <;> intro hE e he hc
    · exact hE e he ((hcomm e).mpr hc.symm).symm
    · exact hE e he ((hcomm e).mp hc.symm).symm

end Algebra

end Langlands.HarmonicAnalysis.UnitConjugation
