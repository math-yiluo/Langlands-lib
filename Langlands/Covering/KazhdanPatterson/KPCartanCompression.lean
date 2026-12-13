import Langlands.Covering.KazhdanPatterson.KPCompressionSpectrum
import Langlands.Covering.KazhdanPatterson.CoverIwahoriTransport
import Langlands.Covering.KazhdanPatterson.KPCartanLattice
import Langlands.Covering.KazhdanPatterson.CoveredLeviCentralExtension
import Langlands.Representation.Jacquet.IwahoriModulusIndex

/-! # Square-integrable coefficients on the positive covered Cartan lattice -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Jacquet MeasureTheory Filter _root_.Topology
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "E" => σ.Extension
local notation "I" => Fin (m + 1 - 1)
local notation "B₀" => BlockShape.singletons (m + 1)
local notation "Q" => E ⧸ Subgroup.center E

/-- Ordered radical, Levi, radical factorization in the big cell is unique upstairs. -/
theorem kpParabolicTriple_unique_factors (B : BlockShape (m + 1)) :
    letI := D.topology
    let T := kpParabolicTriple σ D hn B
    let O := kpOppositeParabolicTriple σ D hn B
    ∀ l ∈ O.U, ∀ b ∈ T.M, ∀ u ∈ T.U, ∀ l' ∈ O.U, ∀ b' ∈ T.M, ∀ u' ∈ T.U,
      l * b * u = l' * b' * u' → l = l' ∧ b = b' ∧ u = u' := by
  let := D.topology
  let p := projection σ
  have hsurj := projection_surjective σ
  have hker := σ.ker_projection_pow n (fun a => Subtype.ext a.property)
  let s := (blockUnipotentSplitting B n hn p hsurj σ.ker_projection_le_center hker).default
  let t := (oppositeBlockUnipotentSplitting B n hn hsurj σ.ker_projection_le_center hker).default
  intro T O l hl b hb u hu l' hl' b' hb' u' hu' he
  change l ∈ t.val.range at hl
  change u ∈ s.val.range at hu
  change l' ∈ t.val.range at hl'
  change u' ∈ s.val.range at hu'
  obtain ⟨y, rfl⟩ := hl
  obtain ⟨x, rfl⟩ := hu
  obtain ⟨y', rfl⟩ := hl'
  obtain ⟨x', rfl⟩ := hu'
  have hp := congrArg p he
  have ht (w : B.oppositeUnipotentSubgroup F) : p (t.val w) = w.val := t.property w
  simp only [map_mul, ht, s.property] at hp
  have hi := B.iwahoriProduct_injective F ⊤
  have heq := @hi ⟨⟨y.val, trivial, y.property⟩, ⟨p b, trivial, hb⟩, ⟨x.val, trivial, x.property⟩⟩
    ⟨⟨y'.val, trivial, y'.property⟩, ⟨p b', trivial, hb'⟩, ⟨x'.val, trivial, x'.property⟩⟩
    (Subtype.ext hp)
  have hy : y = y' := Subtype.ext (congrArg (fun z => z.1.val) heq)
  have hx : x = x' := Subtype.ext (congrArg (fun z => z.2.2.val) heq)
  subst y' x'
  exact ⟨rfl, mul_left_cancel (mul_right_cancel he), rfl⟩

/-- Restrict the Cartan lattice to the nonnegative orthant. -/
def kpPositiveCartan : Multiplicative (I → ℕ) →* E :=
  (kpCartanLattice σ).comp
    { toFun := fun d => Multiplicative.ofAdd (fun i => (d.toAdd i : ℤ))
      map_one' := rfl
      map_mul' := fun a b => by congr }

/-- The nonnegative lattice takes values in the covered diagonal torus. -/
def kpPositiveCartanTorus : Multiplicative (I → ℕ) →* leviPreimage B₀ σ :=
  (kpPositiveCartan σ).codRestrict _ fun d => by
    obtain ⟨z, _, he, _, _⟩ := kpCartanLattice_dominant σ d.toAdd
    exact (show z.val.val = kpPositiveCartan σ d from he) ▸ z.val.property

/-- The inverse half modulus on the covered Cartan lattice. -/
def kpCartanNormalizer : Multiplicative (I → ℕ) →* ℂˣ := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  have := D.locallyCompactSpace
  exact (kpParabolicTriple σ D hn B₀).inverseHalfModulus.comp (kpPositiveCartanTorus σ)

/-- Square integrability yields strict geometric decay on the lattice, provided the
inverse half modulus has norm greater than one on the generators. -/
theorem kpPositiveCartan_coefficient_bound
    (hgt : ∀ i : I, 1 < ‖(kpCartanNormalizer σ D hn (.ofAdd (Pi.single i 1)) : ℂ)‖ ^ 2) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∀ (μ : Measure Q) [μ.IsHaarMeasure] (π : SmoothRep.{0, 0, 0} ℂ E),
      IsSquareIntegrableModCenter π.representation μ →
      ∀ (φ : SmoothDual π.representation) (x : π), ∃ a : I → ℝ,
        (∀ i, 0 < a i ∧ a i ^ 2 * ‖(kpCartanNormalizer σ D hn (.ofAdd (Pi.single i 1)) : ℂ)‖ ^ 2 < 1) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ d : I → ℕ,
          ‖φ.val (π.representation (kpPositiveCartan σ (.ofAdd d)) x)‖ ≤ C * ∏ i, a i ^ d i := by
  let := D.topology
  let := D.isTopologicalGroup
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  let := D.locallyCompactSpace
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  intro μ _ π hπ φ x
  obtain ⟨Kx, hx⟩ := π.isSmooth x
  obtain ⟨Kφ, hφ⟩ := φ.property
  obtain ⟨L, hL, hsub, hdata⟩ := exists_kpBlockIwahoriContractions σ D hn _ (Kx ⊓ Kφ).mem_nhds_one
  have hx' : x ∈ fixedVectors π.representation L.toSubgroup :=
    fixedVectors_antitone π.representation (fun _ hg => (hsub hg).1) hx
  have hφ' : φ.val ∈ fixedVectors π.representation.dual L.toSubgroup :=
    fixedVectors_antitone π.representation.dual (fun _ hg => (hsub hg).2) hφ
  let T := kpParabolicTriple σ D hn B₀
  let O := kpOppositeParabolicTriple σ D hn B₀
  have hf : ∀ k ∈ L, ∃ l ∈ L.toSubgroup ⊓ O.U, ∃ b ∈ L.toSubgroup ⊓ T.M,
      ∃ u ∈ L.toSubgroup ⊓ T.U, k = l * b * u := by
    intro k hk
    obtain ⟨⟨l, b, u⟩, h⟩ := (hdata B₀).1.surjective ⟨k, hk⟩
    exact ⟨l.val, l.property, b.val, b.property, u.val, u.property, (congrArg Subtype.val h).symm⟩
  have hw (d : I → ℕ) : IsWeakIwahoriContraction L T.U T.M O.U (kpPositiveCartan σ (.ofAdd d)) := by
    obtain ⟨z, b, he, hp, hm⟩ := kpCartanLattice_dominant σ d
    rw [← show z.val.val = kpPositiveCartan σ (.ofAdd d) from he]
    exact (hdata B₀).2.1 z b hp hm
  let q := fun i : I => kpCartanNormalizer σ D hn (.ofAdd (Pi.single i 1))
  refine exists_weighted_coefficient_bound_of_compression π L hL hf (kpPositiveCartan σ) hw q ?_
    ⟨x, hx'⟩ φ.val hφ'
  intro i
  let g := kpPositiveCartan σ (.ofAdd (Pi.single i 1))
  have hweak := hw (Pi.single i 1)
  have hcomm : ∀ y ∈ T.M, y * g = g * y := by
    obtain ⟨z, _, he, _, _⟩ := kpCartanLattice_dominant σ (Pi.single i 1)
    rw [← show z.val.val = g from he]
    exact fun y hy => congrArg Subtype.val (Subgroup.mem_center_iff.mp z.property ⟨y, hy⟩)
  have hvol := hasGeometricCellVolumes_of_weakContraction μ L g hL T.closed_U hf
    (kpParabolicTriple_unique_factors σ D hn B₀) (center_le_leviPreimage B₀ σ)
    T.normalizes O.normalizes hcomm hweak
  have hq : ‖(q i : ℂ)‖ ^ 2 = (iwahoriIndex L T.U g : ℝ) :=
    norm_closedInverseHalfCharacter_sq hL T.closed_U T.M T.normalizes
      (kpPositiveCartanTorus σ (.ofAdd (Pi.single i 1))) hweak.upper
  have hi : 1 < iwahoriIndex L T.U g := by
    exact_mod_cast (show (1 : ℝ) < (iwahoriIndex L T.U g : ℝ) from (hgt i).trans_eq hq)
  exact hasStrictLocalSpectrum_of_geometricCellVolumes μ L g hi hvol hL π.representation hπ
    (IsWeakIwahoriContraction.compressedAction_pow π.representation π.isSmooth hL hf hweak) _ hq

end Langlands.KazhdanPatterson
