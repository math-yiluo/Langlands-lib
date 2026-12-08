import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.GeometricLength
import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.GaloisOrder
import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.TorusOrder
import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.WeightSupports
import Langlands.GroupScheme.Torus.SplitReflection

/-! # The finite-dimensional optimal cocharacter family -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj BigOperators Matrix

universe u

namespace Langlands.GroupScheme.MatrixRepresentation

open Langlands.Analysis

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  {n : Type} [Fintype n] [DecidableEq n]

local notation "S" => Spec (CommRingCat.of k)
local notation "Cocharacter" => (CommGroupScheme.toGrp (Gm S) ⟶ G)

/-- Every Laurent exponent occurring in the cocharacter orbit is at least `d`. -/
def CocharacterOrbitOrderAtLeast (ρ : MatrixRepresentation G n)
    (χ : Cocharacter) (v : n → k) (d : ℤ) : Prop :=
  ∀ j m, m < d → (ρ.cocharacterOrbitVector χ v j).coeff m = 0

private theorem rationalWeight_cocharacterRows {T : CommGroupScheme S}
    {I : Type u} [Fintype I] [DecidableEq I]
    (coordinates : cocharacterLattice T ≃ₗ[ℤ] (I → ℤ))
    (θ : characterLattice T) (ν : cocharacterLattice T) :
    rationalWeight (fun i => (latticePairing T θ (coordinates.symm (Pi.single i 1)) : ℚ))
      (realWeightCoordinates fun i => (coordinates ν i : ℚ)) = (latticePairing T θ ν : ℝ) := by
  let f := (latticePairing T θ).comp coordinates.symm.toLinearMap
  let z := coordinates ν
  have hz : (∑ i : I, z i • Pi.single i (1 : ℤ)) = z := by
    ext i
    simp [Pi.single_apply]
  have hsum : (∑ i : I, f (Pi.single i 1) * z i) = f z := by
    calc
      _ = ∑ i : I, f (z i • Pi.single i 1) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      _ = f (∑ i : I, z i • Pi.single i 1) := (map_sum f _ _).symm
      _ = f z := congrArg f hz
  rw [rationalWeight_apply]
  simp only [realWeightCoordinates_apply, Rat.cast_intCast]
  have hf : f z = latticePairing T θ ν := by
    change latticePairing T θ (coordinates.symm (coordinates ν)) = _
    rw [LinearEquiv.symm_apply_apply]
  rw [← hf]
  change (∑ i : I, (f (Pi.single i 1) : ℝ) * (z i : ℝ)) = (f z : ℝ)
  exact_mod_cast hsum

/-- Minimization on the realized weight supports gives a positive order bound
and a length attainable by a geometric cocharacter. At that bound and length
there is at most one cocharacter in each maximal torus. -/
private theorem exists_cocharacters_of_minimum_weightSupport [IsAlgClosed k]
    (hG : IsConnectedReductive G) {T : CommGroupScheme S} {i : T.toGrp ⟶ G}
    (hi : IsMaximalSplitTorus i) (ρ : MatrixRepresentation G n) (v : n → k)
    {I J : Type u} [Fintype I] [Fintype J] [DecidableEq I]
    (coordinates : cocharacterLattice T ≃ₗ[ℤ] (I → ℤ)) (A : J → I → ℚ)
    (length : Cocharacter → ℝ)
    (hRep : ∀ χ, ∃ ν : cocharacterLattice T, HomConjugate χ (CommGroupScheme.groupHom ν ≫ i))
    (hLength : ∀ χ ν, HomConjugate χ (CommGroupScheme.groupHom ν ≫ i) →
      length χ = ‖weightMetricVector A (realWeightCoordinates fun j => (coordinates ν j : ℚ))‖)
    (hSeed : ∃ χ, ρ.CocharacterOrbitOrderAtLeast χ v 1) :
    ∃ d : ℕ, 0 < d ∧ ∃ ℓ : ℝ,
      (∃ χ, ρ.CocharacterOrbitOrderAtLeast χ v d ∧ length χ = ℓ) ∧
      ∀ {U : CommGroupScheme S} (j : U.toGrp ⟶ G), IsMaximalTorus j →
        ∀ ν ξ : cocharacterLattice U,
          ρ.CocharacterOrbitOrderAtLeast (CommGroupScheme.groupHom ν ≫ j) v d →
          ρ.CocharacterOrbitOrderAtLeast (CommGroupScheme.groupHom ξ ≫ j) v d →
          length (CommGroupScheme.groupHom ν ≫ j) = ℓ →
          length (CommGroupScheme.groupHom ξ ≫ j) = ℓ → ν = ξ := by
  classical
  let _ : IsAffineHom G.X.hom := hG.isAffineHom
  let _ : Smooth G.X.hom := hG.smooth
  let _ : ConnectedSpace G.X.left := hG.connectedSpace
  obtain ⟨B, w, hBasis⟩ := exists_basis_cocharacterOrbitVector_order_iff hi.1.1 i ρ
  let translate (p : rationalPoints G) := (ρ.rationalMatrix p : Matrix n n k) *ᵥ v
  let support (p : rationalPoints G) : Finset n :=
    Finset.univ.filter fun j => ((B : Matrix n n k) *ᵥ translate p) j ≠ 0
  let rows (j : n) (l : I) := (latticePairing T (w j) (coordinates.symm (Pi.single l 1)) : ℚ)
  let x (z : I → ℤ) := realWeightCoordinates fun j => (z j : ℚ)
  have hBound (p : rationalPoints G) (ν : cocharacterLattice T) (d : ℤ) :
      ρ.CocharacterOrbitOrderAtLeast (CommGroupScheme.groupHom ν ≫ i) (translate p) d ↔
        ∀ j ∈ support p, (d : ℝ) ≤ rationalWeight (rows j) (x (coordinates ν)) := by
    rw [CocharacterOrbitOrderAtLeast, hBasis]
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, rows, x,
      rationalWeight_cocharacterRows]
    exact ⟨fun h j hj => by exact_mod_cast h j hj, fun h j hj => by exact_mod_cast h j hj⟩
  have hFeasible : ∃ s ∈ Set.range support, ∃ y : EuclideanSpace ℝ I,
      ∀ j ∈ s, 0 < rationalWeight (rows j) y := by
    obtain ⟨χ, hχ⟩ := hSeed
    obtain ⟨ν, p, hp⟩ := hRep χ
    have hν : ρ.CocharacterOrbitOrderAtLeast (CommGroupScheme.groupHom ν ≫ i) (translate p) 1 := by
      rw [← hp]
      exact (cocharacterOrbitVector_order_iff_conjugation ρ χ p v 1).mp hχ
    refine ⟨support p, ⟨p, rfl⟩, x (coordinates ν), fun j hj => ?_⟩
    exact lt_of_lt_of_le (by norm_num) ((hBound p ν 1).mp hν j hj)
  obtain ⟨d, hd, ℓ, hMin, hUnique⟩ :=
    exists_integral_weightSupportMinimizers A rows (Set.range support) hFeasible
  refine ⟨d, hd, ℓ, ?_, ?_⟩
  · obtain ⟨_, ⟨p, rfl⟩, z, hz, hl⟩ := hMin
    let ν := coordinates.symm z
    have hzν : coordinates ν = z := coordinates.apply_symm_apply z
    have hν : ρ.CocharacterOrbitOrderAtLeast (CommGroupScheme.groupHom ν ≫ i) (translate p) d :=
      (hBound p ν d).mpr (by simpa only [hzν, Int.cast_natCast] using hz)
    let χ := (CommGroupScheme.groupHom ν ≫ i) ≫ (G.innerIso p).inv
    have hχ : χ ≫ (G.innerIso p).hom = CommGroupScheme.groupHom ν ≫ i := by
      simp [χ]
    refine ⟨χ, (cocharacterOrbitVector_order_iff_conjugation ρ χ p v d).mpr ?_, ?_⟩
    · rw [hχ]
      exact hν
    · rw [hLength χ ν ⟨p, hχ⟩, hzν]
      exact hl
  · intro U j hj ν ξ hν hξ hlν hlξ
    have hjSplit := hj.isMaximalSplitTorus (hj.1.isSplitTorus_of_finiteGaloisSplitting
      torusFiniteGaloisSplitting)
    obtain ⟨p, e, hp⟩ := smoothMaximalSplitTorusConjugacy k G U T j i hjSplit hi
    let eComm : U ≅ T :=
      { hom := Additive.ofMul e.hom
        inv := Additive.ofMul e.inv
        hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
        inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
    let move := cocharacterLattice.congr eComm
    have hMove (θ : cocharacterLattice U) :
        (CommGroupScheme.groupHom θ ≫ j) ≫ (G.innerIso p).hom =
          CommGroupScheme.groupHom (move θ) ≫ i := by
      rw [Category.assoc, hp, ← Category.assoc]
      rfl
    have hCoord (θ : cocharacterLattice U)
        (ho : ρ.CocharacterOrbitOrderAtLeast (CommGroupScheme.groupHom θ ≫ j) v d)
        (hl : length (CommGroupScheme.groupHom θ ≫ j) = ℓ) :
        (∀ l ∈ support p, (d : ℝ) ≤ rationalWeight (rows l) (x (coordinates (move θ)))) ∧
          ‖weightMetricVector A (x (coordinates (move θ)))‖ = ℓ := by
      have ho' : ρ.CocharacterOrbitOrderAtLeast (CommGroupScheme.groupHom (move θ) ≫ i)
          (translate p) d := by
        rw [← hMove θ]
        exact (cocharacterOrbitVector_order_iff_conjugation ρ _ p v d).mp ho
      refine ⟨by simpa only [Int.cast_natCast] using (hBound p (move θ) d).mp ho', ?_⟩
      exact (hLength _ _ ⟨p, hMove θ⟩).symm.trans hl
    obtain ⟨hbν, hnν⟩ := hCoord ν hν hlν
    obtain ⟨hbξ, hnξ⟩ := hCoord ξ hξ hlξ
    exact move.injective (coordinates.injective
      (hUnique (support p) ⟨p, rfl⟩ _ _ hbν hbξ hnν hnξ))

local notation "K" => AlgebraicClosure k
local notation "Upper" => Spec (CommRingCat.of K)
local notation "b" => algebraBaseMap k K
local notation "GK" => Functor.obj (GroupScheme.baseChange b) G
local notation "GeomCocharacter" => (CommGroupScheme.toGrp (Gm Upper) ⟶ GK)

/-- A geometrically contracting direction yields a nonempty family of
contracting cocharacters stable under coefficient transport and conjugation
by their own dynamic parabolics. Each maximal torus contains at most one
member of the family. -/
theorem exists_geometric_optimal_cocharacter_family
    (hG : IsConnectedReductive G) (ρ : MatrixRepresentation G n) (v : n → k)
    (hSeed : ∃ χ : GeomCocharacter, (ρ.baseChange b).CocharacterOrbitOrderAtLeast χ
      (fun j => algebraMap k K (v j)) 1) :
    ∃ Ω : Set GeomCocharacter, Ω.Nonempty ∧
      (∀ χ ∈ Ω, (ρ.baseChange b).CocharacterOrbitOrderAtLeast χ
        (fun j => algebraMap k K (v j)) 1) ∧
      (∀ χ ∈ Ω, ∀ p ∈ (Dynamic.parabolic χ).carrier (Over.mk (𝟙 Upper)),
        χ ≫ ((GK).innerIso p).hom ∈ Ω) ∧
      (∀ χ ∈ Ω, ∀ σ : K ≃ₐ[k] K,
        transportCocharacter b (galoisBaseMap k K σ) (galoisBaseMap_over k K σ) G χ ∈ Ω) ∧
      ∀ {U : CommGroupScheme Upper} (j : U.toGrp ⟶ GK), IsMaximalTorus j →
        ∀ ν ξ : cocharacterLattice U,
          CommGroupScheme.groupHom ν ≫ j ∈ Ω → CommGroupScheme.groupHom ξ ≫ j ∈ Ω → ν = ξ := by
  classical
  obtain ⟨T, i, I, fI, coordinates, J, fJ, A, length, hi, hRep, hLength, hConj, hGal⟩ :=
    exists_geometric_cocharacterLength hG
  let _ : Fintype I := fI
  let _ : Fintype J := fJ
  let ρK := ρ.baseChange b
  let vK (j : n) := algebraMap k K (v j)
  have hGK : IsConnectedReductive GK := hG.baseChange_of_algebraicExtension
  obtain ⟨d, hd, ℓ, hMin, hUnique⟩ :=
    exists_cocharacters_of_minimum_weightSupport hGK hi ρK vK coordinates A length hRep hLength hSeed
  let Ω : Set GeomCocharacter := {χ | ρK.CocharacterOrbitOrderAtLeast χ vK d ∧ length χ = ℓ}
  refine ⟨Ω, hMin, ?_, ?_, ?_, ?_⟩
  · intro χ hχ j m hm
    have hχ' : ρK.CocharacterOrbitOrderAtLeast χ vK d := hχ.1
    exact hχ' j m (hm.trans_le (by exact_mod_cast hd))
  · intro χ hχ p hp
    have h₂ := (cocharacterOrbitVector_order_iff_conjugation ρK
      (χ ≫ ((GK).innerIso p).hom) p⁻¹ vK d).mpr
    have hh : (χ ≫ ((GK).innerIso p).hom) ≫ ((GK).innerIso p⁻¹).hom = χ := by
      rw [Category.assoc, innerIso_inv_hom, Iso.hom_inv_id, Category.comp_id]
    have hp' : p⁻¹ ∈ (Dynamic.parabolic χ).carrier (Over.mk (𝟙 Upper)) :=
      Subgroup.inv_mem _ hp
    refine ⟨h₂ ?_, (hConj (show HomConjugate χ (χ ≫ ((GK).innerIso p).hom) from
      ⟨p, rfl⟩)).symm.trans hχ.2⟩
    rw [hh]
    exact (cocharacterOrbitVector_order_iff_parabolic ρK χ p⁻¹ hp' vK d).mp hχ.1
  · intro χ hχ σ
    exact ⟨(cocharacterOrbitVector_order_iff_galoisTransport ρ χ v σ d).mpr hχ.1,
      (hGal σ χ).trans hχ.2⟩
  · intro U j hj ν ξ hν hξ
    exact hUnique j hj ν ξ hν.1 hξ.1 hν.2 hξ.2

end Langlands.GroupScheme.MatrixRepresentation
