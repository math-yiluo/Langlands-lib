import Langlands.Endoscopy.LieKernel.AmbientExponential
import Langlands.Endoscopy.LieKernel.CartanExponentialProof
import Langlands.Endoscopy.Tempered.ExponentialHaarProof
import Langlands.Endoscopy.Weighted.LocalExponential.CoordinateGraph
import Langlands.Endoscopy.Weighted.LocalExponential.SmallBall
import Langlands.Endoscopy.Weighted.LocalExponential.LocalRadius
import Langlands.Endoscopy.Weighted.LocalExponential.Residue
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.GroupScheme.Lie.ConjugationSemisimple
import Langlands.GroupScheme.Lie.GroupAlgebraCoordinates
import Langlands.GroupScheme.Lie.FiniteDimensional
import Langlands.GroupScheme.Rational.MatrixEntryBoundedCompactness
import Langlands.BaseChange.FiniteAlgebraAnalyticNorm
import Langlands.Analysis.UltrametricMatrixPower

/-! # The exponential Haar factor at the identity: proof -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite

universe u

namespace Langlands.GroupScheme.Lie

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]

/-- A closed linear embedding whose universal matrix coefficients generate the coordinate
algebra. -/
theorem exists_generating_representation [LocallyOfFiniteType G.X.hom] :
    ∃ (N : ℕ) (ρ : MatrixRepresentation G (Fin N)), IsClosedSubgroup ρ ∧
      Algebra.adjoin (CommRingCat.of k)
        (Set.range fun p : Fin N × Fin N => representationCoefficients G ρ p.1 p.2) = ⊤ := by
  classical
  obtain ⟨s, hs⟩ := (coordinateAlgebraFiniteType G).out
  let e := AffineLinearEmbedding.corepresentableBy G (coordinateIso G)
  let : Field (CommRingCat.of k) := inferInstanceAs (Field k)
  let := (AffineLinearEmbedding.bialgebra e).toCoalgebra
  obtain ⟨N, M, hcomul, hcounit, hspan⟩ :=
    AffineLinearEmbedding.exists_matrix_coefficients (K := CommRingCat.of k)
      (B := coordinateAlgebra G) s
  let ρ₀ : MatrixRepresentation (AffineLinearEmbedding.model G (coordinateIso G)) (Fin N) :=
    AffineLinearEmbedding.toGLHom e M hcomul hcounit
  let ρ := MatrixRepresentation.restrict ρ₀
    (AffineLinearEmbedding.modelIso G (coordinateIso G)).inv
  have hM : representationCoefficients G ρ = M := by
    ext i j
    change ρ.affineMatrix (coordinateAlgebra G) (universalPoint G) i j = M i j
    rw [MatrixRepresentation.affineMatrix_restrict,
      Chevalley.modelIso_inv_hom_hom (coordinateIso G)]
    have hu : universalPoint G = (coordinateIso G).hom := by
      simp [universalPoint, pointCoordinates]
      exact Category.id_comp _
    rw [hu, Iso.hom_inv_id]
    change GeneralLinear.affinePointsEquiv (Fin N) (CommRingCat.of k)
      (coordinateAlgebra G) ((𝟙 _) ≫ ρ₀.hom.hom) i j = _
    erw [Corepresented.groupSchemeMap_affinePoints,
      Corepresented.affinePointsEquiv_apply, algSpec.fullyFaithful.preimage_id]
    change (e.homEquiv.symm (e.homEquiv (𝟙 (coordinateAlgebra G)))).hom (M i j) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hgen : Algebra.adjoin (CommRingCat.of k)
      (Set.range fun p : Fin N × Fin N => M p.1 p.2) = ⊤ := by
    rw [eq_top_iff, ← hs]
    exact Algebra.adjoin_le fun b hb => Algebra.span_le_adjoin _ _ (hspan hb)
  refine ⟨N, ρ, ?_, by rw [hM]; exact hgen⟩
  have hmodel := AffineLinearEmbedding.isClosedSubgroup_toGLHom e M hcomul hcounit hgen
  have : IsIso (AffineLinearEmbedding.modelIso G (coordinateIso G)).inv.hom.hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map
      (AffineLinearEmbedding.modelIso G (coordinateIso G)).inv.hom.hom))
  have : IsClosedImmersion (AffineLinearEmbedding.toGLHom e M hcomul hcounit).hom.hom.left :=
    hmodel
  change IsClosedImmersion
    ((AffineLinearEmbedding.modelIso G (coordinateIso G)).inv.hom.hom.left ≫
      (AffineLinearEmbedding.toGLHom e M hcomul hcounit).hom.hom.left)
  infer_instance

end Langlands.GroupScheme.Lie

namespace Langlands.Endoscopy.LieKernel.AmbientExponentialProof

open _root_.Filter _root_.Topology NormedSpace
open scoped _root_.CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.MatrixRepresentation
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.LocalExp
open Langlands.Endoscopy.Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology

open private Langlands.Endoscopy.Weighted.LocalExp.exp_tail_bound from
  Langlands.Endoscopy.Weighted.LocalExponential.SmallBall
open private Langlands.Endoscopy.Weighted.LocalExp.leibniz_iterate from
  Langlands.Endoscopy.Weighted.LocalExponential.CoordinateSeries
open private Langlands.Endoscopy.Weighted.LocalExp.coordinates
  Langlands.Endoscopy.Weighted.LocalExp.coordinates_entry
  Langlands.Endoscopy.Weighted.LocalExp.divided_power_entry
  Langlands.Endoscopy.Weighted.LocalExp.quotient_entry
  Langlands.Endoscopy.Weighted.LocalExp.hasSum_entries from
  Langlands.Endoscopy.Weighted.LocalExponential.CoordinateGraph

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Isometry

variable {K : Type*} [NontriviallyNormedField K] [CharZero K]
  {A : Type*} [NormedRing A] [NormedAlgebra K A] [CompleteSpace A] [IsUltrametricDist A]
  {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hb : ∀ n : ℕ, R ^ (n - 1) ≤ ‖(n.factorial : K)‖)
include hR hR1 hb

/-- On the open ball of the sharp radius the exponential preserves distances. -/
theorem norm_exp_sub_exp {x y : A} (hx : ‖x‖ < R) (hy : ‖y‖ < R) :
    ‖exp x - exp y‖ = ‖x - y‖ := by
  by_cases hxy : x = y
  · simp [hxy]
  have hs : max ‖x‖ ‖y‖ < R := max_lt hx hy
  have h := Langlands.Endoscopy.Weighted.LocalExp.exp_tail_bound hR hR1 hb (le_max_left ‖x‖ ‖y‖) (le_max_right ‖x‖ ‖y‖) hs
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hlt : ‖(exp x - 1 - x) - (exp y - 1 - y)‖ < ‖x - y‖ :=
    h.trans_lt (mul_lt_of_lt_one_left hpos ((div_lt_one hR).mpr hs))
  have he : exp x - exp y = (x - y) + ((exp x - 1 - x) - (exp y - 1 - y)) := by abel
  rw [he, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]

/-- On the open ball of the sharp radius, `exp x` is as far from `1` as `x` is from `0`. -/
theorem norm_exp_sub_one {x : A} (hx : ‖x‖ < R) : ‖exp x - 1‖ = ‖x‖ := by
  have h := norm_exp_sub_exp hR hR1 hb hx (show ‖(0 : A)‖ < R by simpa using hR)
  rwa [exp_zero, sub_zero] at h

end Isometry

section Coordinates

open scoped Matrix.Norms.Elementwise

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] [NonarchimedeanRing K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  {N : ℕ} {ρ : MatrixRepresentation G (Fin N)}
  (hgen : Algebra.adjoin (CommRingCat.of K)
    (Set.range fun p : Fin N × Fin N => representationCoefficients G ρ p.1 p.2) = ⊤)

attribute [local instance] Langlands.UltrametricMatrix.isUltrametricDist

/-- Over an ultrametric field the entrywise sup norm makes square matrices a normed ring. -/
local instance supRing (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] (n : ℕ) :
    NormedRing (Matrix (Fin n) (Fin n) K) :=
  { (Matrix.normedAddCommGroup : NormedAddCommGroup (Matrix (Fin n) (Fin n) K)),
    (inferInstance : Ring (Matrix (Fin n) (Fin n) K)) with
    norm_mul_le := Langlands.UltrametricMatrix.norm_mul_le }

/-- The entrywise sup norm is a normed algebra norm. -/
local instance supAlgebra (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] (n : ℕ) :
    NormedAlgebra K (Matrix (Fin n) (Fin n) K) :=
  { (inferInstance : Algebra K (Matrix (Fin n) (Fin n) K)) with
    norm_smul_le := fun c X => (norm_smul c X).le }

omit [IsUltrametricDist K] [CompleteSpace K] in
include hgen in
/-- Summable divided powers on the generating coefficients give summable divided powers on
the whole coordinate algebra. -/
theorem summable_of_generators (X : Space G)
    (h : ∀ i j, Summable fun m : ℕ => ((m.factorial : K)⁻¹ • ρ.kernelDifferential K X ^ m) i j)
    (c : coordinateAlgebra G) :
    Summable fun m : ℕ => (m.factorial : K)⁻¹ *
      coordinateOrigin G (((translationDerivation G X.toMul).toLinearMap ^ m) c) := by
  have hc : c ∈ Algebra.adjoin (CommRingCat.of K)
      (Set.range fun p : Fin N × Fin N => representationCoefficients G ρ p.1 p.2) := by
    rw [hgen]; exact Algebra.mem_top
  induction hc using Algebra.adjoin_induction with
  | mem c hc =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hc
    exact (h i j).congr fun m => (Langlands.Endoscopy.Weighted.LocalExp.divided_power_entry X ρ i j m).symm
  | algebraMap r =>
    apply summable_of_ne_finset_zero (s := {0})
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hm)
    rw [pow_succ, Module.End.mul_apply]
    simp
  | add a b _ _ ha hb => exact (ha.add hb).congr fun m => by simp only [map_add, mul_add]
  | mul a b _ _ ha hb =>
    refine (summable_sum_mul_antidiagonal_of_summable_mul (α := K)
      (Summable.mul_of_nonarchimedean (R := K) ha hb)).congr fun n => ?_
    symm
    rw [Langlands.Endoscopy.Weighted.LocalExp.leibniz_iterate, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hn := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [map_nsmul, nsmul_eq_mul, map_mul, ← hn, Nat.cast_add_choose, hn]
    field_simp [n.factorial_ne_zero]

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [NonarchimedeanRing K] in
include hgen in
/-- Two rational points with the same matrix in a generating representation are equal. -/
theorem rational_injective {g h : rationalPoints G}
    (he : (ρ.rationalMatrix g).val = (ρ.rationalMatrix h).val) : g = h := by
  apply (Langlands.Endoscopy.Weighted.LocalExp.coordinates G).injective
  apply AlgHom.ext_of_adjoin_eq_top hgen
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact (Langlands.Endoscopy.Weighted.LocalExp.coordinates_entry g ρ i j).trans
    ((congrArg (fun M => M i j) he).trans (Langlands.Endoscopy.Weighted.LocalExp.coordinates_entry h ρ i j).symm)

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
include hgen in
/-- A rational point whose matrix in a generating representation is the exponential of the
image of zero is the identity. -/
theorem eq_one_of_matrix_eq_exp_zero {g : rationalPoints G}
    (h : (ρ.rationalMatrix g).val = exp (ρ.kernelDifferential K 0)) : g = 1 := by
  apply rational_injective hgen
  rw [h, map_zero, exp_zero, map_one, Units.val_one]

variable {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hb : ∀ n : ℕ, R ^ (n - 1) ≤ ‖(n.factorial : K)‖)

include hgen hR hR1 hb in
/-- A Lie algebra element that is small in a generating representation has a Lie exponential,
whose matrix there is the matrix exponential. -/
theorem exists_exp {X : Space G} (hX : ‖ρ.kernelDifferential K X‖ < R) :
    ∃ g, IsLieExponential G X g ∧
      (ρ.rationalMatrix g).val = exp (ρ.kernelDifferential K X) := by
  have hs := expSeries_hasSum_exp_of_mem_ball' _ (mem_exp_ball hR hR1 hb hX)
  have hc := summable_of_generators hgen X fun i j => (Langlands.Endoscopy.Weighted.LocalExp.hasSum_entries.mp hs i j).summable
  obtain ⟨g, hg, -⟩ := exists_rational_exp X fun n ρ' => by
    refine Pi.summable.mpr fun i => Pi.summable.mpr fun j => ?_
    exact (hc (ρ'.coordinateMatrix i j)).congr fun m => Langlands.Endoscopy.Weighted.LocalExp.divided_power_entry X ρ' i j m
  exact ⟨g, hg, (hg N ρ).unique hs⟩

include hgen hR hR1 hb in
/-- A rational point that is close to `1` in a generating representation is the Lie
exponential of an element that is small there. -/
theorem exists_log {p : ℕ} [Fact p.Prime] (hp : ‖(p : K)‖ < 1) (g : rationalPoints G)
    (hg : ‖(ρ.rationalMatrix g).val - 1‖ < R) :
    ∃ X : Space G, ‖ρ.kernelDifferential K X‖ < R ∧ IsLieExponential G X g := by
  obtain ⟨x, hx, hex⟩ := exists_exp_of_norm_sub_lt hR hR1 hb _ hg
  let t : ℕ → K := fun m => (p : K) ^ m
  let e : ℕ → coordinateAlgebra G →ₐ[K] K := fun m => Langlands.Endoscopy.Weighted.LocalExp.coordinates G (g ^ (p ^ m))
  have ht : Tendsto t atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp
  have hne (m : ℕ) : t m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hmat (m : ℕ) : (ρ.rationalMatrix (g ^ (p ^ m))).val = exp x ^ (p ^ m) := by
    rw [map_pow, Units.val_pow_eq_pow_val, hex]
  have hlim : Tendsto (fun m => (t m)⁻¹ • ((ρ.rationalMatrix (g ^ (p ^ m))).val - 1))
      atTop (𝓝 x) := by
    simpa only [hmat] using exp_scaled_limit hR hR1 hb hx hp
  have hq : ∀ c, ∃ y, Tendsto (fun m => (t m)⁻¹ * (e m c - coordinateOrigin G c))
      atTop (𝓝 y) := by
    intro c
    have hc : c ∈ Algebra.adjoin (CommRingCat.of K)
        (Set.range fun p : Fin N × Fin N => representationCoefficients G ρ p.1 p.2) := by
      rw [hgen]; exact Algebra.mem_top
    induction hc using Algebra.adjoin_induction with
    | mem c hc =>
      obtain ⟨⟨i, j⟩, rfl⟩ := hc
      exact ⟨x i j, (tendsto_entries.mp hlim i j).congr fun m =>
        (Langlands.Endoscopy.Weighted.LocalExp.quotient_entry (g ^ (p ^ m)) (t m) ρ i j).symm⟩
    | algebraMap r =>
      refine ⟨0, tendsto_const_nhds.congr fun m => ?_⟩
      rw [(e m).commutes, (coordinateOrigin G).commutes, sub_self, mul_zero]
    | add a b _ _ ha hb =>
      obtain ⟨y, hy⟩ := ha
      obtain ⟨z, hz⟩ := hb
      exact ⟨y + z, (hy.add hz).congr fun m => by simp only [map_add]; ring⟩
    | mul a b _ _ ha hb =>
      obtain ⟨y, hy⟩ := ha
      obtain ⟨z, hz⟩ := hb
      have hb' : Tendsto (fun m => e m b) atTop (𝓝 (coordinateOrigin G b)) := by
        have h0 := (ht.mul hz).add_const (coordinateOrigin G b)
        rw [zero_mul, zero_add] at h0
        exact h0.congr fun m => by
          rw [← mul_assoc, mul_inv_cancel₀ (hne m), one_mul, sub_add_cancel]
      refine ⟨y * coordinateOrigin G b + coordinateOrigin G a * z,
        ((hy.mul hb').add (hz.const_mul _)).congr fun m => ?_⟩
      simp only [map_mul]
      ring
  choose y hy using hq
  have hl : ∀ n (ρ' : MatrixRepresentation G (Fin n)), ∃ z,
      Tendsto (fun m => (t m)⁻¹ • ((ρ'.rationalMatrix (g ^ (p ^ m))).val - 1))
        atTop (𝓝 z) := fun n ρ' =>
    ⟨fun i j => y (ρ'.coordinateMatrix i j), tendsto_entries.mpr fun i j =>
      (hy _).congr fun m => Langlands.Endoscopy.Weighted.LocalExp.quotient_entry (g ^ (p ^ m)) (t m) ρ' i j⟩
  obtain ⟨X, hX⟩ := exists_tangent_limit (fun m => g ^ (p ^ m)) t ht hne hl
  have hXx : ρ.kernelDifferential K X = x := tendsto_nhds_unique (hX N ρ) hlim
  have hXR : ‖ρ.kernelDifferential K X‖ < R := hXx ▸ hx
  obtain ⟨g', hg', hm'⟩ := exists_exp hgen hR hR1 hb hXR
  refine ⟨X, hXR, ?_⟩
  have hgg : g' = g := rational_injective hgen (by rw [hm', hXx, hex])
  exact hgg ▸ hg'

include hR hR1 hb in
/-- In a representation where `X` is small, the matrix of a Lie exponential of `X` is the
matrix exponential. -/
theorem matrix_eq_exp {X : Space G} {g : rationalPoints G}
    (hX : ‖ρ.kernelDifferential K X‖ < R) (hg : IsLieExponential G X g) :
    (ρ.rationalMatrix g).val = exp (ρ.kernelDifferential K X) :=
  (hg N ρ).unique (expSeries_hasSum_exp_of_mem_ball' _ (mem_exp_ball hR hR1 hb hX))

omit [IsUltrametricDist K] [CharZero K] [NonarchimedeanRing K] in
/-- In a representation with injective differential, the differential is a topological
embedding of the Lie algebra with its module topology. -/
theorem isEmbedding_kernelDifferential [LocallyOfFiniteType G.X.hom] (hρ : Mono ρ.hom.hom) :
    letI : TopologicalSpace (Space G) := moduleTopology K (Space G)
    Topology.IsEmbedding (ρ.kernelDifferential K) := by
  let : TopologicalSpace (Space G) := moduleTopology K (Space G)
  have : IsModuleTopology K (Space G) := ⟨rfl⟩
  have : IsModuleTopology K (Matrix (Fin N) (Fin N) K) :=
    inferInstanceAs (IsModuleTopology K (Fin N → Fin N → K))
  have : IsTopologicalAddGroup (Space G) := IsModuleTopology.isTopologicalAddGroup K _
  have hd : Continuous (ρ.kernelDifferential K) := IsModuleTopology.continuous_of_linearMap _
  have hdi : Function.Injective (ρ.kernelDifferential K) := kernelDifferential_injective ρ hρ
  have : T2Space (Space G) := T2Space.of_injective_continuous hdi hd
  exact (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hdi)).isEmbedding

include hgen hR hR1 hb in
/-- The exponential chart of a closed generating representation: on the elements whose
differential is smaller than `R`, the Lie exponential is a homeomorphism onto the rational
points whose matrix is within `R` of `1`. -/
theorem exists_chart [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hρ : IsClosedSubgroup ρ) {p : ℕ} [Fact p.Prime]
    (hp : ‖(p : K)‖ < 1) :
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology K G.X
    letI : TopologicalSpace (Space G) := moduleTopology K (Space G)
    ∃ e : OpenPartialHomeomorph (Space G) (rationalPoints G),
      e.source = {X | ‖ρ.kernelDifferential K X‖ < R} ∧
      e.target = {g | ‖(ρ.rationalMatrix g).val - 1‖ < R} ∧
      ∀ X ∈ e.source, IsLieExponential G X (e X) ∧
        (ρ.rationalMatrix (e X)).val = exp (ρ.kernelDifferential K X) := by
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology K G.X
  let : TopologicalSpace (Space G) := moduleTopology K (Space G)
  classical
  let d := ρ.kernelDifferential K
  let r : rationalPoints G → Matrix (Fin N) (Fin N) K := fun g => (ρ.rationalMatrix g).val
  have hde : Topology.IsEmbedding d := isEmbedding_kernelDifferential hρ.mono_overHom
  have hd : Continuous d := hde.continuous
  have hdi : Function.Injective d := kernelDifferential_injective ρ hρ.mono_overHom
  have hρe := ρ.isClosedEmbedding_rationalMatrix hρ
  have hre : Topology.IsEmbedding r := Units.isOpenEmbedding_val.isEmbedding.comp hρe.isEmbedding
  have hr : Continuous r := hre.continuous
  have hexp (X : Space G) : ∃ g, ‖d X‖ < R → IsLieExponential G X g ∧ r g = exp (d X) := by
    by_cases hX : ‖d X‖ < R
    · obtain ⟨g, hg, hm⟩ := exists_exp hgen hR hR1 hb hX
      exact ⟨g, fun _ => ⟨hg, hm⟩⟩
    · exact ⟨1, fun h => absurd h hX⟩
  choose E hE using hexp
  have hlog (g : rationalPoints G) :
      ∃ X, ‖r g - 1‖ < R → ‖d X‖ < R ∧ IsLieExponential G X g := by
    by_cases hg : ‖r g - 1‖ < R
    · obtain ⟨X, hX, hXg⟩ := exists_log hgen hR hR1 hb hp g hg
      exact ⟨X, fun _ => ⟨hX, hXg⟩⟩
    · exact ⟨0, fun h => absurd h hg⟩
  choose L hL using hlog
  let S : Set (Space G) := {X | ‖d X‖ < R}
  let T : Set (rationalPoints G) := {g | ‖r g - 1‖ < R}
  have hS : IsOpen S := isOpen_lt (continuous_norm.comp hd) continuous_const
  have hT : IsOpen T := isOpen_lt (continuous_norm.comp (hr.sub continuous_const)) continuous_const
  have hEr : ∀ X ∈ S, r (E X) = exp (d X) := fun X hX => (hE X hX).2
  have hLr : ∀ g ∈ T, r g = exp (d (L g)) := fun g hg =>
    matrix_eq_exp hR hR1 hb (hL g hg).1 (hL g hg).2
  have hmapT : ∀ g ∈ T, L g ∈ S := fun g hg => (hL g hg).1
  have hmapS : ∀ X ∈ S, E X ∈ T := fun X hX => by
    change ‖r (E X) - 1‖ < R
    rw [hEr X hX, norm_exp_sub_one hR hR1 hb hX]
    exact hX
  have hleft : ∀ X ∈ S, L (E X) = X := fun X hX => by
    have h1 := hLr _ (hmapS X hX)
    rw [hEr X hX] at h1
    have h2 := norm_exp_sub_exp hR hR1 hb (hmapT _ (hmapS X hX)) hX
    rw [← h1, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at h2
    exact hdi h2
  have hright : ∀ g ∈ T, E (L g) = g := fun g hg =>
    rational_injective hgen (show r (E (L g)) = r g by rw [hEr _ (hmapT g hg), ← hLr g hg])
  have hexpc : ContinuousOn (fun x : Matrix (Fin N) (Fin N) K => exp x) (Metric.ball 0 R) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy hyx => ?_⟩
    rw [dist_eq_norm, norm_exp_sub_exp hR hR1 hb (mem_ball_zero_iff.mp hy)
      (mem_ball_zero_iff.mp hx), ← dist_eq_norm]
    exact hyx
  have hEc : ContinuousOn E S := by
    rw [hre.isInducing.continuousOn_iff]
    refine (hexpc.comp hd.continuousOn fun X hX => mem_ball_zero_iff.mpr hX).congr
      fun X hX => hEr X hX
  have hdist : ∀ g ∈ T, ∀ g' ∈ T, dist (d (L g')) (d (L g)) = dist (r g') (r g) :=
    fun g hg g' hg' => by
      rw [dist_eq_norm, dist_eq_norm, hLr g hg, hLr g' hg',
        norm_exp_sub_exp hR hR1 hb (hmapT g' hg') (hmapT g hg)]
  have hLc : ContinuousOn L T := by
    rw [hde.isInducing.continuousOn_iff]
    intro g hg
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.tendsto_nhds.mp (hr.tendsto g) ε hε),
      self_mem_nhdsWithin] with g' h1 h2
    rw [Function.comp_apply, Function.comp_apply, hdist g hg g' h2]
    exact h1
  exact ⟨⟨⟨⟨E, L, S, T, hmapS, hmapT, hleft, hright⟩, hEc, hLc⟩, hS, hT⟩, rfl, rfl,
    fun X hX => hE X hX⟩

end Coordinates

section Measures

open MeasureTheory

/-- In a proper ultrametric space a compact subset of an open set lies in a compact open
subset of it. -/
theorem exists_isCompact_isOpen_between {Y : Type*} [PseudoMetricSpace Y] [IsUltrametricDist Y]
    [ProperSpace Y] {C W : Set Y} (hC : IsCompact C) (hW : IsOpen W) (hCW : C ⊆ W) :
    ∃ U, IsOpen U ∧ IsCompact U ∧ C ⊆ U ∧ U ⊆ W := by
  have h : ∀ x ∈ W, ∃ ε > 0, Metric.closedBall x ε ⊆ W := fun x hx => by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hW x hx
    exact ⟨ε / 2, half_pos hε, (Metric.closedBall_subset_ball (half_lt_self hε)).trans hb⟩
  choose! ε hε hεW using h
  obtain ⟨t, htC, hcov⟩ := hC.elim_nhds_subcover (fun x => Metric.closedBall x (ε x))
    fun x hx => Metric.closedBall_mem_nhds x (hε x (hCW hx))
  exact ⟨⋃ x ∈ t, Metric.closedBall x (ε x), isOpen_biUnion fun x hx =>
      IsUltrametricDist.isOpen_closedBall x (hε x (hCW (htC x hx))).ne',
    t.isCompact_biUnion fun x _ => isCompact_closedBall x (ε x), hcov,
    Set.iUnion₂_subset fun x hx => hεW x (hCW (htC x hx))⟩

/-- Two regular measures that correspond under a chart on the compact open subsets of an
open set `V` in its source correspond on all open subsets of `V`. -/
theorem measure_image_eq_of_compact_open {Y Γ : Type*} [PseudoMetricSpace Y]
    [IsUltrametricDist Y] [ProperSpace Y] [MeasurableSpace Y] [TopologicalSpace Γ]
    [MeasurableSpace Γ] (n : Measure Y) [n.Regular] (m : Measure Γ) [m.Regular]
    (e : OpenPartialHomeomorph Y Γ) {V : Set Y} (hV : V ⊆ e.source)
    (h : ∀ U ⊆ V, IsOpen U → IsCompact U → m (e '' U) = n U) {W : Set Y} (hW : IsOpen W)
    (hWV : W ⊆ V) : m (e '' W) = n W := by
  have hWs : W ⊆ e.source := hWV.trans hV
  apply le_antisymm
  · rw [(e.isOpen_image_of_subset_source hW hWs).measure_eq_iSup_isCompact m]
    refine iSup₂_le fun C hC => iSup_le fun hCc => ?_
    have hCt : C ⊆ e.target :=
      hC.trans (Set.image_subset_iff.mpr fun x hx => e.map_source (hWs hx))
    have hC'c : IsCompact (e.symm '' C) :=
      hCc.image_of_continuousOn (e.continuousOn_symm.mono hCt)
    have hC'W : e.symm '' C ⊆ W := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hC hy
      rw [e.left_inv (hWs hx)]
      exact hx
    obtain ⟨U, hUo, hUc, hCU, hUW⟩ := exists_isCompact_isOpen_between hC'c hW hC'W
    calc m C ≤ m (e '' U) := measure_mono fun y hy =>
          ⟨e.symm y, hCU ⟨y, hy, rfl⟩, e.right_inv (hCt hy)⟩
      _ = n U := h U (hUW.trans hWV) hUo hUc
      _ ≤ n W := measure_mono hUW
  · rw [hW.measure_eq_iSup_isCompact n]
    refine iSup₂_le fun C hC => iSup_le fun hCc => ?_
    obtain ⟨U, hUo, hUc, hCU, hUW⟩ := exists_isCompact_isOpen_between hCc hW hC
    calc n C ≤ n U := measure_mono hCU
      _ = m (e '' U) := (h U (hUW.trans hWV) hUo hUc).symm
      _ ≤ m (e '' W) := measure_mono (Set.image_mono hUW)

end Measures

end Langlands.Endoscopy.LieKernel.AmbientExponentialProof

namespace Langlands.Endoscopy.LieKernel

open _root_.Topology MeasureTheory MeasureTheory.Measure NormedSpace
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.Endoscopy.Weighted
  Langlands.Endoscopy.Weighted.RationalLie Langlands.Endoscopy.Weighted.LocalExp
open Langlands.AlgebraicGeometry.PointTopology Langlands.CharZeroLocalField
open scoped _root_.CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
  Langlands.Endoscopy.Weighted.RationalLie Instances NNReal ENNReal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1600000 in
open AmbientExponentialProof in
/-- For every Haar measure on the rational points and every additive Haar measure on the Lie
algebra there is exactly one positive scale making the exponential match them near zero. -/
theorem ambientExponentialExists : AmbientExponentialExistsStatement.{u} := by
  intro F _ _ _ _ _ G _ _ _ dg dX hdX
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let := rationalPoint_t2Space F G
  let := rationalPoint_locallyCompactSpace F G
  obtain ⟨-, -, hLC⟩ := CartanExponentialProof.lie_top (G := G)
  refine existsUnique_of_exists_of_unique ?_ ?_
  · let := LocalGalois.localNormedField F
    let := LocalGalois.localNormedField_ultrametric F
    let := LocalGalois.localNormedField_complete F
    let := local_nonarchimedean F
    let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
    obtain ⟨N, ρ, hρ, hgen⟩ := exists_generating_representation G
    let := supRing F N
    let := supAlgebra F N
    let : IsUltrametricDist (Matrix (Fin N) (Fin N) F) :=
      Langlands.UltrametricMatrix.isUltrametricDist
    have : Fact (residueChar F).Prime := ⟨residueChar_prime F⟩
    obtain ⟨R, hR, hR1, hRp⟩ := exists_radius F
    have hp := residue_norm_lt_one F
    have hb := factorial_bound (norm_nat_lt_one hp) hR hR1.le hRp
    obtain ⟨e, hsrc, -, he⟩ := exists_chart hgen hR hR1.le hb hρ hp
    have hmono : Mono ρ.hom.hom := hρ.mono_overHom
    let d := ρ.kernelDifferential F
    have hde : Topology.IsEmbedding d := isEmbedding_kernelDifferential hmono
    have hdi : Function.Injective d := kernelDifferential_injective ρ hmono
    let Y := LinearMap.range d
    let : MeasurableSpace Y := borel Y
    have : BorelSpace Y := ⟨rfl⟩
    have : CompleteSpace Y := FiniteDimensional.complete F Y
    have : ProperSpace Y := FiniteDimensional.proper F Y
    let φ := LinearEquiv.ofInjective d hdi
    have hφ (X : Space G) : (φ X : Matrix (Fin N) (Fin N) F) = d X :=
      LinearEquiv.ofInjective_apply d X
    have hφs (y : Y) : d (φ.symm y) = y := by rw [← hφ, φ.apply_symm_apply]
    have h1 : Continuous φ := Topology.IsInducing.subtypeVal.continuous_iff.mpr (by
      convert hde.continuous using 1
      funext X
      exact hφ X)
    have h2 : Continuous φ.symm := hde.isInducing.continuous_iff.mpr (by
      convert continuous_subtype_val using 1
      funext y
      exact hφs y)
    let Ψ : Space G ≃ₜ Y := ⟨φ.toEquiv, h1, h2⟩
    have : dX.IsAddHaarMeasure := hdX
    have : dg.val.IsHaarMeasure := dg.property
    have hν : (dX.map φ).IsAddHaarMeasure := AddEquiv.isAddHaarMeasure_map dX φ.toAddEquiv h1 h2
    let e' := Ψ.symm.transOpenPartialHomeomorph e
    let ρ' : rationalPoints G →* Matrix (Fin N) (Fin N) F :=
      (Units.coeHom _).comp ρ.rationalMatrix
    have h0 : (0 : Space G) ∈ e.source := by
      rw [hsrc]
      change ‖d 0‖ < R
      rw [d.map_zero, norm_zero]
      exact hR
    have he0 : e 0 = 1 := eq_one_of_matrix_eq_exp_zero hgen (he 0 h0).2
    have hΨ (y : Y) : Ψ.symm y = φ.symm y := rfl
    have he' (y : Y) : e' y = e (φ.symm y) := by
      rw [Homeomorph.transOpenPartialHomeomorph_apply, Function.comp_apply, hΨ]
    have hes (y : Y) : y ∈ e'.source ↔ φ.symm y ∈ e.source := by
      rw [Homeomorph.transOpenPartialHomeomorph_source, Set.mem_preimage, hΨ]
    have h0' : (0 : Y) ∈ e'.source := (hes 0).mpr (by rw [φ.symm.map_zero]; exact h0)
    have he0' : e' 0 = 1 := by rw [he', φ.symm.map_zero, he0]
    have hrep : ∀ y ∈ e'.source, ρ' (e' y) = exp ((Submodule.subtypeL Y) y) := fun y hy => by
      rw [he']
      change (ρ.rationalMatrix (e (φ.symm y))).val = exp (y : Matrix (Fin N) (Fin N) F)
      rw [(he _ ((hes y).mp hy)).2, hφs]
    let L := IsUltrametricDist.closedBall_openAddSubgroup Y hR
    obtain ⟨c, hc, V, hV, hVs, hm⟩ := Tempered.exponentialLeftHaar dg.val (dX.map φ)
      (Submodule.subtypeL Y) ρ' e' L.toAddSubgroup Topology.IsEmbedding.subtypeVal h0' he0'
      hrep L.isOpen (isCompact_closedBall (0 : Y) R)
    have hmeas : ∀ U ⊆ V, IsOpen U → IsCompact U → (c • dg.val) (e' '' U) = (dX.map φ) U :=
      fun U hUV hUo hUc => by
        have hf1 : (c • dg.val) (e' '' U) ≠ ∞ :=
          (hUc.image_of_continuousOn (e'.continuousOn.mono (hUV.trans hVs))).measure_lt_top.ne
        exact (ENNReal.toReal_eq_toReal_iff' hf1 hUc.measure_lt_top.ne).mp (hm U hUV hUo hUc)
    have hac : ENNReal.ofReal ((c : ℝ)⁻¹) * (c : ℝ≥0∞) = 1 := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (inv_nonneg.mpr c.coe_nonneg),
        inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr hc.ne'), ENNReal.ofReal_one]
    have hsub : φ ⁻¹' interior V ⊆ e.source := fun X hX => by
      have h := (hes _).mp (hVs (interior_subset hX))
      rwa [φ.symm_apply_apply] at h
    refine ⟨(c : ℝ)⁻¹, inv_pos.mpr (NNReal.coe_pos.mpr hc), φ ⁻¹' interior V,
      isOpen_interior.preimage h1, ?_, fun X hX => ⟨e X, (he X (hsub hX)).1, fun g hg =>
        CartanExponentialProof.lieExponential_unique hg (he X (hsub hX)).1⟩, ?_⟩
    · change φ 0 ∈ interior V
      rw [φ.map_zero]
      exact mem_interior_iff_mem_nhds.mpr hV
    intro W hW hWo _
    have hset : {g : rationalPoints G | ∃ X ∈ W, IsLieExponential G X g} = e '' W := by
      ext g
      constructor
      · rintro ⟨X, hXW, hXg⟩
        exact ⟨X, hXW, CartanExponentialProof.lieExponential_unique (he X (hsub (hW hXW))).1 hXg⟩
      · rintro ⟨X, hXW, rfl⟩
        exact ⟨X, hXW, (he X (hsub (hW hXW))).1⟩
    have hWY : IsOpen (φ.symm ⁻¹' W) := hWo.preimage h2
    have hWYV : φ.symm ⁻¹' W ⊆ V := fun y hy => by
      have h := hW hy
      change φ (φ.symm y) ∈ interior V at h
      rw [φ.apply_symm_apply] at h
      exact interior_subset h
    have key := measure_image_eq_of_compact_open (dX.map φ) (c • dg.val) e' hVs hmeas hWY hWYV
    have himg : e' '' (φ.symm ⁻¹' W) = e '' W := by
      ext g
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨φ.symm y, hy, (he' y).symm⟩
      · rintro ⟨X, hX, rfl⟩
        refine ⟨φ X, ?_, ?_⟩
        · change φ.symm (φ X) ∈ W
          rw [φ.symm_apply_apply]
          exact hX
        · rw [he', φ.symm_apply_apply]
    have hpre : (dX.map φ) (φ.symm ⁻¹' W) = dX W := by
      rw [Measure.map_apply h1.measurable hWY.measurableSet]
      congr 1
      ext X
      simp
    rw [hset, ← himg, Measure.smul_apply, smul_eq_mul, ← hpre, ← key, Measure.smul_apply,
      Measure.nnreal_smul_coe_apply, ← mul_assoc, hac, one_mul]
  · rintro a a' ⟨ha, h⟩ ⟨ha', h'⟩
    obtain ⟨U, hU, h0, -, hm⟩ := h
    obtain ⟨U', hU', h0', -, hm'⟩ := h'
    obtain ⟨W, hWo, h0W, hW, hW', hfin⟩ := CartanExponentialProof.exists_small hU hU' h0 h0'
    have e1 := (hm W hW hWo h0W).trans (hm' W hW' hWo h0W).symm
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm,
      mul_comm (ENNReal.ofReal a')] at e1
    exact (ENNReal.ofReal_eq_ofReal_iff ha.le ha'.le).mp
      ((ENNReal.mul_right_inj (hfin dX hdX).1 (hfin dX hdX).2).mp e1)

end Langlands.Endoscopy.LieKernel
