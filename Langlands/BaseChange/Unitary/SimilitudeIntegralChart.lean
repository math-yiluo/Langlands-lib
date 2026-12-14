import Langlands.BaseChange.Unitary.SimilitudeIntegralPlaces
import Langlands.BaseChange.Unitary.SimilitudeMaxWittComparison
import Langlands.Shimura.Unitary.KottwitzBaseProduct
import Langlands.Shimura.Unitary.KottwitzIntegralCharts
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm

/-! # A relative maximal-Witt chart from integral CM charts -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 3600

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Module Filter
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension
open Langlands.Global.AdelicFunctoriality Langlands.Shimura
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.FiniteUnitary
open Langlands.Shimura.KottwitzLocal.RelativeCM

namespace Langlands.BaseChange.Unitary.IntegralBasis

variable {k M B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  [Algebra ℚ B] [IsScalarTower ℚ k B] [IsScalarTower ℚ M B]
  {σ : SecondKindInvolution k M B} {n p : ℕ} [Fact p.Prime]
  (c : UnramifiedChart σ (rationalPrimePlace p) n) (v : FinitePlacesAbove k (rationalPrimePlace p))

local notation "F" => adicCompletion k (Subtype.val v)
local notation "W" => FinitePlacesAbove M (Subtype.val v)
local notation "Mw" => fun w : W => adicCompletion M (Subtype.val w)
local notation "C" => LocalCenter k M (Subtype.val v)
local notation "A" => LocalAlgebra k B (Subtype.val v)
local notation "q[" w "]" => cmLabel (E := k) (K := M) (Sigma.mk v w)

/-- The completed CM centre, in coordinates indexed by places above the given place. -/
def centerEquiv (M : Type) [Field M] [NumberField M] [Algebra k M] :
    LocalCenter k M v.1 ≃ₐ[F] (∀ w : FinitePlacesAbove M v.1, w.1.adicCompletion M) :=
  AlgEquiv.ofBijective (finiteTensorMap v.1) ((completedTensorComparison k M).1 v.1)

/-- Restrict the family of matrix charts to the places over one local field,
then recover each entry over the completed centre. -/
def chartRing : A ≃+* Matrix (Fin n) (Fin n) C :=
  (PlaceTensor.placeTensorEquiv (K := M) v.1 B).trans <|
    (RingEquiv.piCongrRight fun w : W => (c.charts q[w]).toRingEquiv).trans <|
      Matrix.piRingEquiv.symm.trans (centerEquiv v M).symm.toRingEquiv.mapMatrix

theorem chartRing_entry (x : A) (i j : Fin n) (w : W) :
    finiteTensorMap v.1 (chartRing c v x i j) w =
      c.charts q[w] (PlaceTensor.placeTensorEquiv v.1 B x w) i j :=
  congrFun ((centerEquiv v M).apply_symm_apply
    (fun u : W => c.charts q[u] (PlaceTensor.placeTensorEquiv v.1 B x u) i j)) w

theorem chartRing_center (z : C) :
    chartRing c v (localCenterMap k M B v.1 z) = Matrix.scalar (Fin n) z := by
  induction z using TensorProduct.inductionOn with
  | add z t hz ht => rw [map_add, map_add, hz, ht, map_add]
  | tmul s a =>
    ext i j
    apply ((completedTensorComparison k M).1 v.1).injective
    funext w
    rw [chartRing_entry, localCenterMap_tmul, PlaceTensor.placeTensorEquiv_tmul]
    let t := FiniteExtension.completionMap v.1 w.1 s
    have he : t ⊗ₜ[M] algebraMap M B a =
        algebraMap (Mw w) (Mw w ⊗[M] B) (t * algebraMap M (Mw w) a) := by
      change t ⊗ₜ[M] algebraMap M B a = (t * algebraMap M (Mw w) a) ⊗ₜ[M] (1 : B)
      rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    erw [he, AlgEquiv.commutes, Matrix.algebraMap_matrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs
    · rfl
    · rw [map_zero]
      rfl

/-- Scalar compatibility follows by restricting the centre identity. -/
def chart : A ≃ₐ[F] Matrix (Fin n) (Fin n) C :=
  AlgEquiv.ofRingEquiv (f := chartRing c v) fun t => by
    rw [← localCenterMap_scalar k M B v.1, chartRing_center]
    rfl

theorem conjugation_entry (z : C) (w : W) :
    finiteTensorMap v.1 (localConjugation k M v.1 z) w =
      completedConj (E := k) q[w] (finiteTensorMap v.1 z (cmBar v w)) := by
  induction z using TensorProduct.inductionOn with
  | add z t hz ht => simp only [map_add, Pi.add_apply, hz, ht]; exact (map_add _ _ _).symm
  | tmul s a =>
    erw [localConjugation_tmul, finiteTensorMap_tmul, finiteTensorMap_tmul, map_mul]
    congr 1
    · have : q[w].1.asIdeal.LiesOver v.1.asIdeal := w.2
      have : (placeConj (E := k) (rationalPrimePlace p) q[w]).1.asIdeal.LiesOver v.1.asIdeal :=
        (cmBar v w).2
      exact (completedConj_completionMap v.1 q[w] (cmConjugation k M).commutes s).symm
    · exact (completedConj_algebraMap (E := k) q[w] a).symm

variable [NeZero n]

theorem chart_adj_one (a : B) :
    chart c v ((1 : F) ⊗ₜ[k] σ.involution a) =
      maxWittAdjoint (localConjugation k M v.1) n (chart c v ((1 : F) ⊗ₜ[k] a)) := by
  ext i j
  rw [SimilitudeModel.maxWittAdjoint_entry]
  apply ((completedTensorComparison k M).1 v.1).injective
  funext w
  change finiteTensorMap v.1 (chartRing c v (1 ⊗ₜ[k] σ.involution a) i j) w =
    finiteTensorMap v.1 (localConjugation k M v.1 (chartRing c v (1 ⊗ₜ[k] a) j.rev i.rev)) w
  rw [conjugation_entry, chartRing_entry, chartRing_entry, PlaceTensor.placeTensorEquiv_tmul,
    PlaceTensor.placeTensorEquiv_tmul, map_one, map_one]
  let P := rationalPrimePlace p
  have h := c.involution_eq (chartEquiv c.charts ((1 : P.adicCompletion ℚ) ⊗ₜ[ℚ] a)) q[w] i j
  unfold transportedInvolution at h
  rw [RingEquiv.symm_apply_apply, chart_conjugation] at h
  let u := placeConj (E := k) P q[w]
  change c.charts q[w] (PlaceTensor.placeTensorEquiv P B (1 ⊗ₜ[ℚ] σ.involution a) q[w]) i j =
    completedConj (E := k) q[w] (c.charts u (PlaceTensor.placeTensorEquiv P B (1 ⊗ₜ[ℚ] a) u)
      j.rev i.rev) at h
  rw [PlaceTensor.placeTensorEquiv_tmul, PlaceTensor.placeTensorEquiv_tmul, map_one, map_one] at h
  exact h

theorem chart_adj (x : A) :
    chart c v (localInvolution σ v.1 x) =
      maxWittAdjoint (localConjugation k M v.1) n (chart c v x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t a =>
    have he : t ⊗ₜ[k] a = t • ((1 : F) ⊗ₜ[k] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, map_smul, map_smul, map_smul, map_smul, localInvolution_tmul, chart_adj_one]

omit [NeZero n] in
theorem chart_integral {ι κ : Type} (b : Basis ι M B) (d : Basis κ k B)
    (hc : ∀ (u : FinitePlacesAbove M (rationalPrimePlace p)) (x : u.1.adicCompletion M ⊗[M] B),
      c.charts u x ∈ (u.1.adicCompletionIntegers M).toSubring.matrix ↔ HasIntegralCoordinates b u.1 x)
    (hd : ∀ x : A, HasIntegralCoordinates d v.1 x ↔
      ∀ w : W, HasIntegralCoordinates b w.1 (PlaceTensor.placeTensorEquiv v.1 B x w)) (x : A) :
    HasIntegralCoordinates d v.1 x ↔ ∀ (i j : Fin n) (w : W),
      finiteTensorMap v.1 (chart c v x i j) w ∈ w.1.adicCompletionIntegers M := by
  rw [hd]
  change _ ↔ ∀ (i j : Fin n) (w : W),
    finiteTensorMap v.1 (chartRing c v x i j) w ∈ w.1.adicCompletionIntegers M
  simp only [chartRing_entry]
  exact ⟨fun h i j w => (hc q[w] _).mpr (h w) i j,
    fun h w => (hc q[w] _).mp (fun i j => h i j w)⟩

omit [IsScalarTower k M B] [NeZero n] in
theorem eventually_absolute_charts (σ : SecondKindInvolution k M B)
    [Algebra.IsCentral M B] [IsSimpleRing B] [FiniteDimensional M B]
    {ι : Type} [Fintype ι] (b : Basis ι M B) (hn : 0 < n) (h : finrank M B = n * n) :
    ∀ᶠ P : HeightOneSpectrum (𝓞 ℚ) in cofinite, IsUnramifiedAt P M ∧
      ∃ c : UnramifiedChart σ P n, ∀ (u : FinitePlacesAbove M P)
        (x : u.1.adicCompletion M ⊗[M] B),
        c.charts u x ∈ (u.1.adicCompletionIntegers M).toSubring.matrix ↔
          HasIntegralCoordinates b u.1 x := by
  have hsplit := eventually_above ℚ (eventually_integralSplitCharts b h)
  have htwo := eventually_above ℚ (eventually_integralCoefficients ((2 : M)⁻¹))
  have hb := eventually_above ℚ (eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_integralCoefficients (b.repr (σ.involution (b i)) j))
  filter_upwards [eventually_ramificationIdx_eq_one ℚ M, hsplit, htwo, hb] with P h₁ h₂ h₃ h₄
  have hu : IsUnramifiedAt P M := fun w => h₁ w.1 w.2
  exact ⟨hu, exists_integralUnramifiedChart σ b hn hu h₃ h₄ h₂⟩

omit [NeZero n] in
/-- Almost everywhere the local algebra with involution has a maximal-Witt
chart identifying the given basis lattice with the full integral matrix order. -/
theorem eventually_integral_chart (σ : SecondKindInvolution k M B)
    [Algebra.IsCentral M B] [IsSimpleRing B] [FiniteDimensional M B]
    {κ : Type} [Fintype κ] (d : Basis κ k B) (hn : 0 < n) (h : finrank M B = n * n) :
    ∀ᶠ u : HeightOneSpectrum (𝓞 k) in cofinite,
      ∃ e : LocalAlgebra k B u ≃ₐ[u.adicCompletion k] Matrix (Fin n) (Fin n) (LocalCenter k M u),
      (∀ z, e (localCenterMap k M B u z) = Matrix.scalar (Fin n) z) ∧
      (∀ x, e (localInvolution σ u x) = maxWittAdjoint (localConjugation k M u) n (e x)) ∧
      ∀ x, HasIntegralCoordinates d u x ↔ ∀ (i j : Fin n) (w : FinitePlacesAbove M u),
        finiteTensorMap u (e x i j) w ∈ w.1.adicCompletionIntegers M := by
  let : NeZero n := ⟨hn.ne'⟩
  let b := finBasis M B
  have hc := (tendsto_under_cofinite (K := ℚ) (L := k)).eventually
    (eventually_absolute_charts σ b hn h)
  filter_upwards [hc, eventually_places_iff b d] with u hu hd
  let r := Rat.HeightOneSpectrum.primesEquiv (u.under (𝓞 ℚ))
  let : Fact r.val.Prime := ⟨r.2⟩
  have he : u.under (𝓞 ℚ) = rationalPrimePlace r.val :=
    (Rat.HeightOneSpectrum.primesEquiv.symm_apply_apply _).symm
  have hl : u.asIdeal.LiesOver (u.under (𝓞 ℚ)).asIdeal := liesOver_under u
  rw [he] at hu hl
  obtain ⟨_, c, hc'⟩ := hu
  let v : FinitePlacesAbove k (rationalPrimePlace r.val) := ⟨u, hl⟩
  exact ⟨chart c v, chartRing_center c v, chart_adj c v, chart_integral c v b d hc' hd⟩

end Langlands.BaseChange.Unitary.IntegralBasis
