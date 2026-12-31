import Langlands.Stabilization.Ordinary.Spectral.OuterInversion

/-! Identification of arbitrary finite character rows from the density tensors. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6500

open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.GroupScheme Langlands.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Local.WeightedCharacters.SemiGlobal
open scoped Classical CategoryTheory.MonObj TensorProduct CompactlySupported

namespace Langlands.Stabilization.Ordinary.Spectral

open KernelRank CentralDatum.Level LocalHeightProduct
attribute [local instance] Measures.haar secondCountableDomain

namespace KernelRank.Factors.Realization

open private ProductFibres.sigma from Langlands.Stabilization.Ordinary.Spectral.ProductDensity

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {A : CentralDatum F G} {L : A.Level}
    {Q : ∀ v : L.V, Factors (PlaceGroupPoints F G v.val)} {m : L.Measures}
    (R : Realization m Q) (i : OuterIndex Q) (hG : IsConnectedReductive G)
    (hV : ∀ v, Sum.inl v ∈ L.V)

/-- The tensor depends linearly on the full virtual character. -/
def tensorRow (g : L.Domain) : (L.Unitary.{0} →₀ ℂ) →ₗ[ℂ] Coefficients L :=
  Finsupp.linearCombination ℂ (fun π => R.densityTensor π i hG hV g)

variable [MeasurableSpace (Base L)] (dy : ∀ v, Measure (localKernel L v))
    [∀ v, (dy v).IsHaarMeasure] (s : Base L → L.Domain) (k : Index Q)

def scalarRow (x : Base L) : (L.Unitary.{0} →₀ ℂ) →ₗ[ℂ] ℂ :=
  let a : ∀ v : L.V, C(localKernel L v, ℂ) →ₗ[ℂ] ℂ := (fibres L dy s).momentForm k x
  evaluate a ∘ₗ R.tensorRow i hG hV (s x)

variable {ν : Measure (Base L)} [SFinite ν]
    (hp : MeasurePreserving (fibres L dy s).point (ν.prod (Measure.pi dy)) m.dg)
    (tr : ∀ π : L.Unitary.{0}, Traceable m π)

omit [SFinite ν] in
include hp in
theorem integrable_tensor (π : L.Unitary.{0}) :
    Integrable (fun x => evaluate ((fibres L dy s).momentForm k x)
      (R.densityTensor π i hG hV (s x))) ν := by
  let C := fibres L dy s
  let a (x) : ∀ v : L.V, C(localKernel L v, ℂ) →ₗ[ℂ] ℂ := C.momentForm k x
  have : ∀ v, SigmaFinite (C.dy v) := ProductFibres.sigma C
  have hh : MeasurePreserving C.point (ν.prod (Measure.pi C.dy)) m.dg := hp
  have hi := hh.integrable_comp_of_integrable
    ((R.level (forget i)).integrable_density π (LevelKernel.middle R.level k))
  obtain ⟨n,w,c,he⟩ := R.density_expansion π (forget i) (fun v => (i v).property) hG hV s
  refine hi.integral_prod_left.congr (ae_of_all _ fun x => ?_)
  have hx : R.densityTensor π i hG hV (s x) = ∑ t, w x t • PiTensorProduct.tprod ℂ (c x t) :=
    (R.densityTensor_eq π i hG hV (s x) _).mpr fun y =>
      (asFunction_sum (w x) (c x) y).trans (he x y).symm
  exact (C.integrate_product R π (forget i) k x (w x) (c x) (ae_of_all _ (he x))).trans
    ((congrArg (evaluate (a x)) hx).trans (evaluate_sum (w x) (c x) (a x))).symm

include hp in
theorem scalar_integral (d : L.Unitary.{0} →₀ ℂ) :
    Integrable (fun x => R.scalarRow i hG hV dy s k x d) ν ∧
      (∫ x, R.scalarRow i hG hV dy s k x d ∂ν) =
        Finsupp.linearCombination ℂ (fun π => ordinaryTrace m π (tr π)) d
          ((R.level (forget i)).test (LevelKernel.middle R.level k)) := by
  let z (π : L.Unitary.{0}) (x : Base L) := evaluate ((fibres L dy s).momentForm k x)
    (R.densityTensor π i hG hV (s x))
  have hi (π) : Integrable (fun x => d π * z π x) ν :=
    (R.integrable_tensor i hG hV dy s k hp π).const_mul _
  have he (x) : R.scalarRow i hG hV dy s k x d = ∑ π ∈ d.support, d π * z π x := by
    simp only [scalarRow, LinearMap.comp_apply, tensorRow, Finsupp.linearCombination_apply,
      Finsupp.sum, map_sum, map_smul, smul_eq_mul, z]
    rfl
  simp only [he]
  refine ⟨integrable_finsetSum _ fun π _ => hi π, ?_⟩
  rw [integral_finsetSum _ (fun π _ => hi π)]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [integral_const_mul, R.trace_tensor π i hG hV dy s hp (tr π) k]

omit [MeasurableSpace (Base L)] in
/-- Pairs of compact-finite outer tests and arbitrary middle tests determine
any finite row. The support used for interpolation can depend on both rows. -/
theorem coefficients_ext (ho : ∀ v, OuterFamily (Q v).restricted)
    (d e : L.Unitary.{0} →₀ ℂ)
    (h : ∀ (j : OuterIndex Q) (b : Index Q),
      let f := (R.level (forget j)).test (LevelKernel.middle R.level b)
      Finsupp.linearCombination ℂ (fun π => ordinaryTrace m π (tr π)) d f =
        Finsupp.linearCombination ℂ (fun π => ordinaryTrace m π (tr π)) e f) : d = e := by
  let T := Finsupp.linearCombination ℂ (fun π => ordinaryTrace m π (tr π))
  have hs : R.pairs ≤ LinearMap.ker (T (d - e)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,b⟩,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact h j b
  apply sub_eq_zero.mp
  generalize d - e = c at hs ⊢
  ext ρ
  obtain ⟨f,hf,he⟩ := R.interpolate_pairs ho tr c.support (fun π => if π = ρ then 1 else 0)
  have hz := LinearMap.mem_ker.mp (hs hf)
  simp only [T, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul] at hz
  rw [Finset.sum_eq_single ρ] at hz
  · by_cases hρ : ρ ∈ c.support
    · simpa only [he ρ hρ, ite_true, mul_one, Finsupp.zero_apply] using hz
    · exact Finsupp.notMem_support_iff.mp hρ
  · intro π hπ hn
    rw [he π hπ, ite_eq_right hn, mul_zero]
  · intro hn
    rw [Finsupp.notMem_support_iff.mp hn, zero_mul]

end KernelRank.Factors.Realization

namespace FibreInversion

open CompoundBranch CompoundBranch.HeightLimit
attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType Slicing.finite

universe l

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} {D : L.CharacterData.{0,l}} {M : S.Levi} (P : FibreInversion D M)
    {Q : ∀ v : (L.atLevi M).V, Factors (PlaceGroupPoints F (B.group M).G v.val)}
    (R : Factors.Realization (D.measures M) Q)

local notation "J" => L.atLevi M

theorem identify_branch (ho : ∀ v, OuterFamily (Q v).restricted)
    (hV : ∀ v, Sum.inl v ∈ (J).V)
    [MeasurableSpace (Base J)] (dy : ∀ v, Measure (localKernel J v)) [∀ v, (dy v).IsHaarMeasure]
    (s : Base J → (J).Domain) {ν : Measure (Base J)} [SFinite ν]
    (hp : MeasurePreserving (fibres J dy s).point (ν.prod (Measure.pi dy)) (D.measures M).dg)
    (j : P.Choices) (d : L.Rep M →₀ ℂ)
    (h : ∀ (i : Factors.OuterIndex Q) (k : Factors.Index Q),
      let f := (R.level (Factors.forget i)).test (LevelKernel.middle R.level k)
      let C := P.branch j
      Dominated C C.bottom (move C.bottom_eq f) (P.fibre j).m ∧
      ∃ e : Base J → C.Q.H, MeasurePreserving e ν C.Q.μ ∧
        ∀ᵐ x ∂ν, (P.fibre j).density f (e x) = R.scalarRow i (levi_reductive B M) hV dy s k x d) :
    (P.branch j).T.delta = d := by
  apply R.coefficients_ext (D.traceable M) ho
  intro i k
  obtain ⟨hd,e,he,hx⟩ := h i k
  have heq := (P.row_of_density ν j _ _ hd he hx).2.trans
    (R.scalar_integral i (levi_reductive B M) hV dy s k hp (D.traceable M) d).2
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, P.row_apply] at heq ⊢
  exact heq

end FibreInversion
end Langlands.Stabilization.Ordinary.Spectral
