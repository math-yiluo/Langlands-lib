import Langlands.Representation.RealReductive.SplitTracePositivity
import Langlands.Representation.RealReductive.InducedTraceHolomorphyStatement
import Langlands.Representation.RealReductive.PolarFactors
import Langlands.Representation.RealReductive.Levi

/-!
# Exponents along the central split part

For a parabolic pair `P` with split part `𝔞`, the image `𝔞_G` of the split component `𝔰` of the
group (`centralSplitInclusion`) has an orthogonal complement `𝔞^G` in `𝔞` for the trace form,
which is positive definite on `𝔞`. An exponent `ν ∈ 𝔞*_ℂ` splits as its part `ν_G`, which agrees
with `ν` on `𝔞_G` and vanishes on `𝔞^G`, plus an exponent vanishing on `𝔞_G`. The exponents
vanishing on `𝔞_G` are parametrized linearly by `ℂ^k`, `k = dim 𝔞^G`, through real coordinates
on `𝔞^G`, so that real parameters give real-valued exponents.
-/

noncomputable section

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace ParabolicPair

variable (P : ParabolicPair R)

/-- The trace form `B(H, H') = Tr(L_{H H'})` on the split part `𝔞`. -/
def splitTraceForm : LinearMap.BilinForm ℝ P.splitPart :=
  ((LinearMap.mul ℝ 𝔸).compr₂ (regularTrace 𝔸)).compl₁₂ P.splitPart.subtype P.splitPart.subtype

theorem splitTraceForm_apply (H H' : P.splitPart) :
    P.splitTraceForm H H' = traceForm (H : 𝔸) (H' : 𝔸) :=
  rfl

theorem splitTraceForm_isRefl : P.splitTraceForm.IsRefl := by
  intro H H' h
  rw [splitTraceForm_apply] at h ⊢
  rw [traceForm_comm]
  exact h

/-- The image `𝔞_G` of the split component `𝔰` of the group in `𝔞`. -/
def centralSplitRange : Submodule ℝ P.splitPart :=
  LinearMap.range P.centralSplitInclusion

/-- The orthogonal complement `𝔞^G` of `𝔞_G` in `𝔞` for the trace form. -/
def centralSplitOrthogonal : Submodule ℝ P.splitPart :=
  P.splitTraceForm.orthogonal P.centralSplitRange

theorem mem_centralSplitOrthogonal_iff {H : P.splitPart} :
    H ∈ P.centralSplitOrthogonal ↔
      ∀ X : R.lieSplitComponent, traceForm (H : 𝔸) (X.val : 𝔸) = 0 := by
  rw [centralSplitOrthogonal, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h X
    have hX := h _ ⟨X, rfl⟩
    change traceForm ((X : R.lieAlgebra) : 𝔸) (H : 𝔸) = 0 at hX
    rw [traceForm_comm]
    exact hX
  · rintro h _ ⟨X, rfl⟩
    change traceForm ((X : R.lieAlgebra) : 𝔸) (H : 𝔸) = 0
    rw [traceForm_comm]
    exact h X

/-- **`𝔞 = 𝔞_G ⊕ 𝔞^G`**: the trace form is positive definite on `𝔞`, so its restriction to
`𝔞_G` is nondegenerate. -/
theorem isCompl_centralSplitRange : IsCompl P.centralSplitRange P.centralSplitOrthogonal := by
  refine LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
    P.splitTraceForm_isRefl ?_
  have key : ∀ x : P.centralSplitRange,
      traceForm (((x : P.splitPart)) : 𝔸) (((x : P.splitPart)) : 𝔸) = 0 → x = 0 := by
    intro x h
    by_contra h0
    have hx0 : (((x : P.splitPart)) : 𝔸) ≠ 0 := fun h' => h0 (Subtype.ext (Subtype.ext h'))
    exact (P.traceForm_self_pos_of_mem (x : P.splitPart).2 hx0).ne' h
  exact ⟨fun x hx => key x (hx x), fun x hx => key x (hx x)⟩

theorem centralSplitInclusion_mem_range (H : R.lieSplitComponent) :
    P.centralSplitInclusion H ∈ P.centralSplitRange :=
  ⟨H, rfl⟩

/-- The real dimension of `𝔞^G`. -/
abbrev centralSplitRank : ℕ :=
  Module.finrank ℝ P.centralSplitOrthogonal

/-- A real basis of `𝔞^G`. -/
def centralSplitBasis : Module.Basis (Fin P.centralSplitRank) ℝ P.centralSplitOrthogonal :=
  Module.finBasis ℝ P.centralSplitOrthogonal

/-- The real coordinates on `𝔞` of the component in `𝔞^G` along `𝔞_G`. -/
def centralSplitCoord (l : Fin P.centralSplitRank) : Module.Dual ℝ P.splitPart :=
  (P.centralSplitBasis.coord l).comp
    (Submodule.projectionOnto P.centralSplitOrthogonal P.centralSplitRange
      P.isCompl_centralSplitRange.symm)

theorem centralSplitCoord_centralSplitInclusion (l : Fin P.centralSplitRank)
    (H : R.lieSplitComponent) : P.centralSplitCoord l (P.centralSplitInclusion H) = 0 := by
  rw [centralSplitCoord, LinearMap.comp_apply,
    Submodule.projectionOnto_apply_of_mem_right _ (P.centralSplitInclusion_mem_range H), map_zero]

/-- **The parametrization of the exponents vanishing on `𝔞_G`**:
`z ↦ (H ↦ ∑_l z_l c_l(H))`, with `c_l` the real coordinates `centralSplitCoord`. -/
def centralSplitExponentMap : (Fin P.centralSplitRank → ℂ) →ₗ[ℂ] P.ComplexDual where
  toFun z :=
    ({ toFun := fun H => ∑ l, z l * (P.centralSplitCoord l H : ℂ)
       map_add' := fun H H' => by
         simp only [map_add, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
       map_smul' := fun c H => by
         simp only [map_smul, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
           Complex.real_smul, Finset.mul_sum]
         exact Finset.sum_congr rfl fun l _ => by ring } : P.splitPart →ₗ[ℝ] ℂ)
  map_add' z z' := LinearMap.ext fun H => by
    change ∑ l, (z l + z' l) * (P.centralSplitCoord l H : ℂ) =
      ∑ l, z l * (P.centralSplitCoord l H : ℂ) + ∑ l, z' l * (P.centralSplitCoord l H : ℂ)
    simp only [add_mul, Finset.sum_add_distrib]
  map_smul' c z := LinearMap.ext fun H => by
    change ∑ l, (c * z l) * (P.centralSplitCoord l H : ℂ) =
      c * ∑ l, z l * (P.centralSplitCoord l H : ℂ)
    simp only [Finset.mul_sum, mul_assoc]

theorem centralSplitExponentMap_apply (z : Fin P.centralSplitRank → ℂ) (H : P.splitPart) :
    P.centralSplitExponentMap z H = ∑ l, z l * (P.centralSplitCoord l H : ℂ) :=
  rfl

/-- The parametrized exponents vanish on `𝔞_G`. -/
theorem centralSplitExponentMap_mem (z : Fin P.centralSplitRank → ℂ) :
    P.centralSplitExponentMap z ∈ P.centralSplitAnnihilator := by
  intro H
  rw [centralSplitExponentMap_apply]
  simp only [P.centralSplitCoord_centralSplitInclusion, Complex.ofReal_zero, mul_zero,
    Finset.sum_const_zero]

/-- Imaginary parameters give imaginary exponents. -/
theorem centralSplitExponentMap_I_mul_re (y : Fin P.centralSplitRank → ℝ) (H : P.splitPart) :
    (P.centralSplitExponentMap (fun l => Complex.I * (y l : ℂ)) H).re = 0 := by
  rw [centralSplitExponentMap_apply, Complex.re_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp

/-- The parametrization as a continuous linear map into the exponents vanishing on `𝔞_G`. -/
def centralSplitExponentCLM : (Fin P.centralSplitRank → ℂ) →L[ℂ] P.centralSplitAnnihilator :=
  LinearMap.toContinuousLinearMap
    (P.centralSplitExponentMap.codRestrict P.centralSplitAnnihilator P.centralSplitExponentMap_mem)

@[simp]
theorem coe_centralSplitExponentCLM (z : Fin P.centralSplitRank → ℂ) :
    (P.centralSplitExponentCLM z : P.ComplexDual) = P.centralSplitExponentMap z :=
  rfl

/-- **The part `ν_G` of an exponent along `𝔞_G`**: `ν` composed with the projection of `𝔞` onto
`𝔞_G` along `𝔞^G`. -/
def centralSplitPart (ν : P.ComplexDual) : P.ComplexDual :=
  LinearMap.comp (ν : P.splitPart →ₗ[ℝ] ℂ)
    (Submodule.projection P.centralSplitRange P.centralSplitOrthogonal P.isCompl_centralSplitRange)

theorem centralSplitPart_centralSplitInclusion (ν : P.ComplexDual) (H : R.lieSplitComponent) :
    P.centralSplitPart ν (P.centralSplitInclusion H) = ν (P.centralSplitInclusion H) := by
  change ν (Submodule.projection P.centralSplitRange P.centralSplitOrthogonal
    P.isCompl_centralSplitRange (P.centralSplitInclusion H)) = _
  rw [Submodule.projection_apply_of_mem_left _ (P.centralSplitInclusion_mem_range H)]

theorem centralSplitPart_eq_zero (ν : P.ComplexDual) {H : P.splitPart}
    (hH : ∀ X : R.lieSplitComponent, traceForm (H : 𝔸) (X.val : 𝔸) = 0) :
    P.centralSplitPart ν H = 0 := by
  change ν (Submodule.projection P.centralSplitRange P.centralSplitOrthogonal
    P.isCompl_centralSplitRange H) = 0
  rw [Submodule.projection_apply_of_mem_right _ (P.mem_centralSplitOrthogonal_iff.mpr hH),
    map_zero]

/-- **Every exponent is its part along `𝔞_G` plus a parametrized exponent**: the parameter is
`z_l = ν(e_l)` for the basis `e` of `𝔞^G`. -/
theorem eq_centralSplitPart_add (ν : P.ComplexDual) :
    ν = P.centralSplitPart ν + P.centralSplitExponentMap
      (fun l => ν ((P.centralSplitBasis l : P.centralSplitOrthogonal) : P.splitPart)) := by
  refine LinearMap.ext fun H => ?_
  change ν H = ν (Submodule.projection P.centralSplitRange P.centralSplitOrthogonal
      P.isCompl_centralSplitRange H) +
    ∑ l, ν ((P.centralSplitBasis l : P.centralSplitOrthogonal) : P.splitPart) *
      (P.centralSplitCoord l H : ℂ)
  have h1 := Submodule.projection_add_projection_eq_self P.isCompl_centralSplitRange H
  have h2 := P.centralSplitBasis.sum_repr (Submodule.projectionOnto P.centralSplitOrthogonal
    P.centralSplitRange P.isCompl_centralSplitRange.symm H)
  have h3 : Submodule.projection P.centralSplitOrthogonal P.centralSplitRange
      P.isCompl_centralSplitRange.symm H =
      ∑ l, P.centralSplitCoord l H •
        ((P.centralSplitBasis l : P.centralSplitOrthogonal) : P.splitPart) := by
    rw [Submodule.projection_apply]
    conv_lhs => rw [← h2]
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Submodule.coe_smul]
    rfl
  conv_lhs => rw [← h1]
  rw [map_add, h3, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, Complex.real_smul, mul_comm]

end ParabolicPair

end Langlands.RealReductive
