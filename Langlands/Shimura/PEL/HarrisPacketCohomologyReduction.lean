import Langlands.Shimura.PEL.HarrisEulerPoincareTraceInputs
import Langlands.Shimura.PEL.HarrisKottwitzCohomologyFiniteness
import Langlands.Shimura.Unitary.HarrisUnitaryMatsushimaReduction
import Langlands.Representation.Archimedean.GKModule

/-! # The cohomology of the Harris discrete-series packet from its decomposition

`HarrisPacketCohomologyStatement` says that the relative Lie algebra cohomology of a member of
the discrete-series packet of the Harris similitude group with coefficients in `ξ` has
dimension `componentCount σ` in degree `n - 1` and vanishes in every other degree. Kottwitz
(1992, p. 659) obtains this from two facts, stated here as propositions:

* `HarrisPacketDecompositionStatement`: the `K∞`-finite vectors of a packet member are the
  internal direct sum of `componentCount σ` subspaces, each stable under `K∞` and `𝔤` and
  irreducible as a `(𝔤, K∞)`-module;
* `HarrisPacketSummandCohomologyStatement`: every stable subspace of the `K∞`-finite vectors of a
  packet member that is irreducible as a `(𝔤, K∞)`-module has relative cohomology with
  coefficients in `ξ` of dimension `1` in degree `n - 1` and `0` in every other degree
  (Borel–Wallach II.5.3).

`HarrisPacketCohomologyReductionStatement` is the implication, and the theorem
`harrisPacketCohomologyReduction` proves it. Its general
ingredient is `HarishChandraPair.finrank_tensorCohomology_of_isInternal`: relative cohomology
with coefficients `V ⊗ W` is additive over a finite internal direct sum decomposition of `V`
into subspaces stable under both actions, when it is finite-dimensional. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open scoped TensorProduct DirectSum

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

section Restrict

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]

/-- The restriction of a group representation to an invariant subspace. -/
def restrictCompactAction (ρ : Representation ℂ K V) (S : Submodule ℂ V)
    (hS : ∀ k, ∀ v ∈ S, ρ k v ∈ S) : Representation ℂ K S :=
  (⟨S, fun k _ hv => hS k _ hv⟩ : Subrepresentation ρ).toRepresentation

@[simp]
theorem restrictCompactAction_apply (ρ : Representation ℂ K V) (S : Submodule ℂ V)
    (hS : ∀ k, ∀ v ∈ S, ρ k v ∈ S) (k : K) (v : S) :
    ((restrictCompactAction ρ S hS k v : S) : V) = ρ k v :=
  rfl

end Restrict

section InternalDirectSum

variable {K L V W : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  {J : Type*} [DecidableEq J] {S : J → Submodule ℂ V}

/-- The components of an internal direct sum decomposition commute with every linear map that
preserves all summands. -/
theorem isInternal_symm_apply_map (h : DirectSum.IsInternal S) (f : V →ₗ[ℂ] V)
    (hf : ∀ j, ∀ v ∈ S j, f v ∈ S j) (v : V) (j : J) :
    (((LinearEquiv.ofBijective (DirectSum.coeLinearMap S) h).symm (f v) j : S j) : V) =
      f ((LinearEquiv.ofBijective (DirectSum.coeLinearMap S) h).symm v j) := by
  set e := LinearEquiv.ofBijective (DirectSum.coeLinearMap S) h
  obtain ⟨x, rfl⟩ := e.surjective v
  rw [e.symm_apply_apply]
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i y =>
    have hx : e (DirectSum.of (fun i => S i) i y) = y := DirectSum.coeLinearMap_of S i y
    have hy : f y ∈ S i := hf i y y.2
    rw [hx]
    by_cases hij : i = j
    · subst hij
      rw [h.ofBijective_coeLinearMap_of_mem hy, DirectSum.of_eq_same]
    · rw [h.ofBijective_coeLinearMap_of_mem_ne hij hy, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij)]
      simp
  | add x y hx hy =>
    simp only [map_add, DirectSum.add_apply, Submodule.coe_add, hx, hy]

/-- The sum of the components of an internal direct sum decomposition over a finite index type
is the identity. -/
theorem isInternal_sum_symm_apply [Fintype J] (h : DirectSum.IsInternal S) (v : V) :
    ∑ j, (((LinearEquiv.ofBijective (DirectSum.coeLinearMap S) h).symm v j : S j) : V) = v := by
  set e := LinearEquiv.ofBijective (DirectSum.coeLinearMap S) h
  conv_rhs => rw [← e.apply_symm_apply v, ← DirectSum.sum_univ_of (e.symm v)]
  rw [_root_.map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (DirectSum.coeLinearMap_of S j _).symm

variable (hK : ∀ j k, ∀ v ∈ S j, ρ k v ∈ S j) (hL : ∀ j X, ∀ v ∈ S j, π X v ∈ S j)

/-- The inclusion of a stable summand as a coefficient intertwiner. -/
def isInternalInclusion (j : J) :
    coefficientIntertwiners (restrictCompactAction ρ (S j) (hK j))
      (restrictLieAction π (S j) (hL j)) ρ π :=
  ⟨(S j).subtype, mem_coefficientIntertwiners.mpr ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- The projection of an internal direct sum of stable subspaces onto one summand, as a
coefficient intertwiner. -/
def isInternalProjection (h : DirectSum.IsInternal S) (j : J) :
    coefficientIntertwiners ρ π (restrictCompactAction ρ (S j) (hK j))
      (restrictLieAction π (S j) (hL j)) :=
  ⟨(DirectSum.component ℂ J (fun j => S j) j).comp
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap S) h).symm.toLinearMap,
    mem_coefficientIntertwiners.mpr
      ⟨fun k v => Subtype.ext (isInternal_symm_apply_map h (ρ k) (fun j => hK j k) v j),
        fun X v => Subtype.ext (isInternal_symm_apply_map h (π X) (fun j => hL j X) v j)⟩⟩

theorem isInternalInclusion_projection_apply (h : DirectSum.IsInternal S) (j : J) (v : V) :
    (isInternalInclusion hK hL j).1 ((isInternalProjection hK hL h j).1 v) =
      (((LinearEquiv.ofBijective (DirectSum.coeLinearMap S) h).symm v j : S j) : V) :=
  rfl

/-- Relative cohomology with coefficients `V ⊗ W` is the direct sum of the relative
cohomologies with coefficients `S j ⊗ W` when `V` is the internal direct sum of the finitely many
subspaces `S j`, each stable under `K` and `L`, `W` is finite-dimensional, and the cohomology is
finite-dimensional. -/
def tensorCohomologyEquivDirectSumOfIsInternal [Fintype J] [Module.Finite ℂ W]
    (P : HarishChandraPair K L) (σK : Representation ℂ K W) (σ : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (q : ℕ) [Module.Finite ℂ (P.tensorCohomology ρ π σK σ q)] (h : DirectSum.IsInternal S) :
    P.tensorCohomology ρ π σK σ q ≃ₗ[ℂ]
      (⨁ j, P.tensorCohomology (restrictCompactAction ρ (S j) (hK j))
        (restrictLieAction π (S j) (hL j)) σK σ q) := by
  set e := LinearEquiv.ofBijective (DirectSum.coeLinearMap S) h
  refine P.tensorCohomologyEquivDirectSumOfProjections σK σ q (isInternalInclusion hK hL)
    (isInternalProjection hK hL h) (fun j => ?_) (fun j k hjk => ?_) (fun v hv => ?_) ?_
  · refine LinearMap.ext fun y => Subtype.ext ?_
    exact congrArg Subtype.val (h.ofBijective_coeLinearMap_same y)
  · refine LinearMap.ext fun y => Subtype.ext ?_
    exact congrArg Subtype.val (h.ofBijective_coeLinearMap_of_ne (Ne.symm hjk) y)
  · have h0 : e.symm v = 0 := DFinsupp.ext fun j => hv j
    rw [← e.apply_symm_apply v, h0, map_zero]
  · intro r c _ hb
    choose b hb hdb using hb
    refine ⟨∑ j, b j, Submodule.sum_mem _ fun j _ => hb j, ?_⟩
    rw [_root_.map_sum]
    simp only [hdb]
    funext y
    rw [Finset.sum_apply]
    simp only [LinearMap.compAlternatingMap_apply]
    generalize c y = t
    induction t using TensorProduct.inductionOn with
    | tmul v w =>
      simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply,
        isInternalInclusion_projection_apply]
      rw [← TensorProduct.sum_tmul, isInternal_sum_symm_apply h v]
    | add x y hx hy =>
      simp only [map_add, Finset.sum_add_distrib, hx, hy]

/-- Relative cohomology with coefficients `V ⊗ W` has dimension the sum of the dimensions of
the relative cohomologies with coefficients `S j ⊗ W` when `V` is the internal direct sum of the
finitely many subspaces `S j`, each stable under `K` and `L`, `W` is finite-dimensional, and the
cohomology is finite-dimensional. -/
theorem finrank_tensorCohomology_of_isInternal [Fintype J] [Module.Finite ℂ W]
    (P : HarishChandraPair K L) (σK : Representation ℂ K W) (σ : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (q : ℕ) [Module.Finite ℂ (P.tensorCohomology ρ π σK σ q)] (h : DirectSum.IsInternal S) :
    Module.finrank ℂ (P.tensorCohomology ρ π σK σ q) =
      ∑ j, Module.finrank ℂ (P.tensorCohomology (restrictCompactAction ρ (S j) (hK j))
        (restrictLieAction π (S j) (hL j)) σK σ q) := by
  let e := P.tensorCohomologyEquivDirectSumOfIsInternal hK hL σK σ q h
  have : Module.Finite ℂ (⨁ j, P.tensorCohomology (restrictCompactAction ρ (S j) (hK j))
      (restrictLieAction π (S j) (hL j)) σK σ q) := Module.Finite.equiv e
  have : ∀ j, Module.Finite ℂ (P.tensorCohomology (restrictCompactAction ρ (S j) (hK j))
      (restrictLieAction π (S j) (hL j)) σK σ q) := fun j =>
    Module.Finite.of_surjective (DirectSum.component ℂ J (fun j => P.tensorCohomology
      (restrictCompactAction ρ (S j) (hK j)) (restrictLieAction π (S j) (hL j)) σK σ q) j)
      (fun x => ⟨DirectSum.lof ℂ J _ j x, by simp⟩)
  have : ∀ j, Module.Free ℂ (P.tensorCohomology (restrictCompactAction ρ (S j) (hK j))
      (restrictLieAction π (S j) (hL j)) σK σ q) := fun _ => Module.Free.of_divisionRing ℂ _
  rw [e.finrank_eq, Module.finrank_directSum]

end InternalDirectSum

end Langlands.Archimedean.HarishChandraPair

namespace Langlands.Shimura.KottwitzReal

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "K∞" => D.archimedeanCentralizer C
local notation "𝔤" => D.complexLieAlgebra

/-- The remark of Kottwitz (1992, p. 659) that a member of the discrete-series packet decomposes
as a direct sum of `|π₀(G(ℝ)/Z(ℝ))|` irreducible `(𝔤, K∞)`-modules: the `K∞`-finite vectors of a
member of the packet attached to `ξ` are the internal direct sum of `componentCount σ`
subspaces, each stable under `K∞` and `𝔤` and irreducible as a `(𝔤, K∞)`-module. -/
def HarrisPacketDecompositionStatement : Prop :=
  IsIrreducibleCoefficient D ρ →
  ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
  ∀ μ : Measure G₁, IsHaarMeasure μ →
  ∀ P : RealRepresentation.{u,v,w,h} D C, IsPacketMember D C ρ μ χ P →
    ∃ (S : Fin (componentCount σ) → Submodule ℂ P.finitePart.toSubmodule)
      (hK : ∀ j (k : K∞), ∀ x ∈ S j, P.compactAction k x ∈ S j)
      (hL : ∀ j (X : 𝔤), ∀ x ∈ S j, P.lie X x ∈ S j),
      DirectSum.IsInternal S ∧
        ∀ j, IsIrreducibleGKModule (restrictCompactAction P.compactAction (S j) (hK j))
          (restrictLieAction P.lie (S j) (hL j))

/-- Borel–Wallach, Chapter II, Theorem 5.3, in the form Kottwitz (1992, p. 659) uses it for the
Harris similitude group: a subspace of the `K∞`-finite vectors of a member of the
discrete-series packet attached to `ξ` that is stable under `K∞` and `𝔤` and irreducible as a
`(𝔤, K∞)`-module has relative Lie algebra cohomology with coefficients in `ξ` of dimension `1`
in degree `n - 1` and `0` in every other degree. -/
def HarrisPacketSummandCohomologyStatement [FiniteDimensional L W] : Prop :=
  IsIrreducibleCoefficient D ρ →
  ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
  ∀ μ : Measure G₁, IsHaarMeasure μ →
  ∀ P : RealRepresentation.{u,v,w,h} D C, IsPacketMember D C ρ μ χ P →
  ∀ (S : Submodule ℂ P.finitePart.toSubmodule)
    (hK : ∀ k : K∞, ∀ x ∈ S, P.compactAction k x ∈ S)
    (hL : ∀ X : 𝔤, ∀ x ∈ S, P.lie X x ∈ S),
    IsIrreducibleGKModule (restrictCompactAction P.compactAction S hK)
      (restrictLieAction P.lie S hL) →
    ∀ i : ℕ, Module.finrank ℂ ((D.archimedeanPair C).tensorCohomology
        (restrictCompactAction P.compactAction S hK) (restrictLieAction P.lie S hL)
        (D.coefficientKRepresentation C ρ) (D.coefficientLie ρ) i) =
      if i = n - 1 then 1 else 0

/-- The decomposition statement and the summand cohomology statement together imply
`HarrisPacketCohomologyStatement` (Kottwitz 1992, p. 659). -/
def HarrisPacketCohomologyReductionStatement [FiniteDimensional L W] : Prop :=
  HarrisPacketDecompositionStatement.{u,v,w,a,h} D C ρ →
    HarrisPacketSummandCohomologyStatement.{u,v,w,a,h} D C ρ →
      HarrisPacketCohomologyStatement.{u,v,w,a,h} D C ρ

/-- The decomposition of the `K∞`-finite vectors of a packet member into `componentCount σ`
irreducible summands and the cohomology of each summand give the cohomology of the packet
member. -/
theorem harrisPacketCohomologyReduction [FiniteDimensional L W] :
    HarrisPacketCohomologyReductionStatement.{u,v,w,a,h} D C ρ := by
  intro hdec hsum hρ χ hχ μ hμ P hP i
  obtain ⟨S, hK, hL, hint, hirr⟩ := hdec hρ χ hχ μ hμ P hP
  have : FiniteDimensional ℂ (relativeCohomology D C ρ P i) :=
    finiteDimensional_relativeCohomology D C ρ P i
  rw [finrank_tensorCohomology_of_isInternal hK hL _ _ _ i hint]
  simp only [fun j => hsum hρ χ hχ μ hμ P hP (S j) (hK j) (hL j) (hirr j) i]
  split_ifs <;> simp
