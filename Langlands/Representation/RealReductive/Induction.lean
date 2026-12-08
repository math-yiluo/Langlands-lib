import Langlands.Representation.RealReductive.SmoothInduction
import Langlands.Representation.RealReductive.SplitComponent
import Langlands.Representation.RealReductive.Representation
import Langlands.Representation.RealReductive.MaximalCompactProof
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! # Normalized parabolic induction for linear real reductive groups

For a linear real reductive group `R : RealReductiveGroup 𝔸 G`, a parabolic pair `P` of `R`, a
Hilbert representation `σ` of `M = ⁰Z_G(A)` and `ν ∈ 𝔞*_ℂ`, this module defines the spaces of the
normalized induced representation `Ind_{MAN}^G(σ ⊗ e^ν ⊗ 1)` (Knapp 1986, Ch. VII, §1, printed
pp. 167–169, (7.2)):

* the normalized Haar measure `dk` on the maximal compact subgroup `K`;
* the smooth vectors in the induced picture, `normalizedInductionSmooth`, and in the compact
  picture, `normalizedInductionCompactSmooth`: the spaces `inducedSmooth` and `compactSmooth`
  of the module `SmoothInduction` at the identity covering `MonoidHom.id G`;
* the left translation action `F ↦ F(g⁻¹ ·)` of `G` on the smooth vectors;
* the Hilbert space `normalizedInductionSpace`, the completion of the smooth vectors in the norm
  `‖F‖² = ∫_K ‖F(k)‖² dk`, realized as the closure of their restrictions to `K` in
  `L²(K, σ.Space)`;
* the compact picture `normalizedInductionCompact`, the closed subspace of `L²(K, σ.Space)` of the
  `f` with `f(k m) = σ(m)⁻¹ f(k)` for `m ∈ K ∩ M`, and the isometric inclusion of the Hilbert
  space into it (restriction to `K`);
* the statement `NormalizedInductionStatement`: restriction to `K` maps the Hilbert space onto
  the compact picture, and the left translation action extends to a jointly continuous
  representation on the Hilbert space (Knapp 1986, Ch. VII, printed pp. 169–170).

Induction is from the subgroup `P_A = MAN` (covariance under `M`, `A` and `N`), not from the
normalizer of the parabolic subalgebra.
-/

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory

universe u v w

section CompactHaar

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

namespace RealReductiveGroup

include R in
/-- A linear real reductive group is second countable: `toUnits` embeds it into the units of the
finite-dimensional real algebra `𝔸`. -/
theorem secondCountableTopology : SecondCountableTopology G := by
  let _ := moduleNormedRing 𝔸
  let _ := moduleNormedAlgebra 𝔸
  have := Langlands.LinearLieGroup.secondCountableTopology_subgroup R.toUnits.range
  exact R.rangeEquiv.toHomeomorph.secondCountableTopology

instance secondCountableTopology_maximalCompact : SecondCountableTopology R.maximalCompact := by
  have := R.secondCountableTopology
  exact TopologicalSpace.Subtype.secondCountableTopology (R.maximalCompact : Set G)

/-- The maximal compact subgroup `K` is compact (`isMaximalCompact`). -/
instance compactSpace_maximalCompact : CompactSpace R.maximalCompact :=
  isCompact_iff_compactSpace.mp R.isMaximalCompact.1

/-- The Borel σ-algebra of the maximal compact subgroup `K`. -/
@[reducible] def maximalCompactMeasurableSpace : MeasurableSpace R.maximalCompact :=
  borel R.maximalCompact

attribute [local instance] maximalCompactMeasurableSpace

theorem maximalCompactBorelSpace : BorelSpace R.maximalCompact :=
  ⟨rfl⟩

attribute [local instance] maximalCompactBorelSpace

/-- **The normalized Haar measure `dk` of `K`**: the Haar measure of the compact group
`K = R.maximalCompact` with total mass `1`. -/
def maximalCompactHaar : Measure R.maximalCompact :=
  Measure.haarMeasure ⊤

instance isHaarMeasure_maximalCompactHaar : R.maximalCompactHaar.IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

instance isProbabilityMeasure_maximalCompactHaar :
    IsProbabilityMeasure R.maximalCompactHaar :=
  ⟨by
    have h := Measure.haarMeasure_self (G := R.maximalCompact) (K₀ := ⊤)
    rwa [TopologicalSpace.PositiveCompacts.coe_top] at h⟩

/-- The Haar measure of the compact group `K` is also right invariant. -/
instance isMulRightInvariant_maximalCompactHaar :
    R.maximalCompactHaar.IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  have h := Measure.map_right_mul_eq_modularCharacterFun_smul R.maximalCompactHaar g
  have hu := congrArg (fun μ : Measure R.maximalCompact => μ Set.univ) h
  simp only [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, Set.preimage_univ,
    Measure.smul_apply, measure_univ] at hu
  have h1 : Measure.modularCharacterFun g = 1 := by
    have hu' : ((1 : NNReal) : ENNReal) = ((Measure.modularCharacterFun g : NNReal) : ENNReal) := by
      simpa [ENNReal.smul_def] using hu
    exact (ENNReal.coe_injective hu').symm
  rw [h, h1, one_smul]

theorem measurePreserving_mul_right_maximalCompactHaar (k : R.maximalCompact) :
    MeasurePreserving (· * k) R.maximalCompactHaar R.maximalCompactHaar :=
  measurePreserving_mul_right _ k

end RealReductiveGroup

end CompactHaar

section Induction

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

namespace ParabolicPair

variable (P : ParabolicPair R)

/-- At the identity covering, `M̃ = p⁻¹(M)` is `M`: the inclusion `M̃ → M`. -/
def coverMIdHom : P.coverM (MonoidHom.id G) →* P.zeroLeviSubgroup :=
  Subgroup.inclusion fun _ h => h

/-- At the identity covering, the lift `ã_0` of `exp 0` is `1`. -/
theorem coverA_id_zero : P.coverA (MonoidHom.id G) 0 = 1 := by
  classical
  unfold coverA RealReductiveGroup.coverOneParameter RealReductiveGroup.oneParameterLift
  split_ifs with h
  · have h1 := h.choose_spec.2 1
    simp only [MonoidHom.id_apply] at h1
    rw [h1]
    convert R.exp_zero using 2
    ext
    simp
  · rfl

variable (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

/-- The representation `σ` of `M`, read on `M̃ = p⁻¹(M)` for the identity covering. -/
def idCoverRep : P.coverM (MonoidHom.id G) →* (σ.Space →L[ℂ] σ.Space) :=
  σ.action.comp P.coverMIdHom

/-- **The smooth vectors of the normalized induced representation in the induced picture**:
`inducedSmooth` of the module `SmoothInduction` at the identity covering `MonoidHom.id G`, that
is the functions `F : G → σ.Space`, smooth along the one-parameter subgroups `t ↦ exp (t X)`,
with `F(g m a n) = a^{-(ν + ρ)} σ(m)⁻¹ F(g)` for `m ∈ M`, `a = exp X ∈ A` and `n ∈ N` (Knapp
1986, Ch. VII, (7.2), printed p. 168). -/
def normalizedInductionSmooth : Submodule ℂ (G → σ.Space) :=
  P.inducedSmooth (MonoidHom.id G) (P.idCoverRep σ) ν

/-- **The smooth vectors in the compact picture**: `compactSmooth` of the module
`SmoothInduction` at the identity covering, the smooth `f : K → σ.Space` with
`f(k m) = σ(m)⁻¹ f(k)` for `m ∈ K ∩ M`, the covariance of the compact picture (Knapp 1986,
Ch. VII, printed p. 169). It does not depend on `ν`. The restrictions to `K` of the smooth vectors
lie in it; it may be larger than the space of these restrictions. -/
def normalizedInductionCompactSmooth :
    Submodule ℂ (R.coverMaximalCompact (MonoidHom.id G) → σ.Space) :=
  P.compactSmooth (MonoidHom.id G) (P.idCoverRep σ)

variable {P σ ν}

theorem continuous_of_mem_normalizedInductionSmooth {F : G → σ.Space}
    (hF : F ∈ P.normalizedInductionSmooth σ ν) : Continuous F := by
  obtain ⟨⟨D, hD0, hDc, -⟩, -⟩ := hF
  rw [← hD0]
  exact hDc []

/-- The covariance of the smooth vectors under `M`: `F(g m) = σ(m)⁻¹ F(g)`. -/
theorem apply_mul_of_mem_normalizedInductionSmooth {F : G → σ.Space}
    (hF : F ∈ P.normalizedInductionSmooth σ ν) (g : G) (m : G) (hm : m ∈ P.zeroLeviSubgroup) :
    F (g * m) = σ.action ⟨m, hm⟩⁻¹ (F g) := by
  have h := hF.2 g ⟨m, hm⟩ 0 1
  rw [P.coverA_id_zero] at h
  simp at h
  exact h

/-- The smooth vectors are stable under left translation `F ↦ F(g⁻¹ ·)`. -/
theorem translate_mem_normalizedInductionSmooth (g : G) {F : G → σ.Space}
    (hF : F ∈ P.normalizedInductionSmooth σ ν) :
    (fun x => F (g⁻¹ * x)) ∈ P.normalizedInductionSmooth σ ν := by
  obtain ⟨⟨D, hD0, hDc, hDd⟩, hcov⟩ := hF
  refine ⟨⟨fun l h => D l (g⁻¹ * h), funext fun x => congrFun hD0 (g⁻¹ * x), fun l => (hDc l).comp
    (continuous_const.mul continuous_id), fun i l h => ?_⟩, fun x m X n => ?_⟩
  · simpa only [mul_assoc] using hDd i l (g⁻¹ * h)
  · simpa only [mul_assoc] using hcov (g⁻¹ * x) m X n

variable (P σ ν)

/-- **The left translation action** `(g F)(x) = F(g⁻¹ x)` of `G` on the smooth vectors of the
induced picture (Knapp 1986, Ch. VII, printed p. 168). -/
def normalizedInductionTranslation :
    G →* (P.normalizedInductionSmooth σ ν →ₗ[ℂ] P.normalizedInductionSmooth σ ν) where
  toFun g :=
    { toFun := fun F => ⟨fun x => F.1 (g⁻¹ * x), translate_mem_normalizedInductionSmooth g F.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun F => Subtype.ext (funext fun x => by simp)
  map_mul' g h := LinearMap.ext fun F => Subtype.ext (funext fun x => by
    simp [mul_assoc])

@[simp]
theorem normalizedInductionTranslation_apply (g x : G) (F : P.normalizedInductionSmooth σ ν) :
    (P.normalizedInductionTranslation σ ν g F).1 x = F.1 (g⁻¹ * x) :=
  rfl

/-- The restriction of a smooth vector to `K`, as a continuous function on `K`. -/
def normalizedInductionCompactRestriction :
    P.normalizedInductionSmooth σ ν →ₗ[ℂ] C(R.maximalCompact, σ.Space) where
  toFun F := ⟨fun k => F.1 k,
    (continuous_of_mem_normalizedInductionSmooth F.2).comp continuous_subtype_val⟩
  map_add' _ _ := ContinuousMap.ext fun _ => rfl
  map_smul' _ _ := ContinuousMap.ext fun _ => rfl

/-- The restriction of a smooth vector to `K`, in `L²(K, σ.Space)` for the normalized Haar
measure. Its norm is `(∫_K ‖F(k)‖² dk)^{1/2}`, the norm (7.2) of Knapp 1986, Ch. VII. -/
def normalizedInductionRestrict :
    P.normalizedInductionSmooth σ ν →ₗ[ℂ] Lp σ.Space 2 R.maximalCompactHaar :=
  (ContinuousMap.toLp 2 R.maximalCompactHaar ℂ).toLinearMap.comp
    (P.normalizedInductionCompactRestriction σ ν)

theorem coeFn_normalizedInductionRestrict (F : P.normalizedInductionSmooth σ ν) :
    P.normalizedInductionRestrict σ ν F =ᵐ[R.maximalCompactHaar] fun k => F.1 k :=
  ContinuousMap.coeFn_toLp (p := 2) (μ := R.maximalCompactHaar) (𝕜 := ℂ) _

/-- **The space of the normalized induced representation**: the completion of the smooth
vectors of the induced picture for the norm `‖F‖² = ∫_K ‖F(k)‖² dk` (Knapp 1986, Ch. VII, (7.2),
printed p. 168), realized as the closure of their restrictions to `K` in `L²(K, σ.Space)`. -/
def normalizedInductionSpace : Submodule ℂ (Lp σ.Space 2 R.maximalCompactHaar) :=
  (LinearMap.range (P.normalizedInductionRestrict σ ν)).topologicalClosure

instance : CompleteSpace (P.normalizedInductionSpace σ ν) :=
  (LinearMap.range (P.normalizedInductionRestrict σ ν)).isClosed_topologicalClosure.isComplete
    |>.completeSpace_coe

/-- The inclusion of the smooth vectors into the Hilbert space of the induced representation. -/
def normalizedInductionEmbed :
    P.normalizedInductionSmooth σ ν →ₗ[ℂ] P.normalizedInductionSpace σ ν :=
  (Submodule.inclusion
      (LinearMap.range (P.normalizedInductionRestrict σ ν)).le_topologicalClosure).comp
    (P.normalizedInductionRestrict σ ν).rangeRestrict

@[simp]
theorem coe_normalizedInductionEmbed (F : P.normalizedInductionSmooth σ ν) :
    (P.normalizedInductionEmbed σ ν F : Lp σ.Space 2 R.maximalCompactHaar) =
      P.normalizedInductionRestrict σ ν F :=
  rfl

theorem denseRange_normalizedInductionEmbed :
    DenseRange (P.normalizedInductionEmbed σ ν) := by
  have hrange : Subtype.val '' Set.range (P.normalizedInductionEmbed σ ν) =
      Set.range (P.normalizedInductionRestrict σ ν) := by
    rw [← Set.range_comp]
    rfl
  intro x
  rw [closure_subtype, hrange]
  exact x.2

/-- **The compact picture** (Knapp 1986, Ch. VII, printed p. 169): the closed subspace of
`L²(K, σ.Space)` of the `f` with `f(k m) = σ(m)⁻¹ f(k)` for almost every `k ∈ K`, for every
`m ∈ K ∩ M`. It does not depend on `ν`. It is defined as the intersection, over `m ∈ K ∩ M`, of
the kernels of the bounded operators `f ↦ f(· m) - σ(m)⁻¹ f`. -/
def normalizedInductionCompact : Submodule ℂ (Lp σ.Space 2 R.maximalCompactHaar) :=
  ⨅ (k : R.maximalCompact) (hk : (k : G) ∈ P.zeroLeviSubgroup),
    ((Lp.compMeasurePreservingₗᵢ (E := σ.Space) (p := 2) ℂ (· * k)
          (R.measurePreserving_mul_right_maximalCompactHaar k)).toContinuousLinearMap -
        (σ.action ⟨k, hk⟩⁻¹).compLpL 2 R.maximalCompactHaar :
        Lp σ.Space 2 R.maximalCompactHaar →L[ℂ] Lp σ.Space 2 R.maximalCompactHaar).ker

variable {P σ}

theorem mem_normalizedInductionCompact_iff (f : Lp σ.Space 2 R.maximalCompactHaar) :
    f ∈ P.normalizedInductionCompact σ ↔
      ∀ (k : R.maximalCompact) (hk : (k : G) ∈ P.zeroLeviSubgroup),
        (fun x => f (x * k)) =ᵐ[R.maximalCompactHaar] fun x => σ.action ⟨k, hk⟩⁻¹ (f x) := by
  simp only [normalizedInductionCompact, Submodule.mem_iInf]
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  have h1 : ((Lp.compMeasurePreservingₗᵢ (E := σ.Space) (p := 2) ℂ (· * k)
      (R.measurePreserving_mul_right_maximalCompactHaar k)) f : R.maximalCompact → σ.Space)
        =ᵐ[R.maximalCompactHaar] fun x => f (x * k) :=
    Lp.coeFn_compMeasurePreserving f (R.measurePreserving_mul_right_maximalCompactHaar k)
  have h2 : ((σ.action ⟨k, hk⟩⁻¹).compLpL 2 R.maximalCompactHaar f : R.maximalCompact → σ.Space)
      =ᵐ[R.maximalCompactHaar] fun x => σ.action ⟨k, hk⟩⁻¹ (f x) :=
    ContinuousLinearMap.coeFn_compLpL _ f
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, sub_eq_zero, Lp.ext_iff]
  exact ⟨fun h => h1.symm.trans (h.trans h2), fun h => h1.trans (h.trans h2.symm)⟩

variable (P σ)

theorem isClosed_normalizedInductionCompact :
    IsClosed (P.normalizedInductionCompact σ : Set (Lp σ.Space 2 R.maximalCompactHaar)) := by
  simp only [normalizedInductionCompact, Submodule.coe_iInf]
  exact isClosed_iInter fun k => isClosed_iInter fun hk => ContinuousLinearMap.isClosed_ker _

instance : CompleteSpace (P.normalizedInductionCompact σ) :=
  (P.isClosed_normalizedInductionCompact σ).isComplete.completeSpace_coe

/-- The restrictions to `K` of the smooth vectors lie in the compact picture. -/
theorem normalizedInductionRestrict_mem_compact (F : P.normalizedInductionSmooth σ ν) :
    P.normalizedInductionRestrict σ ν F ∈ P.normalizedInductionCompact σ := by
  rw [mem_normalizedInductionCompact_iff]
  intro k hk
  have hF := coeFn_normalizedInductionRestrict P σ ν F
  have hF' := (R.measurePreserving_mul_right_maximalCompactHaar k).quasiMeasurePreserving.ae_eq_comp
    hF
  refine hF'.trans (Filter.EventuallyEq.trans ?_ (hF.fun_comp (σ.action ⟨k, hk⟩⁻¹)).symm)
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Function.comp_apply, Subgroup.coe_mul]
  exact apply_mul_of_mem_normalizedInductionSmooth F.2 x k hk

/-- The Hilbert space of the induced representation lies in the compact picture. -/
theorem normalizedInductionSpace_le_compact :
    P.normalizedInductionSpace σ ν ≤ P.normalizedInductionCompact σ := by
  refine Submodule.topologicalClosure_minimal _ ?_ (P.isClosed_normalizedInductionCompact σ)
  rintro _ ⟨F, rfl⟩
  exact P.normalizedInductionRestrict_mem_compact σ ν F

/-- **The identification with the compact picture by restriction to `K`**: the isometric
inclusion of the space of the induced representation into the compact picture. -/
def normalizedInductionToCompact :
    P.normalizedInductionSpace σ ν →ₗᵢ[ℂ] P.normalizedInductionCompact σ where
  toLinearMap := Submodule.inclusion (P.normalizedInductionSpace_le_compact σ ν)
  norm_map' _ := rfl

end ParabolicPair

end Induction

/-- **The compact picture and the continuity of normalized parabolic induction** (Knapp 1986,
Ch. VII, §1, printed p. 169, and §2, (3), printed p. 170, for a linear connected reductive group
and an irreducible unitary `σ`). For every linear real reductive group `R`, parabolic pair `P`,
Hilbert representation `σ` of `M` (not necessarily unitary) and `ν ∈ 𝔞*_ℂ`:

1. the restriction to `K` identifies the space of the induced representation with the compact
   picture: the closure in `L²(K, σ.Space)` of the restrictions of the smooth vectors is the
   whole space of `f` with `f(k m) = σ(m)⁻¹ f(k)` for `m ∈ K ∩ M`;
2. the left translation action of `G` on the smooth vectors extends to a jointly continuous
   representation of `G` by bounded operators on `normalizedInductionSpace P σ ν`. Since the
   smooth vectors are dense, the extension is unique. -/
def NormalizedInductionStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual),
    P.normalizedInductionSpace σ ν = P.normalizedInductionCompact σ ∧
      ∃ π : G →* (P.normalizedInductionSpace σ ν →L[ℂ] P.normalizedInductionSpace σ ν),
        Langlands.Archimedean.IsContinuousRepresentation π ∧
          ∀ (g : G) (F : P.normalizedInductionSmooth σ ν),
            π g (P.normalizedInductionEmbed σ ν F) =
              P.normalizedInductionEmbed σ ν (P.normalizedInductionTranslation σ ν g F)

end Langlands.RealReductive
