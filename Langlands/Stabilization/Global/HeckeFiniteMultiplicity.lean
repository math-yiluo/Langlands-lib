import Langlands.Stabilization.Global.HeckeMultiplicity
import Langlands.TraceFormula.TwistedDiscrete.CountedDiscreteSpectrum
import Langlands.TraceFormula.TwistedDiscrete.FixedIsotypicTraceProof
import Langlands.TraceFormula.TwistedDiscrete.IsotypicDecompositionProof
import Langlands.Representation.Unitary.FixedVectorOperatorAlgebra

/-! # Finite multiplicities from a resolution at compact open levels -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.Analysis Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.L2Factorization Langlands.TraceFormula.IsotypicTrace
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ρ : Representation ℂ (AdelicGroupPoints F G) E} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
  (P : PointedIrreducible ρ)

local notation "H" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G

omit [LocallyOfFiniteType G.X.hom] in
/-- Intertwiners transport smooth rows with the same elliptic eigenvalue. -/
theorem SmoothEigenrow.intertwiner {y : P.space} {s : ℂ} (hy : SmoothEigenrow hs X ρ y.val s)
    {T : P.space →L[ℂ] E}
    (hT : T ∈ intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)) :
    SmoothEigenrow hs X ρ (T y) s := by
  have shift (g : H) (x v : E) : inner ℂ x (ρ g v) = inner ℂ (ρ g⁻¹ x) v := by
    simpa only [inv_inv, boundedAction_apply] using
      (UnitaryOccurrence.inner_map_left (boundedAction_inner hρ) g⁻¹ x v).symm
  have orbit (v : E) : twistedOrbit ρ 1 (T y) v =
      twistedOrbit ρ 1 y.val (ContinuousLinearMap.adjoint T v).val := by
    funext a
    rw [twistedOrbit, twistedOrbit, shift, shift (ofInfinite F G a) y.val]
    congr 1
    let z := restrictAction (boundedAction ρ hρ) P.space (P.invariant hρ)
      (ofInfinite F G a)⁻¹ y
    change inner ℂ (boundedAction ρ hρ (ofInfinite F G a)⁻¹ (T y)) v =
      inner ℂ z (ContinuousLinearMap.adjoint T v)
    rw [ContinuousLinearMap.adjoint_inner_right, show T z = _ from hT.2 _ y]
  constructor
  · intro _ _ v
    rw [orbit]
    exact hy.1 _
  · intro v
    rw [orbit, hy.2]
    exact congrArg (s * ·) (ContinuousLinearMap.adjoint_inner_right T y v)

namespace FixedSpectrum

variable {K : Subgroup (AdelicGroupPoints F G)}
    (B : FixedSpectrum hs X ρ (discretePart ρ) K)

/-- Evaluation at a unit eigenvector embeds the multiplicity space isometrically
into a single finite-dimensional block. -/
def multiplicityEmbedding {s : ℂ} (y : P.space) (hy : ‖y‖ = 1) (hb : y.val ∈ B.block s) :
    multiplicity hρ P →ₗᵢ[ℂ] B.block s := by
  let L := lift (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
    (P.minimal hρ) P.point P.norm_point
  let ev := evalIsometry (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
    (P.minimal hρ) y hy
  let j : multiplicity hρ P →ₗᵢ[ℂ] E := ev.comp L.toLinearIsometry
  refine ⟨j.toLinearMap.codRestrict (B.block s) ?_, j.norm_map⟩
  intro m
  let T : P.space →L[ℂ] E := (L m).val
  have hT : T ∈ intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) := (L m).property
  obtain ⟨⟨_, hfix⟩, he⟩ := (B.mem _ _).mp hb
  refine (B.mem s (T y)).mpr ⟨⟨isotypicPart_le_discretePart hρ _
    (intertwiner_apply_mem_isotypicPart hρ P hT y), ?_⟩, he.intertwiner hρ P hT⟩
  intro k hk
  have eq : restrictAction (boundedAction ρ hρ) P.space (P.invariant hρ) k y = y :=
    Subtype.ext (hfix k hk)
  exact (hT.2 k y).symm.trans (congrArg T eq)

include hρ B in
/-- A nonzero invariant at the given level detects a block large enough to
contain the entire multiplicity space. -/
theorem exists_multiplicityEmbedding (x : P.space) (hx : x ≠ 0)
    (hfix : ∀ k ∈ K, ρ k x.val = x.val) :
    ∃ s : ℂ, s ≠ 0 ∧ Nonempty (multiplicity hρ P →ₗᵢ[ℂ] B.block s) := by
  have hsub := (le_isotypicPart hρ P.irreducible).trans (isotypicPart_le_discretePart hρ _)
  obtain ⟨S, e, he⟩ := B.exists_basis hρ P.irreducible.2.2.1 hsub
  have hne : ∃ i, e.repr x i ≠ 0 := by
    by_contra! h
    apply hx
    apply e.repr.injective
    rw [map_zero]
    exact lp.ext (funext h)
  obtain ⟨i, hi⟩ := hne
  rcases he i with h | ⟨s, hs0, hb⟩
  · rw [e.repr_apply_apply] at hi
    exact (hi (h _ hfix)).elim
  · exact ⟨s, hs0, ⟨B.multiplicityEmbedding hρ P (e i) (e.orthonormal.1 i) hb⟩⟩

end FixedSpectrum

namespace CountedDiscreteSpectrum

variable (R : CountedDiscreteSpectrum hs ρ)

include R in
/-- A compact open subgroup of the finite adeles fixes a nonzero vector in the
irreducible copy, so one of its finite-dimensional blocks detects multiplicity. -/
theorem exists_multiplicityEmbedding (hc : ∀ x, Continuous fun g => ρ g x) :
    ∃ (U : OpenSubgroup Hf) (hU : IsCompact (U : Set Hf)) (s : ℂ),
      s ≠ 0 ∧ Nonempty (multiplicity hρ P →ₗᵢ[ℂ] (R.level U hU).block s) := by
  let π := (restrictAction (boundedAction ρ hρ) P.space (P.invariant hρ)).comp
    (ofFinite F G).toMonoidHom
  have : Nontrivial P.space := Submodule.nontrivial_iff_ne_bot.mpr P.irreducible.2.1
  have hunit (g : Hf) (x y : P.space) :
      inner ℂ (π g x) (π g y) = inner ℂ x y :=
    boundedAction_inner hρ (ofFinite F G g) x.val y.val
  have hcont (x : P.space) : Continuous fun g => π g x :=
    ((hc x.val).comp (ofFinite F G).continuous).subtype_mk (fun g => P.invariant hρ _ _ x.property)
  obtain ⟨U, hU, hne⟩ := UnitaryOccurrence.exists_fixedSpace_ne_bot hunit hcont
    (fun _ h => (finiteAdelicGroupCompactOpenBasis F G).2.mem_iff.mp h)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨U, hU, (R.level U hU).exists_multiplicityEmbedding hρ P x hx0 ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  exact congrArg Subtype.val (UnitaryOccurrence.mem_fixedSpace.mp hx g hg)

include R in
/-- Finite multiplicity for each irreducible subrepresentation. -/
theorem finiteDimensional_multiplicity (hc : ∀ x, Continuous fun g => ρ g x) :
    FiniteDimensional ℂ (multiplicity hρ P) := by
  obtain ⟨U, hU, s, _, ⟨j⟩⟩ := R.exists_multiplicityEmbedding hρ P hc
  have := (R.level U hU).finite s
  exact FiniteDimensional.of_injective j.toLinearMap j.injective

end CountedDiscreteSpectrum

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem nontrivial_multiplicity : Nontrivial (multiplicity hρ P) := by
  have h : P.point.val ∈ multiplicity hρ P := by
    exact ⟨⟨P.space.subtypeL, subtype_mem_intertwiners _ _ _ _ le_top⟩, rfl⟩
  refine ⟨⟨⟨P.point.val, h⟩, 0, ?_⟩⟩
  intro e
  have hz : P.point = 0 :=
    Subtype.ext (congrArg (fun m : multiplicity hρ P => m.val) e)
  simpa [hz] using P.norm_point

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Global.HeckeDiscrete

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (D : HeckeDiscrete X)
    {d : ℕ} {hs : SmoothOfRelativeDimension d X.G.X.hom}
    (R : CountedDiscreteSpectrum hs
      (canonicalL2RightAction F X.G centralSplitTorusCharacter.{0} D.reductive))

include R in
/-- Every constituent in the ordinary discrete spectrum has finite multiplicity. -/
theorem finiteDimensional_multSpace (a : D.Parts) : FiniteDimensional ℂ (D.multSpace a) :=
  R.finiteDimensional_multiplicity D.regular.isometry (D.copyOf a) D.regular.continuous

include R in
/-- In particular the character coefficient of each isotypic part is positive. -/
theorem mult_pos (a : D.Parts) : 0 < D.mult a := by
  have : Nontrivial (D.multSpace a) := nontrivial_multiplicity D.regular.isometry (D.copyOf a)
  have := D.finiteDimensional_multSpace R a
  exact Module.finrank_pos

end Langlands.Stabilization.Global.HeckeDiscrete
