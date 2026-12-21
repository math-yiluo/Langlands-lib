import Langlands.Endoscopy.Real.ProductRealOccurrence
import Langlands.Representation.RealReductive.EllipticCartanLocalRepresentations
import Langlands.Representation.RealReductive.FullSliceFundamentalSeries
import Langlands.Representation.RealReductive.CompactCartanFundamentalSeriesProof
import Langlands.Representation.RealReductive.BlattnerCartanTraceProof
import Langlands.Representation.Archimedean.HarishChandraRegularCharacterProof

/-! # Discrete series for the scalar test from elliptic Cartan parameters -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.ProductGlobalization

open MeasureTheory RealReductive RealReductive.RealReductiveGroup
open NumberField Parameter
open scoped RealReductive NumberField

universe u v w uG uV uA
variable {A : Type uA} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type uG} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)}

/-- A genuine Cartan character with regular differential and no negative
Weyl stabilizer, for use on an elliptic Cartan. -/
structure EllipticSeed (R : RealReductiveGroup A G) (𝔥 : LieSubalgebra ℝ R.lieAlgebra)
    (P : Finset (𝔥 →ₗ[ℝ] ℂ)) where
  η : R.rhoCover 𝔥 P →* ℂˣ
  lam : 𝔥 →ₗ[ℝ] ℂ
  genuine : R.IsGenuineRhoCoverCharacter 𝔥 P η
  differential : R.IsRhoCoverDifferential 𝔥 P η lam
  regular : R.IsRegularParameter 𝔥 lam
  stabilizer : ¬ R.HasNegativeRhoCoverWeylStabilizer 𝔥 P η

variable (hc : R.IsConnectedRealPoints) (hell : R.IsEllipticCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]

namespace EllipticSeed

include hc hell hP μ in
/-- Realize the seed with trivial split character. -/
theorem realize (E : EllipticSeed R 𝔥 P) :
    ∃ π : HilbertRepresentation.{uG,uV} G, DiscreteOccurrence R 𝔥 P E.η μ 1 π := by
  let S := (R.zeroReductive (connectedRealPointsInnerType A G R hc)).identityComponent
  obtain ⟨π, Θ, hπ, hΘ, c, hn, hcoeff⟩ :=
    exists_ellipticCartanDiscreteSeries_of_regularDifferential hc hell hP
      Archimedean.harishChandraRegularCharacter.{uA,uA,uG,uV}
      (fullSliceRegularParameterExistence_of_fundamentalSeries S compactCartanFundamentalSeries
        (blattnerCartanTrace S)) μ E.genuine E.stabilizer E.differential E.regular
  exact ⟨π, hπ, E.genuine, Θ, c, hΘ, hn, hcoeff⟩

variable {s : Shape} {D : RealData.{w} s} {x : RealSum} {k : s.I → ℕ}
  {a : D.Z →* ℂˣ} {z : D.Z →* R.cartanCentralSubgroup 𝔥}

/-- The scalar test elements have logarithms with the signed plane weights
and the half sum of the positive system of the cover. -/
def HasWeights (E : EllipticSeed R 𝔥 P) (D : RealData s) (a : D.Z →* ℂˣ)
    (z : D.Z →* R.cartanCentralSubgroup 𝔥) (k : s.I → ℕ) : Prop :=
  ∀ t : D.Z, ∃ Y : R.cartanZeroLieAlgebra 𝔥,
    R.cartanZeroExp 𝔥 Y = ((z t).val : R.zeroGroup) ∧
    Nonempty (ScalarLog s k (a t) (E.lam (R.cartanZeroToCartan 𝔥 Y))
      (R.rhoFunctional 𝔥 P (R.cartanZeroToCartan 𝔥 Y)))

include hc hell hP in
/-- The scalar is the same in every discrete occurrence of the seed. -/
theorem action (E : EllipticSeed R 𝔥 P) (hx : Discrete D x k)
    (ha : a ^ 2 = 1) (hw : E.HasWeights D a z k)
    {π : HilbertRepresentation.{uG,uV} G} (ho : DiscreteOccurrence R 𝔥 P E.η μ 1 π)
    (t : D.Z) (v₀ : π.Space) :
    π.action (((z t).val : R.zeroGroup) : G) v₀ = (scalarCentre s a x t : ℂ) • v₀ := by
  obtain ⟨Y,hY,⟨L⟩⟩ := hw t
  rw [ho.action hc hell.1 hP, centralCharacter_scalar hx hc E.genuine E.differential a ha t _ Y hY L]

include hc hell hP in
/-- It suffices that the proposed packet scalar occur on a nonzero vector
for each central test element in every realization. -/
theorem centre (E : EllipticSeed R 𝔥 P) (hx : Discrete D x k) (ha : a ^ 2 = 1)
    (hw : E.HasWeights D a z k)
    (hpacket : ∀ π : HilbertRepresentation.{uG,uV} G, DiscreteOccurrence R 𝔥 P E.η μ 1 π →
      ∀ t : D.Z, ∃ v₀ : π.Space, v₀ ≠ 0 ∧
        π.action (((z t).val : R.zeroGroup) : G) v₀ = (D.centre x t : ℂ) • v₀) :
    D.centre x = scalarCentre s a x := by
  obtain ⟨π,ho⟩ := E.realize hc hell hP μ
  refine MonoidHom.ext fun t => Units.ext ?_
  obtain ⟨v₀,hne,hv⟩ := hpacket π ho t
  exact smul_left_injective ℂ hne (hv.symm.trans (E.action hc hell hP μ hx ha hw ho t v₀))

end EllipticSeed

variable {s : Shape} {D : RealData.{w} s} {x : RealSum} {k : s.I → ℕ}

include hc hell hP in
/-- A family of regular elliptic parameters with the packet identification
on vectors supplies the common real scales for a fixed scalar test. -/
theorem Discrete.common_of_seeds (hx : Discrete D x k) (B : ℕ)
    (hs : DirectSumLStatement.{0}) (hstd : D.AcceptsStandard)
    (a : D.Z →* ℂˣ) (ha : a ^ 2 = 1) (z : D.Z →* R.cartanCentralSubgroup 𝔥)
    (hf : ∀ (y : RealSum) (l : s.I → ℕ), Discrete D y l →
      ∃ E : EllipticSeed R 𝔥 P, E.HasWeights D a z l ∧
        ∀ π : HilbertRepresentation.{uG,uV} G, DiscreteOccurrence R 𝔥 P E.η μ 1 π →
          ∀ t : D.Z, ∃ v₀ : π.Space, v₀ ≠ 0 ∧
            π.action (((z t).val : R.zeroGroup) : G) v₀ = (D.centre y t : ℂ) • v₀) :
    let Q := (scalarChart D a ha).problem B s.scalarResidues hx hs hstd 1
    ∀ {K : Type u} [Field K] [NumberField K] {L : Type v} [Field L] [NumberField L]
      (T : CentralTests s K) (U : CentralTests s L) (u₀ : InfinitePlace K) (t : InfinitePlace L),
      CommonScales Q u₀ (T.corrected Q u₀ 1) t (U.corrected Q t 1) := by
  apply hx.scalar_common a ha B hs hstd
  intro y l hy
  obtain ⟨E, hw, hpacket⟩ := hf y l hy
  exact E.centre hc hell hP μ hy ha hw hpacket

end Langlands.Endoscopy.Real.ProductGlobalization
