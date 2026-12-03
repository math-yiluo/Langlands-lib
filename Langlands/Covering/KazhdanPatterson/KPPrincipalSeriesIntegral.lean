import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesWeyl
import Langlands.Covering.KazhdanPatterson.OppositeCoverParabolic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # The standard scalar intertwining integral on genuine principal series -/

noncomputable section

open MeasureTheory TopologicalSpace

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The lifted radical intersection `U₊* ∩ g U₋* g⁻¹` used for the standard integral.
    For a permutation lift `g` of `w`, the root condition is `α > 0` and `w⁻¹ α < 0`. -/
def kpIntertwiningSubgroup (g : σ.Extension) : Subgroup σ.Extension :=
  letI := D.topology
  let B := BlockShape.singletons r
  (kpParabolicTriple σ D hn B).U ⊓
    (kpOppositeParabolicTriple σ D hn B).U.comap (MulAut.conj g⁻¹).toMonoidHom

/-- The integral is over a closed subgroup for the open-splitting topology. -/
theorem isClosed_kpIntertwiningSubgroup (g : σ.Extension) :
    letI := D.topology
    IsClosed (kpIntertwiningSubgroup σ D hn g : Set σ.Extension) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let B := BlockShape.singletons r
  exact (kpParabolicTriple σ D hn B).closed_U.inter
    ((kpOppositeParabolicTriple σ D hn B).closed_U.preimage
      ((continuous_const.mul continuous_id).mul continuous_const))

/-- The Borel measurable structure of the subgroup with its inherited topology. -/
abbrev kpIntertwiningBorel (g : σ.Extension) : MeasurableSpace (kpIntertwiningSubgroup σ D hn g) :=
  letI := D.topology
  borel _

/-- Existence of Haar measure on the actual lifted radical intersection. -/
theorem exists_kpIntertwiningHaarMeasure (g : σ.Extension) :
    letI := D.topology
    letI := kpIntertwiningBorel σ D hn g
    ∃ μ : Measure (kpIntertwiningSubgroup σ D hn g), μ.IsHaarMeasure := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let E := kpIntertwiningSubgroup σ D hn g
  let : MeasurableSpace E := kpIntertwiningBorel σ D hn g
  let : BorelSpace E := ⟨rfl⟩
  let : LocallyCompactSpace E := (isClosed_kpIntertwiningSubgroup σ D hn g).locallyCompactSpace
  let K : PositiveCompacts E := Classical.arbitrary _
  exact ⟨Measure.haarMeasure K, Measure.isHaarMeasure_haarMeasure K⟩

variable {σ D} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- An equivariant linear map between the actual two normalized induced objects. -/
abbrev KPPrincipalSeriesIntertwiner (P Q : KPPrincipalSeriesCharacter σ D ε) :=
  letI := D.topology
  (P.principalSeries hn).obj.representation.IntertwiningMap (Q.principalSeries hn).obj.representation

/-- The standard integral formula with absolute convergence on every input and at every
    evaluation point, for the supplied measure on the lifted radical intersection. -/
def HasKPIntertwiningIntegral (P : KPPrincipalSeriesCharacter σ D ε)
    {w : Equiv.Perm (Fin r)} {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation r F w)
    (μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g))
    (I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg)) : Prop :=
  letI := D.topology
  ∀ (f : (P.principalSeries hn).obj) (x : σ.Extension),
    let integrand := fun a : kpIntertwiningSubgroup σ D hn g => P.scalarValue hn f (g⁻¹ * a.val * x)
    Integrable integrand μ ∧ (P.weylTwist hg).scalarValue hn (I f) x = ∫ a, integrand a ∂μ

/-- For fixed data and measure, the absolutely convergent scalar integral determines at
    most one intertwiner into the Weyl-twisted principal series. -/
theorem HasKPIntertwiningIntegral.unique {P : KPPrincipalSeriesCharacter σ D ε}
    {w : Equiv.Perm (Fin r)} {g : σ.Extension}
    {hg : projection σ g = GeneralLinear.permutation r F w}
    {μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)}
    {I J : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg)}
    (hI : HasKPIntertwiningIntegral hn P hg μ I) (hJ : HasKPIntertwiningIntegral hn P hg μ J) :
    I = J := by
  let : TopologicalSpace σ.Extension := D.topology
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply (P.weylTwist hg).scalarValue_injective hn
  funext x
  exact (hI f x).2.trans (hJ f x).2.symm

end Langlands.KazhdanPatterson
