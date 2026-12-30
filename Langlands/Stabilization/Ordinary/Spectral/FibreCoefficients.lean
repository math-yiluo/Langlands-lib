import Langlands.Stabilization.Ordinary.Spectral.ProductDensity
import Langlands.Stabilization.Ordinary.Spectral.LevelMeasures
import Langlands.Stabilization.Ordinary.Spectral.MixedInversion
import Langlands.TraceFormula.Ordinary.CommonCentre

/-! Finite row inversion from local moments and endoscopic height expansions. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical CompactlySupported
open Langlands.GroupScheme Langlands.TraceFormula.Ordinary Langlands.Global

namespace Langlands.Stabilization.Ordinary.Spectral.FibreInversion

open KernelRank
attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  CentralDatum.Level.Measures.haar CentralDatum.Level.secondCountableDomain

universe l

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} {D : L.CharacterData.{0,l}} {M : S.Levi}
    (P : FibreInversion D M) {π : L.Rep.{0} M}
    {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (C : ProductFibres (L.atLevi M) X)
    {Q : ∀ v : (L.atLevi M).V, Factors (PlaceGroupPoints F (B.group M).G v.val)}
    (R : Factors.Realization (D.measures M) Q)

/-- For each outer index expand the density once. Each middle index uses the
same coefficients in its local integrals and the same weights in all branches. -/
def MatchesOnFibres (π : L.Rep.{0} M) : Prop :=
  ∀ i : Factors.Index Q, ∃ (n : ℕ) (w : X → Fin n → ℂ)
      (c : X → Fin n → ∀ v : (L.atLevi M).V, C(C.H v, ℂ)),
    (∀ᵐ x ∂ν, ∀ᵐ y ∂Measure.pi C.dy, (R.level i).density π (C.point (x,y)) =
      ∑ t, w x t * ∏ v, c x t v (y v)) ∧
    ∀ k : Factors.Index Q, ∃ g : X → Fin n → P.LocalTests,
      (∀ᵐ x ∂ν, ∀ t v, C.moment k x v (c x t v) =
        (P.place v).trace (P.place v).chosen (g x t v)) ∧
      ∀ j : P.Choices, (P.fibre j).Expansion
        ((R.level i).test (LevelKernel.middle R.level k)) ν w
        (fun x t => P.localRow j (g x t) ∘ P.loc j)

variable [SFinite ν]

theorem integrated_of_moments
    (hp : MeasurePreserving C.point (ν.prod (Measure.pi C.dy)) (D.measures M).dg)
    (h : P.MatchesOnFibres ν C R π) (i k : Factors.Index Q) :
    P.Integrated ν π ((R.level i).test (LevelKernel.middle R.level k)) := by
  obtain ⟨n,w,c,hc,hk⟩ := h i
  obtain ⟨g,hg,he⟩ := hk k
  refine ⟨n,w,g,?_,he⟩
  refine (C.trace_product R π i k hp (D.traceable M π) w c hc).trans ?_
  apply integral_congr_ae
  filter_upwards [hg] with x hx
  exact Finset.sum_congr rfl fun t _ => congrArg (w x t * ·)
    (Finset.prod_congr rfl fun v _ => hx t v)

private theorem select {I : Type*} [DecidableEq I] (d : I →₀ ℂ) (ρ : I) :
    (∑ σ ∈ d.support, d σ * (if σ = ρ then (1 : ℂ) else 0)) = d ρ := by
  rw [Finset.sum_eq_single ρ]
  · simp
  · intro σ _ hn
    simp [hn]
  · intro hn
    simp [Finsupp.notMem_support_iff.mp hn]

omit [SFinite ν] in
/-- The inverse holds in the finitely supported coefficient space, including
at representations absent from all branch supports. -/
theorem recovered_row
    (h : ∀ i k : Factors.Index Q,
      P.Integrated ν π ((R.level i).test (LevelKernel.middle R.level k))) :
    (∑ j : P.Choices, P.coefficient j • (P.branch j).T.delta) = Finsupp.single π 1 := by
  ext ρ
  have he := P.mixed_recover ν R h (fun σ => if σ = ρ then (1 : ℂ) else 0)
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  refine Eq.trans ?_ he
  exact Finset.sum_congr rfl fun j _ => congrArg (P.coefficient j * ·)
    (select (P.branch j).T.delta ρ).symm

theorem levi_reductive (B : LeviInputs S) (M : S.Levi) : IsConnectedReductive (B.group M).G := by
  obtain ⟨p,hp⟩ := M.property
  obtain ⟨z,rfl⟩ := semistandardSpectralDynamicCoverage F S.G S.reductive S.T S.i S.maximal p
  refine dynamicCentralizerReductive F S.G S.reductive (CommGroupScheme.groupHom z ≫ S.i)
    _ _ (B.closed_inclusion M) ?_
  change Dynamic.centralizer (CommGroupScheme.groupHom z ≫ S.i) = M.val at hp
  rw [hp]
  exact B.represents M

variable {E : NumberField.InfinitePlace F → Type} [∀ w, Ring (E w)]
    [∀ w, Algebra ℝ (E w)] [∀ w, FiniteDimensional ℝ (E w)] [∀ w, TopologicalSpace (E w)]
    [∀ w, IsModuleTopology ℝ (E w)]

/-- Apply the ordinary coefficient inversion and weighted character comparison
to mixed kernels on the represented inducing Levi. -/
theorem inversion_on_level (T : LevelModel (E := E) (L.atLevi M))
    (hp : MeasurePreserving C.point (ν.prod (Measure.pi C.dy)) (D.measures M).dg)
    (h : P.MatchesOnFibres ν C (T.realization (D.measures M) (B.group M).smooth
      (levi_reductive B M)) π) :
    (∑ j : P.Choices, P.coefficient j • (P.branch j).T.delta) = Finsupp.single π 1 ∧
      ∀ f : L.Tests S.ambient, P.endoscopic f = invariantCharacter D M π f := by
  let R := T.realization (D.measures M) (B.group M).smooth (levi_reductive B M)
  have hi := P.integrated_of_moments ν C R hp h
  exact ⟨P.recovered_row ν R hi, P.mixed_endoscopic_eq ν R hi⟩

end Langlands.Stabilization.Ordinary.Spectral.FibreInversion

#check Langlands.Stabilization.Ordinary.Spectral.FibreInversion.MatchesOnFibres
#check Langlands.Stabilization.Ordinary.Spectral.FibreInversion.inversion_on_level
