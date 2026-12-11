import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Global.AdelesSecondCountable
import Langlands.Global.SimilitudeRationalSlice
import Langlands.Global.SimilitudeSliceEquiv
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerQuotient
import Langlands.Shimura.PEL.HarrisKottwitzRegularPointCount
import Langlands.Shimura.Unitary.KottwitzSplitChartTangentHaar

/-! # Counting covolume under finite centralizer transport -/

noncomputable section

open NumberField MeasureTheory Topology
open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.PEL.KottwitzPointCount
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace finiteAdelicMeasurableSpace
  finiteAdelicBorelSpace localPointsMeasurableSpace localPointsBorelSpace
  primeToPointsMeasurableSpace primeToPointsBorelSpace

variable {A B : Type} [Ring A] [Nontrivial A] [Algebra ℚ A] [Module.Finite ℚ A]
  [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
  (σ : AlgebraInvolution ℚ A) (τ : AlgebraInvolution ℚ B)
  (a : A ≃ₐ[ℚ] B) (ha : ∀ x, a (σ x) = τ (a x))

local notation "Af" => FiniteAdeles ℚ
local notation "e" R:max => similitudePointsContinuousEquiv σ τ R
  (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) a)
  (baseChange_congr_involution σ τ a ha R)

omit [Nontrivial A] [Module.Finite ℚ A] [Module.Finite ℚ B] in
private theorem map_finiteAdelicDiagonal :
    σ.finiteAdelicDiagonal.range.map (e Af).toMonoidHom =
      τ.finiteAdelicDiagonal.range := by
  have hr (x : σ.similitudes) :
      (e Af) (σ.finiteAdelicDiagonal x) =
        τ.finiteAdelicDiagonal (similitudesEquiv σ τ a ha x) :=
    congrArg Prod.snd (similitudeAdelicSliceEquiv_rational σ τ a ha x)
  ext x
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨similitudesEquiv σ τ a ha z, (hr z).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := (similitudesEquiv σ τ a ha).surjective z
    exact ⟨σ.finiteAdelicDiagonal w, ⟨w, rfl⟩, hr w⟩

private theorem finiteDiagonal_closedEmbedding [CompactSpace σ.realSlice] :
    IsClosedEmbedding (fun x : σ.rationalSliceSubgroup => x.val.2) := by
  let Λ := σ.rationalSliceSubgroup
  let v : Langlands.Global.FinitePlace ℚ :=
    Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩
  let : Nontrivial Af := (finiteEvaluation v).toRingHom.domain_nontrivial
  have hinj : Function.Injective (fun x : Λ => x.val.2) := by
    rintro ⟨x, ⟨g, rfl⟩⟩ ⟨y, ⟨h, rfl⟩⟩ heq
    exact Subtype.ext (congrArg σ.rationalSlicePoint (σ.diagonalPoints_injective Af heq))
  have hval : IsClosedEmbedding (Subtype.val : Λ → σ.SlicePoints) :=
    .subtypeVal (p := fun x : σ.SlicePoints => x ∈ Λ) σ.isClosed_rationalSliceSubgroup
  exact .of_continuous_injective_isClosedMap (continuous_snd.comp continuous_subtype_val)
    hinj (isClosedMap_snd_of_compactSpace.comp hval.isClosedMap)

/-- Counting-normalized finite quotient masses agree under transport of the
finite adelic measure from a centralizer with compact real slice. -/
abbrev FiniteCentralizerCovolumeTransportStatement : Prop :=
  have := ‹Nontrivial A›;
  ∀ [CompactSpace σ.realSlice]
    (μ : Measure σ.FiniteAdelicPoints) (μ' : Measure τ.FiniteAdelicPoints),
    μ.map (e Af) = μ' →
    ∀ (Q : FiniteCentralizerQuotient σ μ) (Q' : FiniteCentralizerQuotient τ μ'),
      Q.measure Set.univ = Q'.measure Set.univ

theorem finiteCentralizerCovolumeTransport :
    FiniteCentralizerCovolumeTransportStatement σ τ a ha := by
  intro _ μ μ' hμ Q Q'
  let f := e Af
  let Δ := σ.finiteAdelicDiagonal.range
  let Δ' := τ.finiteAdelicDiagonal.range
  have hf : Δ.map f.toMonoidHom = Δ' := map_finiteAdelicDiagonal σ τ a ha
  have hf' : Δ'.map f.symm.toMonoidHom = Δ := by
    rw [← hf, Subgroup.map_map,
      show f.symm.toMonoidHom.comp f.toMonoidHom = MonoidHom.id _ from
        MonoidHom.ext f.symm_apply_apply, Subgroup.map_id]
  have hμ' : μ'.map f.symm = μ := by
    have hm : Measurable (f : σ.FiniteAdelicPoints → τ.FiniteAdelicPoints) :=
      f.continuous.measurable
    have hm' : Measurable (f.symm : τ.FiniteAdelicPoints → σ.FiniteAdelicPoints) :=
      f.symm.continuous.measurable
    change μ.map f = μ' at hμ
    rw [← hμ, Measure.map_map hm' hm,
      show (f.symm : _ → _) ∘ f = id from funext f.symm_apply_apply, Measure.map_id]
  let q := LeftCosetSpace.congrHomeomorph Δ' Δ f.symm hf'
  have hcomp : IsCompatible Δ μ Measure.count (Q'.measure.map q) := by
    rw [← hμ']
    exact isCompatible_map_count f.symm hf' μ' Q'.measure Q'.compatible
  have hproj := finiteDiagonal_closedEmbedding σ
  have hrange :
      Set.range (fun x : σ.rationalSliceSubgroup => x.val.2) = (Δ : Set σ.FiniteAdelicPoints) := by
    ext x
    exact ⟨fun ⟨⟨_, ⟨g, rfl⟩⟩, hg⟩ => ⟨g, hg⟩,
      fun ⟨g, hg⟩ => ⟨⟨σ.rationalSlicePoint g, ⟨g, rfl⟩⟩, hg⟩⟩
  let : DiscreteTopology σ.rationalSliceSubgroup :=
    SetLike.isDiscrete_iff_discreteTopology.mp σ.isDiscrete_rationalSliceSubgroup
  have hd : IsDiscrete (Δ : Set σ.FiniteAdelicPoints) :=
    hrange ▸ hproj.isEmbedding.isInducing.isDiscrete_range
  have hc : IsClosed (Δ : Set σ.FiniteAdelicPoints) := hrange ▸ hproj.isClosed_range
  let := LeftCosetSpace.isFiniteMeasureOnCompacts_count Δ hd
  let : (Measure.count : Measure Δ).IsOpenPosMeasure :=
    ⟨fun _ _ h => Measure.count_ne_zero h⟩
  have hq : Measurable (q : LeftQuotient Δ' → LeftQuotient Δ) := q.continuous.measurable
  rw [Q.compatible.unique hc hcomp,
    Measure.map_apply hq MeasurableSet.univ, Set.preimage_univ]

omit [Nontrivial A] [Module.Finite ℚ A] [Module.Finite ℚ B] in
private theorem transport_pointsMap
    {S T : Type} [CommRing S] [Algebra ℚ S] [TopologicalSpace S]
    [CommRing T] [Algebra ℚ T] [TopologicalSpace T] (f : S →ₐ[ℚ] T) (x : σ.Points S) :
    τ.pointsMap f ((e S) x) = (e T) (σ.pointsMap f x) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    let b (R : Type) [CommRing R] [Algebra ℚ R] :=
      Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) a
    change changeCoefficients f (b S (x.val.1 : S ⊗[ℚ] A)) =
      b T (changeCoefficients f (x.val.1 : S ⊗[ℚ] A))
    generalize (x.val.1 : S ⊗[ℚ] A) = z
    induction z using TensorProduct.inductionOn with
    | tmul s w => rfl
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  · rfl

variable (p : ℕ) [Fact p.Prime]

omit [Nontrivial A] in
private theorem transport_localSplit (x : σ.FiniteAdelicPoints) :
    localSplit p τ ((e Af) x) =
      Prod.map (e (BaseField p)) (e (PrimeToFiniteAdeles p)) (localSplit p σ x) := by
  apply Prod.ext
  · simp only [Prod.map_fst, localSplit_apply_fst]
    exact transport_pointsMap σ τ a ha (finiteEvaluation (rationalPrimePlace p)) x
  · simp only [Prod.map_snd, localSplit_apply, finiteAdelicPointsSplit_apply_snd]
    exact transport_pointsMap σ τ a ha (primeToFiniteRestriction p).toAlgHom x

omit [Nontrivial A] in
/-- Transport of the finite adelic product measure is the product of transports
at the chosen prime and away from it. -/
abbrev SplitFiniteCentralizerMeasureTransportStatement : Prop :=
  ∀ (μp : Measure (σ.Points (BaseField p))) (μaway : Measure (σ.PrimeToPoints p)),
    ∀ [SFinite μaway],
      (splitFiniteAmbientMeasure p μp μaway).map (e Af) =
        splitFiniteAmbientMeasure p (μp.map (e (BaseField p)))
          (μaway.map (e (PrimeToFiniteAdeles p)))

omit [Nontrivial A] in
theorem splitFiniteCentralizerMeasureTransport :
    SplitFiniteCentralizerMeasureTransportStatement σ τ a ha p := by
  intro μp μaway _
  let f := e Af
  let fp := e (BaseField p)
  let fa := e (PrimeToFiniteAdeles p)
  let s := localSplit p σ
  let s' := localSplit p τ
  let : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
  let : SecondCountableTopology σ.FiniteAdelicPoints := points_secondCountableTopology σ Af
  let : SecondCountableTopology τ.FiniteAdelicPoints := points_secondCountableTopology τ Af
  let : SecondCountableTopology (σ.Points (BaseField p)) :=
    (s.symm.toHomeomorph.isEmbedding.comp
      (isEmbedding_prodMkLeft (1 : σ.PrimeToPoints p))).secondCountableTopology
  let : SecondCountableTopology (τ.Points (BaseField p)) :=
    (s'.symm.toHomeomorph.isEmbedding.comp
      (isEmbedding_prodMkLeft (1 : τ.PrimeToPoints p))).secondCountableTopology
  have hm : Measurable (f : σ.FiniteAdelicPoints → τ.FiniteAdelicPoints) :=
    f.continuous.measurable
  have hmp : Measurable (fp : σ.Points (BaseField p) → τ.Points (BaseField p)) :=
    fp.continuous.measurable
  have hma : Measurable (fa : σ.PrimeToPoints p → τ.PrimeToPoints p) :=
    fa.continuous.measurable
  have hs : Measurable (s.symm : _ → σ.FiniteAdelicPoints) := s.symm.continuous.measurable
  have hs' : Measurable (s'.symm : _ → τ.FiniteAdelicPoints) := s'.symm.continuous.measurable
  change ((μp.prod μaway).map s.symm).map f =
    ((μp.map fp).prod (μaway.map fa)).map s'.symm
  rw [Measure.map_prod_map _ _ hmp hma, Measure.map_map hm hs,
    Measure.map_map hs' (hmp.prodMap hma)]
  congr 1
  funext x
  apply s'.injective
  change s' (f (s.symm x)) = s' (s'.symm (Prod.map fp fa x))
  rw [s'.apply_symm_apply]
  exact (transport_localSplit σ τ a ha p (s.symm x)).trans
    (congrArg (Prod.map fp fa) (s.apply_symm_apply x))

end Langlands.Shimura.KottwitzGlobal
