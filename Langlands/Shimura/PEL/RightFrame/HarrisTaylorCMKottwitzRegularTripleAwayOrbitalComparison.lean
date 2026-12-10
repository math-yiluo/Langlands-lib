import Langlands.BaseChange.TwistedOrbitalConjugation
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularAwayCentralizerTransport

/-! # Prime-to-`p` orbital integrals of count triples and rational lifts -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure Topology
open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.PEL.KottwitzPointCount

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace primeToPointsMeasurableSpace
  primeToPointsBorelSpace

private theorem orbitalIntegral_eq_of_pointwise_conj
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X]
    (m : Measure G) [m.IsMulLeftInvariant] {x y k : G} (hk : k * x * k⁻¹ = y)
    (ρ : Measure X) (e : X → twistedCentralizer (MonoidHom.id G) x)
    (e' : X → twistedCentralizer (MonoidHom.id G) y)
    (he : Measurable e) (hconj : ∀ z, (e' z).val = k * (e z).val * k⁻¹)
    {μ : Measure (twistedCentralizer (MonoidHom.id G) x)} [μ.IsMulRightInvariant]
    (hμ : ρ.map e = μ) [(ρ.map e').IsMulRightInvariant] [(ρ.map e').IsHaarMeasure]
    {ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) x))}
    {ν' : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) y))}
    (hν : IsCompatible (twistedCentralizer (MonoidHom.id G) x) m μ ν)
    (hν' : IsCompatible (twistedCentralizer (MonoidHom.id G) y) m (ρ.map e') ν')
    (f : G → ℂ) : orbitalIntegral x ν f = orbitalIntegral y ν' f := by
  have hy : twistedConj (MonoidHom.id G) k⁻¹ x = y := by
    simpa only [twistedConj_apply, inv_inv, MonoidHom.id_apply] using hk
  clear hk
  subst y
  let c := BaseChange.twistedCentralizerConj (MonoidHom.id G) x k⁻¹
  have hc : e' = c ∘ e := by
    funext z
    apply Subtype.ext
    simpa only [Function.comp_apply, c, BaseChange.twistedCentralizerConj_apply_coe, inv_inv]
      using hconj z
  have hmap : ρ.map e' = μ.map c := by
    have hcmeas : Measurable (c : _ → _) := c.continuous.measurable
    rw [hc, ← Measure.map_map hcmeas he, hμ]
  have hcompat := isCompatible_map_twistedConj (MonoidHom.id G) x k⁻¹ μ (ρ.map e') m hmap ν hν
  have hquot := IsCompatible.unique (isClosed_twistedCentralizer_id _) hν' hcompat
  rw [hquot]
  exact (twistedOrbitalIntegral_map_conj (MonoidHom.id G) x k⁻¹ ν f).2.symm

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A]
  [Algebra E A] [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n} {p : ℕ} [Fact p.Prime]
  {a : RegularRationalStableClass D}
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
  {T : TestDatum.{0, 0, 0, 0} c θ nfun j}

private local instance (F : PadicField.{0} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

local notation "σ" => D.rationalInvolution
local notation "Gaway" => (σ).PrimeToPoints p
local notation "Zaway" x:max => twistedCentralizer (MonoidHom.id Gaway) x
local notation "away" x:max => (localSplit p σ ((σ).finiteAdelicDiagonal x)).2

/-- Ordinary conjugacy of the away entries identifies the orbital integrals
when the count and geometric measures are transported from one regular
rational centralizer. -/
abbrev RegularTripleAwayOrbitalComparisonStatement
    (M : RegularStableCentralizerMeasures D a p)
    {t : KottwitzTriple D p T.extension.field.Carrier} {μaway : Measure Gaway}
    {μext : letI := T.extension.localData.topology
      Measure T.ExtensionPoints}
    (I : RegularTripleOrbitalData T t μaway μext) (ζ : (σ).similitudes) : Prop :=
  ∀ [μaway.IsMulLeftInvariant], D.IsDivision → IsRegularRational D M.reference →
    ∀ (e₀ : RegularCentralizerTransport D M.reference t.rational)
      (e₁ : RegularCentralizerTransport D M.reference ζ),
      M.finite.away.map (e₀.pointsContinuousEquiv (PrimeToFiniteAdeles p)) = I.finite.away →
      ∀ (k : Gaway), k * t.away * k⁻¹ = away ζ →
        let μ := M.finite.away.map ((e₁.pointsContinuousEquiv (PrimeToFiniteAdeles p)).trans
          (centralizerAwayContinuousEquiv p ζ))
        ∀ [μ.IsMulRightInvariant] [μ.IsHaarMeasure]
          (ν : Measure (LeftQuotient (Zaway (away ζ)))),
          IsCompatible (Zaway (away ζ)) μaway μ ν →
          ∀ f : Gaway → ℂ,
            orbitalIntegral t.away (I.away.quotient ⟨t.away, Set.mem_singleton _⟩) f =
              orbitalIntegral (away ζ) ν f

theorem regularTripleAwayOrbitalComparison
    (M : RegularStableCentralizerMeasures D a p)
    {t : KottwitzTriple D p T.extension.field.Carrier} {μaway : Measure Gaway}
    {μext : letI := T.extension.localData.topology
      Measure T.ExtensionPoints}
    (I : RegularTripleOrbitalData T t μaway μext) {ζ : (σ).similitudes} :
    RegularTripleAwayOrbitalComparisonStatement M I ζ := by
  intro _ hD hγ e₀ e₁ hfinite k hk μ _ _ ν hν f
  let V := PrimeToFiniteAdeles p
  let e := (e₀.pointsContinuousEquiv V).trans I.awayEquiv
  let e' := (e₁.pointsContinuousEquiv V).trans (centralizerAwayContinuousEquiv p ζ)
  let x : ({t.away} : Set Gaway) := ⟨t.away, Set.mem_singleton _⟩
  let m := I.away.centralizer x
  let : m.IsMulRightInvariant := I.away.rightInvariant x
  let : T2Space V := t2Space_primeToFiniteAdeles p
  let : T2Space Gaway := (σ).points_t2Space V
  let Gp := (σ).Points (FiniteCompletion ℚ (rationalPrimePlace p))
  let : LocallyCompactSpace (Gp × Gaway) :=
    (localSplit p σ).toHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let : LocallyCompactSpace Gaway := (isOpenQuotientMap_snd (X := Gp)).locallyCompactSpace
  have hmap : M.finite.away.map e = m := by
    change M.finite.away.map (I.awayEquiv ∘ e₀.pointsContinuousEquiv V) = m
    have he₀ : Measurable (e₀.pointsContinuousEquiv V : _ → _) :=
      (e₀.pointsContinuousEquiv V).continuous.measurable
    have hI : Measurable (I.awayEquiv : _ → _) := I.awayEquiv.continuous.measurable
    rw [← Measure.map_map hI he₀, hfinite, I.finite_away]
    exact MeasurableEquiv.map_map_symm I.awayEquiv.toHomeomorph.toMeasurableEquiv
  have hpoint z : (e' z).val = k * (e z).val * k⁻¹ :=
    regularTriple_awayEquiv_eq_conj I hD hγ e₀ e₁ k hk z
  exact orbitalIntegral_eq_of_pointwise_conj μaway hk M.finite.away e e'
    e.continuous.measurable hpoint hmap (I.away.compatible x) hν f

end Langlands.Shimura.KottwitzGlobal
