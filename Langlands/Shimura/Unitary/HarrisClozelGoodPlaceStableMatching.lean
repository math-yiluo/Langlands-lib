import Langlands.Shimura.Unitary.HarrisClozelPlaceStableFibreMatching
import Langlands.Shimura.Unitary.HarrisClozelPlaceFibreCentralizers
import Langlands.Shimura.Unitary.HarrisClozelUnitaryGoodLevels
import Langlands.Shimura.Unitary.HarrisClozelDivisionRationalGoodPlaces
import Langlands.Shimura.Unitary.HarrisClozelDivisionChartLevels
import Langlands.Shimura.Unitary.HarrisClozelDivisionUnitaryCentralizerMeasures
import Langlands.Shimura.Unitary.UnitaryChartDatum
import Langlands.BaseChange.Unitary.RegularUnitFundamentalLemma
import Langlands.BaseChange.Unitary.FrobeniusUnitaryComparison
import Langlands.BaseChange.TwistedOrbitalEquiv

/-! # Stable fibre matching of the unit functions at the good places

At a good finite place `q` of `ℚ` for the Harris division datum, the characteristic functions of
the good levels of `G_ℚ(ℚ_q)` and `G₀(ℚ_q)` match stably on the fibre of every regular unitary
norm `1 ⊗ a` (`isPlaceStableFibreMatching_indicator_goodLevels`). The proof transports the
regular unit fundamental lemma for unramified unitary data
(`BaseChange.Unitary.unramifiedUnitaryRegularUnitFundamentalLemma`) along the chart of the good
place. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option quotPrecheck false

open MeasureTheory MeasureTheory.Measure Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula Langlands.QuotientIntegration
open Langlands.Shimura.KottwitzLocal
open scoped TensorProduct NNReal ENNReal CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

open KottwitzUnramified UnitaryFundamentalLemma

attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace subgroupBorelSpace' subgroupSecondCountable'
  QuotientIntegration.isMulRightInvariant_map

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "GQ" => divisionRationalGroup D
local notation "G₀" => D.rationalUnitaryGroupScheme

section Transport

open BaseChange BaseChange.Unitary

universe u v

/-- The Borel σ-algebra on the linear group of an unramified unitary datum, as in the statement
of the regular unit fundamental lemma. -/
local instance datumMeasurableSpace {n : ℕ} (T : UnramifiedUnitaryDatum.{u, v} n) :
    MeasurableSpace T.H := borel _

local instance datumBorelSpace {n : ℕ} (T : UnramifiedUnitaryDatum.{u, v} n) :
    BorelSpace T.H := ⟨rfl⟩

section Groups

variable {G G' : Type*} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G']
  (e : G ≃ₜ* G') {θ : G →* G} {θ' : G' →* G'} (he : ∀ x, e (θ x) = θ' (e x))

include he in
private theorem twistedConjugate_equiv_iff (x y : G) :
    IsTwistedConjugate ⊤ θ' (e x) (e y) ↔ IsTwistedConjugate ⊤ θ x y := by
  simp only [IsTwistedConjugate, Subgroup.mem_top, true_and]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨e.symm g, e.injective ?_⟩
    simpa only [twistedConj, map_mul, map_inv, he, e.apply_symm_apply] using hg
  · rintro ⟨g, hg⟩
    exact ⟨e g, by simpa only [twistedConj, map_mul, map_inv, he] using congrArg e hg⟩

/-- Representatives of twisted classes carried along an intertwining isomorphism. -/
private def mapRepresentatives {X : Set G} {X' : Set G'} (hX : ∀ x, x ∈ X ↔ e x ∈ X')
    (r : ConjugacyRepresentatives θ X) : ConjugacyRepresentatives θ' X' := by
  let eX : X ≃ X' := e.toEquiv.subtypeEquiv hX
  refine ⟨r.count, fun i => eX (r.rep i), ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := eX.surjective y
    obtain ⟨i, hi⟩ := r.covers x
    exact ⟨i, (twistedConjugate_equiv_iff e he (r.rep i) x).2 hi⟩
  · intro i j hij
    exact r.distinct i j ((twistedConjugate_equiv_iff e he (r.rep i) (r.rep j)).1 hij)

private theorem map_level_measure [MeasurableSpace G] [MeasurableSpace G'] [BorelSpace G]
    [BorelSpace G'] {mu : Measure G} (J : Subgroup G) (J' : CompactOpenLevel G')
    (hJ : ∀ x, x ∈ J ↔ e x ∈ J'.subgroup) :
    Measure.map e mu (J'.subgroup : Set G') = mu (J : Set G) := by
  have hmeas : MeasurableSet (J'.subgroup : Set G') := J'.openSubgroup.isOpen.measurableSet
  rw [Measure.map_apply (f := ⇑e) e.continuous.measurable hmeas]
  exact congrArg (fun s => mu s) (Set.ext fun x => (hJ x).symm)

end Groups

private theorem indicator_comp_equiv {G G' : Type*} [Group G] [Group G']
    (e : G → G') (J : Subgroup G) (J' : Subgroup G') (hJ : ∀ x, x ∈ J ↔ e x ∈ J') :
    Set.indicator (J' : Set G') (fun _ => (1 : ℂ)) ∘ e =
      Set.indicator (J : Set G) (fun _ => (1 : ℂ)) := by
  classical
  funext x
  simp only [Function.comp_apply, Set.indicator_apply, SetLike.mem_coe, ← hJ x]

/-- On a locally compact second countable group, centralizer measures on the twisted
centralizers of the points of a set extend to orbital measures. -/
private theorem exists_orbitalMeasures {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (τ : G →* G)
    (mu : Measure G) [mu.IsHaarMeasure] [mu.IsMulRightInvariant]
    {X : Set G} (m : ∀ x : X, Measure (twistedCentralizer τ (x : G)))
    (hClosed : ∀ x : X, IsClosed (twistedCentralizer τ x.val : Set G))
    (hHaar : ∀ x, (m x).IsHaarMeasure) (hRight : ∀ x, (m x).IsMulRightInvariant) :
    ∃ o : RegularOrbitalMeasures τ mu X, o.centralizer = m := by
  have hquot (x : X) : let _ := hRight x;
      CompatibleMeasureExists (twistedCentralizer τ x.val) mu (m x) := by
    let H := twistedCentralizer τ x.val
    let _ : LocallyCompactSpace H := (hClosed x).locallyCompactSpace
    let _ : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
    have := hHaar x
    have := hRight x
    exact compatibleMeasureExists H (hClosed x) mu (m x)
  let o : RegularOrbitalMeasures τ mu X :=
    { centralizer := m
      quotient := fun x => (hquot x).choose
      haar := hHaar
      rightInvariant := hRight
      compatible := fun x => (hquot x).choose_spec }
  exact ⟨o, rfl⟩

private theorem isCompatible_congr_centralizer {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {H : Subgroup G}
    [MeasurableSpace (LeftQuotient H)]
    {muG : Measure G}
    {mu mu' : Measure H} (h : mu = mu') {_ : mu.IsMulRightInvariant} {_ : mu'.IsMulRightInvariant}
    {ν : Measure (LeftQuotient H)} (hc : IsCompatible H muG mu ν) : IsCompatible H muG mu' ν := by
  subst h
  exact hc

/-- The restriction of the identity to equal subgroups does not move points. Stated separately so
that the kernel never compares the two subgroups. -/
private theorem subgroupContinuousMulEquiv_refl_coe {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {H K : Subgroup G}
    (h : ∀ x : G, ContinuousMulEquiv.refl G x ∈ K ↔ x ∈ H) (x : H) :
    (subgroupContinuousMulEquiv (ContinuousMulEquiv.refl G) H K h x : G) = x := rfl

variable {n : ℕ} (T : UnramifiedUnitaryDatum.{u, v} n)

/-- Elements of the twisted centralizer of `δ` commute with the twisted norm of `δ`. -/
private theorem commute_norm_of_mem_twistedCentralizer {δ z : T.H}
    (hz : z ∈ twistedCentralizer T.twist.toMonoidHom δ) : Commute z (T.norm δ) := by
  have h1 := T.norm_twistedConj z δ
  have h2 : twistedConj T.twist z δ = δ := (mem_twistedCentralizer _ _ _).1 hz
  rw [h2] at h1
  show z * T.norm δ = T.norm δ * z
  calc z * T.norm δ = z * (z⁻¹ * T.norm δ * z) := by rw [← h1]
    _ = T.norm δ * z := by group

/-- Two elements of the linear group commuting with a regular semisimple element commute. -/
private theorem commute_of_commute_regular_units {gam : T.H} (hgam : T.IsRegularSemisimple gam)
    {x y : T.H} (hx : Commute x gam) (hy : Commute y gam) : Commute x y := by
  have hx' : Commute (x : T.R) (gam : T.R) := by
    show (x : T.R) * gam = gam * x
    rw [← Units.val_mul, ← Units.val_mul, hx.eq]
  have hy' : Commute (y : T.R) (gam : T.R) := by
    show (y : T.R) * gam = gam * y
    rw [← Units.val_mul, ← Units.val_mul, hy.eq]
  have h := T.commute_of_commute_regular hgam hx' hy'
  exact Units.ext (by rw [Units.val_mul, Units.val_mul]; exact h.eq)

variable {G U : Type*} [Group G] [TopologicalSpace G] [Group U] [TopologicalSpace U]
  {θ : G →* G} {j : U →* G} (eH : G ≃ₜ* T.H) (he : ∀ y, eH (θ y) = T.twist (eH y))
  (eG : U ≃ₜ* T.G) (hj : ∀ u, ((eG u : T.G) : T.H) = eH (j u))
  {α : G} (gam : T.G) (hgα : (gam : T.H) = eH α)

include he hgα in
/-- Representatives of the twisted classes of the twisted norm fibre of `α` represent the twisted
classes of all points whose twisted norm is conjugate to `gam`. -/
private def fibreRepresentatives (r : ConjugacyRepresentatives θ {y | y * θ y = α}) :
    ConjugacyRepresentatives T.twist.toMonoidHom
      {δ | ∃ h : T.H, MulAut.conj h gam.val = T.norm δ} := by
  refine ⟨r.count, fun i => ⟨eH (r.rep i), 1, ?_⟩, ?_, ?_⟩
  · have hy : (r.rep i : G) * θ (r.rep i) = α := (r.rep i).property
    rw [map_one, MulAut.one_apply]
    show (gam : T.H) = eH (r.rep i) * T.twist (eH (r.rep i))
    rw [← he, ← map_mul, hy, hgα]
  · rintro ⟨δ, h, hh⟩
    let δ' := twistedConj T.twist h δ
    have hδ' : T.norm δ' = gam.val := by
      rw [T.norm_twistedConj, ← hh, MulAut.conj_apply]
      group
    have hmem : eH.symm δ' * θ (eH.symm δ') = α := by
      apply eH.injective
      rw [map_mul, he, eH.apply_symm_apply, ← hgα]
      exact hδ'
    obtain ⟨i, hi⟩ := r.covers ⟨eH.symm δ', hmem⟩
    refine ⟨i, ?_⟩
    have h1 : IsTwistedConjugate ⊤ T.twist.toMonoidHom (eH (r.rep i)) δ' := by
      have := (twistedConjugate_equiv_iff (θ' := T.twist.toMonoidHom) eH he (r.rep i)
        (eH.symm δ')).2 hi
      rwa [eH.apply_symm_apply] at this
    exact h1.trans (IsTwistedConjugate.symm ⟨h, Subgroup.mem_top _, rfl⟩)
  · intro i k hik
    exact r.distinct i k
      ((twistedConjugate_equiv_iff (θ' := T.twist.toMonoidHom) eH he _ _).1 hik)

include hj hgα in
private theorem mem_stableSet_iff (u : U) :
    u ∈ {u : U | ∃ g : G, j u = g⁻¹ * α * g} ↔
      eG u ∈ {x : T.G | ∃ h : T.H, MulAut.conj h gam.val = x.val} := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨(eH g)⁻¹, ?_⟩
    show MulAut.conj (eH g)⁻¹ (gam : T.H) = ((eG u : T.G) : T.H)
    rw [hj, hg, hgα, MulAut.conj_apply]
    simp only [map_mul, map_inv, inv_inv]
  · rintro ⟨h, hh⟩
    refine ⟨eH.symm h⁻¹, eH.injective ?_⟩
    rw [← hj, ← hh, MulAut.conj_apply, hgα]
    simp only [map_mul, map_inv, eH.apply_symm_apply, inv_inv]

variable [IsTopologicalGroup G] [IsTopologicalGroup U] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace U] [BorelSpace U]

set_option maxHeartbeats 1000000 in
include he hj hgα in
/-- **Transport of the unramified unitary regular unit fundamental lemma.** Let `eH : G ≃ₜ* T.H`
intertwine a twist `θ` with the twist of an unramified unitary datum `T`, let `eG : U ≃ₜ* T.G`
be compatible with `eH` along `j : U →* G`, and let `α : G` be sent to a regular semisimple
unitary element `γ`. Then the sum of the twisted orbital integrals of the characteristic function
of the level corresponding to `T.KH` over the twisted classes of the fibre `y θ(y) = α` equals the
sum of the orbital integrals of the characteristic function of the level corresponding to `T.KG`
over the classes of `U` whose image is conjugate to `α`, when the centralizer measures are all
transported from one Haar measure on the twisted centralizer of a fibre point `y₀`. -/
theorem sum_twistedOrbitalIntegral_eq_of_unitaryDatum
    (hgam : T.IsRegularSemisimple (gam : T.H))
    (KD : Subgroup G) (KU : Subgroup U)
    (hKD : ∀ x, x ∈ KD ↔ eH x ∈ T.KH.subgroup) (hKU : ∀ u, u ∈ KU ↔ eG u ∈ T.KG.subgroup)
    {y₀ : G} (hy₀ : y₀ * θ y₀ = α)
    (rD : ConjugacyRepresentatives θ {y | y * θ y = α})
    (rU : ConjugacyRepresentatives (MonoidHom.id U) {u : U | ∃ g : G, j u = g⁻¹ * α * g})
    (gU : Fin rU.count → G) (hgU : ∀ l, j (rU.rep l : U) = (gU l)⁻¹ * α * gU l)
    (mG : Measure G) (mG' : Measure U) [mG.IsHaarMeasure] [mG'.IsHaarMeasure]
    [mG.IsMulRightInvariant] [mG'.IsMulRightInvariant]
    (hvol : mG (KD : Set G) = 1) (hvol' : mG' (KU : Set U) = 1)
    (mC : Measure (twistedCentralizer θ y₀)) [mC.IsHaarMeasure] [mC.IsMulRightInvariant]
    (cD : ∀ i, twistedCentralizer θ y₀ ≃ₜ* twistedCentralizer θ (rD.rep i : G))
    (hcD : ∀ i z, (cD i z : G) = z)
    (cU : ∀ l, twistedCentralizer θ y₀ ≃ₜ* twistedCentralizer (MonoidHom.id U) (rU.rep l : U))
    (hcU : ∀ l z, j (cU l z : U) = (gU l)⁻¹ * z * gU l)
    (ν : ∀ i : Fin rD.count, Measure (LeftQuotient (twistedCentralizer θ (rD.rep i : G))))
    (ν' : ∀ l : Fin rU.count,
      Measure (LeftQuotient (twistedCentralizer (MonoidHom.id U) (rU.rep l : U))))
    (hν : ∀ i, IsCompatible _ mG (Measure.map (cD i) mC) (ν i))
    (hν' : ∀ l, IsCompatible _ mG' (Measure.map (cU l) mC) (ν' l)) :
    ∑ i, twistedOrbitalIntegral θ (rD.rep i : G) (ν i)
        (Set.indicator (KD : Set G) (fun _ => (1 : ℂ))) =
      ∑ l, twistedOrbitalIntegral (MonoidHom.id U) (rU.rep l : U) (ν' l)
        (Set.indicator (KU : Set U) (fun _ => (1 : ℂ))) := by
  classical
  let _ : LocallyCompactSpace T.H := T.locallyCompactSpace_H
  let _ : SecondCountableTopology T.H := T.secondCountableTopology_H
  let _ : LocallyCompactSpace T.G := T.isClosed_G.locallyCompactSpace
  have hFL := unramifiedUnitaryRegularUnitFundamentalLemma n T gam hgam
  dsimp only at hFL
  obtain ⟨-, -, hFL⟩ := hFL
  let rH := fibreRepresentatives T eH he gam hgα rD
  let rG := mapRepresentatives eG (θ := MonoidHom.id U) (θ' := MonoidHom.id T.G)
    (fun _ => rfl) (fun u => mem_stableSet_iff T eH eG hj gam hgα u) rU
  let mH : Measure T.H := Measure.map eH mG
  let mGG : Measure T.G := Measure.map eG mG'
  have hmH : mH.IsHaarMeasure := eH.isHaarMeasure_map mG
  have hmGG : mGG.IsHaarMeasure := eG.isHaarMeasure_map mG'
  have hmHr : mH.IsMulRightInvariant := isMulRightInvariant_map eH mG
  have hmGGr : mGG.IsMulRightInvariant := isMulRightInvariant_map eG mG'
  have hvH : mH (T.KH.subgroup : Set T.H) = 1 := by
    rw [map_level_measure eH KD T.KH hKD, hvol]
  have hvG : mGG (T.KG.subgroup : Set T.G) = 1 := by
    rw [map_level_measure eG KU T.KG hKU, hvol']
  have hn₀ : T.norm (eH y₀) = gam.val := by
    show eH y₀ * T.twist (eH y₀) = gam.val
    rw [← he, ← map_mul, hy₀, hgα]
  have hN₀ : MulAut.conj (1 : T.H) gam.val = T.norm (eH y₀) := by
    rw [map_one, MulAut.one_apply, hn₀]
  let e₀ : twistedCentralizer θ y₀ ≃ₜ* T.centralizer gam :=
    (twistedCentralizerEquiv eH θ T.twist.toMonoidHom he y₀).trans
      (T.twistedCentralizerConj hgam 1 hN₀).symm
  have he₀ (z : twistedCentralizer θ y₀) : ((e₀ z : T.G) : T.H) = eH z := by
    have h := T.twistedCentralizerConj_val hgam 1 hN₀
      ((T.twistedCentralizerConj hgam 1 hN₀).symm
        (twistedCentralizerEquiv eH θ T.twist.toMonoidHom he y₀ z))
    rw [ContinuousMulEquiv.apply_symm_apply, twistedCentralizerEquiv_apply_coe, map_one,
      MulAut.one_apply] at h
    exact h.symm
  have he₀m : Measurable ⇑e₀ := e₀.continuous.measurable
  let ν₀ : Measure (T.centralizer gam) := Measure.map e₀ mC
  have hν₀ : ν₀.IsHaarMeasure := e₀.isHaarMeasure_map mC
  have hν₀r : ν₀.IsMulRightInvariant := isMulRightInvariant_map e₀ mC
  obtain ⟨oH, hoH⟩ := exists_orbitalMeasures T.twist.toMonoidHom mH
    (X := {δ | ∃ h : T.H, MulAut.conj h gam.val = T.norm δ})
    (fun x => Measure.map (T.twistedCentralizerConj hgam x.2.choose x.2.choose_spec) ν₀)
    (fun x => isClosed_twistedCentralizer T.twist.toMonoidHom T.continuous_twist _)
    (fun x => (T.twistedCentralizerConj hgam x.2.choose x.2.choose_spec).isHaarMeasure_map ν₀)
    (fun x => isMulRightInvariant_map _ ν₀)
  obtain ⟨oG, hoG⟩ := exists_orbitalMeasures (MonoidHom.id T.G) mGG
    (X := {x : T.G | ∃ h : T.H, MulAut.conj h gam.val = x.val})
    (fun x => Measure.map (T.centralizerConj hgam x.2.choose x.2.choose_spec) ν₀)
    (fun x => isClosed_twistedCentralizer (MonoidHom.id T.G) continuous_id _)
    (fun x => (T.centralizerConj hgam x.2.choose x.2.choose_spec).isHaarMeasure_map ν₀)
    (fun x => isMulRightInvariant_map _ ν₀)
  obtain ⟨-, -, hsum⟩ := hFL rG rH mGG mH hmGG hmH hmGGr hmHr hvG hvH oG oH ν₀ hν₀
    (fun l => ⟨_, _, congrFun hoG _⟩) (fun i => ⟨_, _, congrFun hoH _⟩)
  have hz₀ (z : twistedCentralizer θ y₀) : Commute (eH z) gam.val := by
    have h := commute_norm_of_mem_twistedCentralizer T
      (twistedCentralizerEquiv eH θ T.twist.toMonoidHom he y₀ z).property
    rwa [hn₀] at h
  have hH (i : Fin rD.count) :
      twistedOrbitalIntegral T.twist.toMonoidHom (rH.rep i : T.H) (oH.quotient (rH.rep i))
          (Set.indicator (T.KH.subgroup : Set T.H) (fun _ => (1 : ℂ))) =
        twistedOrbitalIntegral θ (rD.rep i : G) (ν i)
          (Set.indicator (KD : Set G) (fun _ => (1 : ℂ))) := by
    let h := (rH.rep i).2.choose
    have hh : MulAut.conj h gam.val = T.norm (rH.rep i).val := (rH.rep i).2.choose_spec
    have hy : (rD.rep i : G) * θ (rD.rep i) = α := (rD.rep i).property
    have hnorm : T.norm (rH.rep i).val = gam.val := by
      show eH (rD.rep i) * T.twist (eH (rD.rep i)) = gam.val
      rw [← he, ← map_mul, hy, hgα]
    have hhc : Commute h gam.val := by
      have h1 := hh.trans hnorm
      rw [MulAut.conj_apply] at h1
      exact mul_inv_eq_iff_eq_mul.mp h1
    have hcent : Measure.map (twistedCentralizerEquiv eH θ T.twist.toMonoidHom he (rD.rep i : G))
        (Measure.map (cD i) mC) = oH.centralizer (rH.rep i) := by
      rw [hoH]
      dsimp only
      have hA : Measurable ⇑(twistedCentralizerEquiv eH θ T.twist.toMonoidHom he
          (rD.rep i : G)) :=
        (twistedCentralizerEquiv eH θ T.twist.toMonoidHom he (rD.rep i : G)).continuous.measurable
      have hB : Measurable ⇑(cD i) := (cD i).continuous.measurable
      have hC : Measurable ⇑(T.twistedCentralizerConj hgam h hh) :=
        (T.twistedCentralizerConj hgam h hh).continuous.measurable
      rw [Measure.map_map hA hB, Measure.map_map hC he₀m]
      congr 1
      funext z
      apply Subtype.ext
      have hc := commute_of_commute_regular_units T hgam hhc (hz₀ z)
      simp only [Function.comp_apply, twistedCentralizerEquiv_apply_coe, hcD,
        T.twistedCentralizerConj_val, MulAut.conj_apply, he₀]
      rw [hc.eq, mul_inv_cancel_right]
    have hRI := oH.rightInvariant (rH.rep i)
    have hHaar := oH.haar (rH.rep i)
    have hq : oH.quotient (rH.rep i) = Measure.map
        (twistedOrbitQuotientEquiv eH θ T.twist.toMonoidHom he (rD.rep i : G)) (ν i) := by
      have h2 := isCompatible_map_twistedOrbit eH θ T.twist.toMonoidHom he (rD.rep i : G) mG
        (Measure.map (cD i) mC) (ν i) (hν i)
      dsimp only at h2
      exact IsCompatible.unique
        (isClosed_twistedCentralizer T.twist.toMonoidHom T.continuous_twist _)
        (oH.compatible (rH.rep i)) (isCompatible_congr_centralizer hcent h2)
    rw [hq]
    have h3 := (integrable_and_twistedOrbitalIntegral_map_equiv eH θ T.twist.toMonoidHom he
      (rD.rep i : G) (ν i) (Set.indicator (T.KH.subgroup : Set T.H) (fun _ => (1 : ℂ)))).2
    rw [indicator_comp_equiv eH KD T.KH.subgroup hKD] at h3
    exact h3
  have hG (l : Fin rU.count) :
      twistedOrbitalIntegral (MonoidHom.id T.G) (rG.rep l : T.G) (oG.quotient (rG.rep l))
          (Set.indicator (T.KG.subgroup : Set T.G) (fun _ => (1 : ℂ))) =
        twistedOrbitalIntegral (MonoidHom.id U) (rU.rep l : U) (ν' l)
          (Set.indicator (KU : Set U) (fun _ => (1 : ℂ))) := by
    let h := (rG.rep l).2.choose
    have hh : MulAut.conj h gam.val = (rG.rep l).val.val := (rG.rep l).2.choose_spec
    let g := eH (gU l)
    have hh1 : h * gam.val * h⁻¹ = g⁻¹ * gam.val * g := by
      rw [← MulAut.conj_apply, hh]
      show ((eG (rU.rep l) : T.G) : T.H) = _
      rw [hj, hgU, map_mul, map_mul, map_inv, hgα]
    have hgc : Commute (g * h) gam.val := by
      show g * h * gam.val = gam.val * (g * h)
      calc g * h * gam.val = g * (h * gam.val * h⁻¹) * h := by group
        _ = g * (g⁻¹ * gam.val * g) * h := by rw [hh1]
        _ = gam.val * (g * h) := by group
    have hcent : Measure.map (twistedCentralizerEquiv eG (MonoidHom.id U) (MonoidHom.id T.G)
          (fun _ => rfl) (rU.rep l : U)) (Measure.map (cU l) mC) =
        oG.centralizer (rG.rep l) := by
      rw [hoG]
      dsimp only
      have hA : Measurable ⇑(twistedCentralizerEquiv eG (MonoidHom.id U) (MonoidHom.id T.G)
          (fun _ => rfl) (rU.rep l : U)) :=
        (twistedCentralizerEquiv eG (MonoidHom.id U) (MonoidHom.id T.G)
          (fun _ => rfl) (rU.rep l : U)).continuous.measurable
      have hB : Measurable ⇑(cU l) := (cU l).continuous.measurable
      have hC : Measurable ⇑(T.centralizerConj hgam h hh) :=
        (T.centralizerConj hgam h hh).continuous.measurable
      rw [Measure.map_map hA hB, Measure.map_map hC he₀m]
      congr 1
      funext z
      apply Subtype.ext
      apply Subtype.ext
      have hc := commute_of_commute_regular_units T hgam hgc (hz₀ z)
      simp only [Function.comp_apply, twistedCentralizerEquiv_apply_coe, hj, hcU,
        T.centralizerConj_val, MulAut.conj_apply, he₀, map_mul, map_inv]
      calc g⁻¹ * eH z * g = g⁻¹ * (eH z * (g * h)) * h⁻¹ := by group
        _ = g⁻¹ * (g * h * eH z) * h⁻¹ := by rw [hc.eq]
        _ = h * eH z * h⁻¹ := by group
    have hRI := oG.rightInvariant (rG.rep l)
    have hHaar := oG.haar (rG.rep l)
    have hq : oG.quotient (rG.rep l) = Measure.map
        (twistedOrbitQuotientEquiv eG (MonoidHom.id U) (MonoidHom.id T.G) (fun _ => rfl)
          (rU.rep l : U)) (ν' l) := by
      have h2 := isCompatible_map_twistedOrbit eG (MonoidHom.id U) (MonoidHom.id T.G)
        (fun _ => rfl) (rU.rep l : U) mG' (Measure.map (cU l) mC) (ν' l) (hν' l)
      dsimp only at h2
      exact IsCompatible.unique
        (isClosed_twistedCentralizer (MonoidHom.id T.G) continuous_id _)
        (oG.compatible (rG.rep l)) (isCompatible_congr_centralizer hcent h2)
    rw [hq]
    have h3 := (integrable_and_twistedOrbitalIntegral_map_equiv eG (MonoidHom.id U)
      (MonoidHom.id T.G) (fun _ => rfl) (rU.rep l : U) (ν' l)
      (Set.indicator (T.KG.subgroup : Set T.G) (fun _ => (1 : ℂ)))).2
    rw [indicator_comp_equiv eG KU T.KG.subgroup hKU] at h3
    exact h3
  calc _ = ∑ i : Fin rH.count, twistedOrbitalIntegral T.twist.toMonoidHom (rH.rep i : T.H)
        (oH.quotient (rH.rep i))
        (Set.indicator (T.KH.subgroup : Set T.H) (fun _ => (1 : ℂ))) :=
        Finset.sum_congr rfl fun i _ => (hH i).symm
    _ = ∑ l : Fin rG.count, twistedOrbitalIntegral (MonoidHom.id T.G) (rG.rep l : T.G)
        (oG.quotient (rG.rep l))
        (Set.indicator (T.KG.subgroup : Set T.G) (fun _ => (1 : ℂ))) := hsum.symm
    _ = _ := Finset.sum_congr rfl fun l _ => hG l

end Transport

section Chart

variable {p : ℕ} [Fact p.Prime]
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)

local notation "P" => rationalPrimePlace p
local notation "Gv" => PlaceGroupPoints ℚ GQ (.inr (rationalPrimePlace p))
local notation "Uv" => PlaceGroupPoints ℚ G₀ (.inr (rationalPrimePlace p))
local notation "jv" =>
  (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ (.inr (rationalPrimePlace p)))

private local instance (v : Place ℚ) : TopologicalSpace (placeCompletion ℚ v ⊗[ℚ] A) :=
  moduleTopology (placeCompletion ℚ v) _
private local instance (v : Place ℚ) : IsModuleTopology (placeCompletion ℚ v)
    (placeCompletion ℚ v ⊗[ℚ] A) := ⟨rfl⟩

/-- The chart isomorphism `ℚ_p ⊗_ℚ A ≃ ∏_{w ∣ p} M_n(F_w)` on unit groups, as an isomorphism of
topological groups. -/
private def chartUnitsContinuousEquiv :
    (placeCompletion ℚ (.inr P) ⊗[ℚ] A)ˣ ≃ₜ* LinearPoints F n p :=
  { Units.mapEquiv (chartEquiv c.charts).toMulEquiv with
    continuous_toFun := @Continuous.units_map _ _ _ _ KottwitzUnramified.tensorTopology _
      (chartEquiv c.charts).toMonoidHom
      (@Homeomorph.continuous _ _ KottwitzUnramified.tensorTopology _ (chartHomeomorph c.charts))
    continuous_invFun := @Continuous.units_map _ _ _ _ _ KottwitzUnramified.tensorTopology
      (chartEquiv c.charts).symm.toMonoidHom
      (@Homeomorph.continuous _ _ _ KottwitzUnramified.tensorTopology
        (@Homeomorph.symm _ _ KottwitzUnramified.tensorTopology _ (chartHomeomorph c.charts))) }

/-- The matrix coordinates `G_ℚ(ℚ_p) ≃ ∏_{w ∣ p} GL_n(F_w)` in the charts of `c`, as an
isomorphism of topological groups. -/
def divisionRationalChartContinuousEquiv : Gv ≃ₜ* LinearPoints F n p :=
  let e : Gv ≃ₜ* (placeCompletion ℚ (.inr P) ⊗[ℚ] A)ˣ :=
    FiniteAlgebraUnits.affinePointsContinuousEquiv D.rationalBasis
      (R := placeCompletion ℚ (.inr P))
  e.trans (chartUnitsContinuousEquiv D c)

theorem divisionRationalChartContinuousEquiv_apply (y : Gv) :
    divisionRationalChartContinuousEquiv D c y = divisionRationalChartUnits D c y := rfl

/-- The chart coordinates intertwine the local twist with `chartTwist c`. -/
theorem divisionRationalChartContinuousEquiv_twist (y : Gv) :
    divisionRationalChartContinuousEquiv D c (divisionRationalLocalTwist D (.inr P) y) =
      chartTwist c (divisionRationalChartContinuousEquiv D c y) := by
  rw [divisionRationalChartContinuousEquiv_apply, divisionRationalChartContinuousEquiv_apply]
  exact divisionRationalChartUnits_localTwist D c y

/-- The chart coordinates of the image of a point of `G₀(ℚ_p)` are its unitary chart unit. -/
theorem divisionRationalChartContinuousEquiv_inclusion (u : Uv) :
    divisionRationalChartContinuousEquiv D c (jv u) = chartUnit c u := by
  rw [divisionRationalChartContinuousEquiv_apply]
  apply Units.ext
  change chartEquiv c.charts (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis
    (placeCompletion ℚ (.inr P)) (jv u) : placeCompletion ℚ (.inr P) ⊗[ℚ] A) = _
  rw [affinePointsEquiv_unitaryDivisionInclusion_inr]
  rfl

variable (hunr : IsUnramifiedAt (rationalPrimePlace p) F)

/-- The chart coordinates of `G_ℚ(ℚ_p)` as an isomorphism onto the linear group of the
unramified unitary datum of the chart. -/
def divisionChartDatumEquiv : Gv ≃ₜ* (chartUnitaryDatum c hunr).H :=
  (divisionRationalChartContinuousEquiv D c).trans (chartDatumLinearEquiv c hunr).symm

theorem divisionChartDatumEquiv_apply (y : Gv) :
    divisionChartDatumEquiv D c hunr y = divisionRationalChartUnits D c y := rfl

/-- The chart coordinates intertwine the local twist with the twist of the chart datum. -/
theorem divisionChartDatumEquiv_twist (y : Gv) :
    divisionChartDatumEquiv D c hunr (divisionRationalLocalTwist D (.inr P) y) =
      (chartUnitaryDatum c hunr).twist (divisionChartDatumEquiv D c hunr y) := by
  apply (chartDatumLinearEquiv c hunr).injective
  rw [chartDatumLinearEquiv_twist]
  exact divisionRationalChartContinuousEquiv_twist D c y

/-- The unitary chart coordinates of `u ∈ G₀(ℚ_p)` are the chart coordinates of its image in
`G_ℚ(ℚ_p)`. -/
theorem chartDatumUnitaryEquiv_coe_eq (u : Uv) :
    ((chartDatumUnitaryEquiv c hunr u : (chartUnitaryDatum c hunr).G) :
        (chartUnitaryDatum c hunr).H) = divisionChartDatumEquiv D c hunr (jv u) :=
  (divisionRationalChartContinuousEquiv_inclusion D c u).symm

/-- Membership in the chart level of `G_ℚ(ℚ_p)` is membership of the chart coordinates in the
hyperspecial level of the chart datum. -/
theorem mem_divisionRationalChartLevel_iff_datum (y : Gv) :
    y ∈ divisionRationalChartLevel D c ↔
      divisionChartDatumEquiv D c hunr y ∈ (chartUnitaryDatum c hunr).KH.subgroup := by
  rw [mem_divisionRationalChartLevel_iff_linearLevel, chartDatumLinearEquiv_mem_KH]
  rfl

/-- For a regular unit `a`, the chart coordinates of the point `1 ⊗ a` are regular semisimple. -/
theorem isRegularSemisimple_divisionChartDatumEquiv_localPoint {a : Aˣ}
    (hreg : JacquetLanglands.IsRegular F A a) :
    (chartUnitaryDatum c hunr).IsRegularSemisimple
      (divisionChartDatumEquiv D c hunr (divisionRationalLocalPoint D (.inr P) a)) := by
  intro w
  show (chartEquiv c.charts (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis
    (placeCompletion ℚ (.inr P)) (divisionRationalLocalPoint D (.inr P) a) :
      placeCompletion ℚ (.inr P) ⊗[ℚ] A) w).charpoly.Separable
  rw [charpoly_chartEquiv_divisionRationalLocalPoint D c a w]
  exact hreg.map

include hunr in
/-- **Stable fibre matching on a chart.** At a rational prime `p` unramified in `F`, the
characteristic functions of the chart levels of `G_ℚ(ℚ_p)` and `G₀(ℚ_p)` match stably on the
fibre of every regular unitary norm `1 ⊗ a`, for Haar measures giving these levels volume one. -/
theorem isPlaceStableFibreMatching_indicator_chartLevels {a : Aˣ}
    (ha : a ∈ D.involution.unitary) (hreg : JacquetLanglands.IsRegular F A a)
    {y₀ : Gv} (hy₀ : y₀ ∈ placeTwistedFibre D a (.inr P))
    (rD : ConjugacyRepresentatives (divisionRationalLocalTwist D (.inr P))
      (placeTwistedFibre D a (.inr P)))
    (rU : ConjugacyRepresentatives (MonoidHom.id Uv) (placeUnitaryStableSet D a (.inr P)))
    (gU : Fin rU.count → Gv)
    (hgU : ∀ l, jv (rU.rep l : Uv) = (gU l)⁻¹ * divisionRationalLocalPoint D (.inr P) a * gU l)
    (mG : Measure Gv) (mG' : Measure Uv) [mG.IsHaarMeasure] [mG'.IsHaarMeasure]
    [mG.IsMulRightInvariant] [mG'.IsMulRightInvariant]
    (hvol : mG (divisionRationalChartLevel D c : Set Gv) = 1)
    (hvol' : mG' (CentralSimpleUnitaryData.unitaryLevel c : Set Uv) = 1) :
    IsPlaceStableFibreMatching D ha hreg (.inr P) hy₀ rD rU gU hgU mG mG'
      (Set.indicator (divisionRationalChartLevel D c : Set Gv) (fun _ => (1 : ℂ)))
      (Set.indicator (CentralSimpleUnitaryData.unitaryLevel c : Set Uv) (fun _ => (1 : ℂ))) := by
  intro mC _ _ ν ν' hν hν'
  have hfix : (chartUnitaryDatum c hunr).twist
      (divisionChartDatumEquiv D c hunr (divisionRationalLocalPoint D (.inr P) a)) =
        divisionChartDatumEquiv D c hunr (divisionRationalLocalPoint D (.inr P) a) := by
    rw [← divisionChartDatumEquiv_twist, divisionRationalLocalTwist_localPoint D ha]
  let gam : (chartUnitaryDatum c hunr).G :=
    ⟨_, ((chartUnitaryDatum c hunr).mem_G_iff _).2 hfix⟩
  let cD (j : Fin rD.count) := subgroupContinuousMulEquiv (ContinuousMulEquiv.refl Gv)
    (twistedCentralizer (divisionRationalLocalTwist D (.inr P)) y₀)
    (twistedCentralizer (divisionRationalLocalTwist D (.inr P)) (rD.rep j : Gv))
    (fun x => by
      rw [twistedCentralizer_divisionRationalLocalTwist_eq D ha hreg (.inr P) (rD.rep j).2 hy₀]
      exact Iff.rfl)
  have hνD (j : Fin rD.count) : IsCompatible _ mG (Measure.map (cD j) mC) (ν j) := by
    refine isCompatible_congr_centralizer ?_ (hν j)
    rw [transportOrbitSubgroupMeasure_eq_map]
    congr 1
  exact sum_twistedOrbitalIntegral_eq_of_unitaryDatum (chartUnitaryDatum c hunr)
    (divisionChartDatumEquiv D c hunr) (divisionChartDatumEquiv_twist D c hunr)
    (chartDatumUnitaryEquiv c hunr) (chartDatumUnitaryEquiv_coe_eq D c hunr) gam rfl
    (isRegularSemisimple_divisionChartDatumEquiv_localPoint D c hunr hreg)
    (divisionRationalChartLevel D c) (CentralSimpleUnitaryData.unitaryLevel c)
    (mem_divisionRationalChartLevel_iff_datum D c hunr) (chartDatumUnitaryEquiv_mem_KG c hunr)
    hy₀ rD rU gU hgU mG mG' hvol hvol' mC cD (fun _ z => subgroupContinuousMulEquiv_refl_coe _ z)
    (fun l => placeFibreCentralizerEquiv D ha hreg (.inr P) hy₀ (hgU l))
    (fun l z => placeFibreCentralizerEquiv_apply D ha hreg (.inr P) hy₀ (hgU l) z)
    ν ν' hνD hν'

end Chart

/-- **Stable fibre matching at the good places.** At a good finite place `q` of `ℚ`, the
characteristic functions of the good levels of `G_ℚ(ℚ_q)` and `G₀(ℚ_q)` match stably on the fibre
of every regular unitary norm `1 ⊗ a`, for Haar measures giving the good levels volume one. -/
theorem isPlaceStableFibreMatching_indicator_goodLevels {a : Aˣ}
    (ha : a ∈ D.involution.unitary) (hreg : JacquetLanglands.IsRegular F A a)
    {q : Global.FinitePlace ℚ} (hq : IsDivisionGoodPlace D q)
    {y₀ : PlaceGroupPoints ℚ GQ (.inr q)} (hy₀ : y₀ ∈ placeTwistedFibre D a (.inr q))
    (rD : ConjugacyRepresentatives (divisionRationalLocalTwist D (.inr q))
      (placeTwistedFibre D a (.inr q)))
    (rU : ConjugacyRepresentatives (MonoidHom.id (PlaceGroupPoints ℚ G₀ (.inr q)))
      (placeUnitaryStableSet D a (.inr q)))
    (gU : Fin rU.count → PlaceGroupPoints ℚ GQ (.inr q))
    (hgU : ∀ l, (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ (.inr q))
      (rU.rep l : PlaceGroupPoints ℚ G₀ (.inr q)) =
        (gU l)⁻¹ * divisionRationalLocalPoint D (.inr q) a * gU l)
    (mG : Measure (PlaceGroupPoints ℚ GQ (.inr q)))
    (mG' : Measure (PlaceGroupPoints ℚ G₀ (.inr q))) [mG.IsHaarMeasure] [mG'.IsHaarMeasure]
    [mG.IsMulRightInvariant] [mG'.IsMulRightInvariant]
    (hvol : mG (divisionGoodLevels D (.inr q) : Set (PlaceGroupPoints ℚ GQ (.inr q))) = 1)
    (hvol' : mG' (unitaryGoodLevels D (.inr q) : Set (PlaceGroupPoints ℚ G₀ (.inr q))) = 1) :
    IsPlaceStableFibreMatching D ha hreg (.inr q) hy₀ rD rU gU hgU mG mG'
      (Set.indicator (divisionGoodLevels D (.inr q) : Set (PlaceGroupPoints ℚ GQ (.inr q)))
        (fun _ => (1 : ℂ)))
      (Set.indicator (unitaryGoodLevels D (.inr q) : Set (PlaceGroupPoints ℚ G₀ (.inr q)))
        (fun _ => (1 : ℂ))) := by
  obtain ⟨p, _, rfl⟩ := exists_eq_rationalPrimePlace q
  rw [divisionGoodLevels_of_isDivisionGoodPlace D hq] at hvol ⊢
  rw [unitaryGoodLevels_of_isDivisionGoodPlace D hq] at hvol' ⊢
  exact isPlaceStableFibreMatching_indicator_chartLevels D (divisionGoodChart D hq) hq.1 ha hreg
    hy₀ rD rU gU hgU mG mG' hvol hvol'

end Langlands.Shimura.HarrisClozel
