import Langlands.Shimura.PEL.HarrisEllipticCoefficientTrace
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularGeometricEllipticTerm
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularGeometricFibreSum
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularGeometricLiftAtPTangent
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularLiftOrbitalComparison
import Langlands.Shimura.Unitary.KottwitzOrbitalMeasuresAtRepresentatives

/-! # The common normalization on an elliptic geometric fibre -/

noncomputable section

open NumberField MeasureTheory Topology
open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzReal
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.PEL.KottwitzPointCount
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.KottwitzGlobal

open private realRepresentatives real_average_conj from
  Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularGeometricFibreSum

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace localPointsMeasurableSpace
  localPointsBorelSpace primeToPointsMeasurableSpace primeToPointsBorelSpace

private theorem ordinary_iff_twisted {G : Type*} [Group G] {x y : G} :
    IsConj x y ↔ IsTwistedConjugate ⊤ (MonoidHom.id G) x y := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := isConj_iff.mp h
    exact ⟨k⁻¹, Subgroup.mem_top _, by simpa only [twistedConj, MonoidHom.id_apply, inv_inv] using hk⟩
  · rintro ⟨k, _, hk⟩
    change k⁻¹ * x * k = y at hk
    exact isConj_iff.mpr ⟨k⁻¹, by simpa only [inv_inv] using hk⟩

private def replaceReps {G : Type*} [Group G] {X Y : Set G}
    (r : ConjugacyRepresentatives (MonoidHom.id G) X) (hXY : ∀ x, x ∈ Y → x ∈ X)
    (y : Fin r.count → Y) (hy : ∀ i, IsConj (r.rep i : G) (y i)) :
    ConjugacyRepresentatives (MonoidHom.id G) Y where
  count := r.count
  rep := y
  covers z := by
    obtain ⟨i, hi⟩ := r.covers ⟨z.val, hXY _ z.property⟩
    exact ⟨i, ordinary_iff_twisted.mp ((hy i).symm.trans (ordinary_iff_twisted.mpr hi))⟩
  distinct i k h := r.distinct i k
    (ordinary_iff_twisted.mp ((hy i).trans ((ordinary_iff_twisted.mpr h).trans (hy k).symm)))

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A]
  [Algebra E A] [Algebra ℚ A] [IsScalarTower E K A] [IsScalarTower ℚ E A]
  [IsScalarTower ℚ K A] [Module.Finite ℚ A] {n p : ℕ} [Fact p.Prime]
  {D : CentralSimpleUnitaryData E K A n} {a : RegularRationalStableClass D}
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

private local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

local notation "σ" => D.rationalInvolution
local notation "Fp" => BaseField p
local notation "G₁" => normOne σ
local notation "Gℝ" => (σ).Points ℝ
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "Gp" => LocalPoints D.toSecondKindInvolution (rationalPrimePlace p)
local notation "Gaway" => (σ).PrimeToPoints p
local notation "diag" x:max => ((σ).diagonalPoints Fp x : Gp)
local notation "γr" x:max => (σ).diagonalPoints ℝ x
local notation "γf" x:max => (σ).finiteAdelicDiagonal x
local notation "γp" x:max => (localSplit p σ (γf x)).1
local notation "γaway" x:max => (localSplit p σ (γf x)).2
local notation "Caway" x:max => twistedCentralizer (MonoidHom.id Gaway) (γaway x)
local notation "τ" x:max => (σ).similitudeCentralizerInvolution x
local notation "χ" x:max => LinearMap.trace ℂ (ℂ ⊗[L] W)
  (D.coefficientRepresentation ρ (γr x))
local notation "Fibre" x:max => {b : RegularAdelicClass D a //
  regularAdelicAwayClass D p a b = ConjClasses.mk x}
local notation "StableAtP" x:max => {y : Gp | KottwitzLocal.IsStablyConjugate (diag x) y}

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
private theorem lift_atP_eq_diagonal (ζ : (σ).similitudes) : γp ζ = diag ζ := by
  rw [localSplit_apply_fst, finiteLocalMap_diagonal]

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
private theorem lift_away_eq_diagonal (ζ : (σ).similitudes) :
    γaway ζ = (σ).diagonalPoints (PrimeToFiniteAdeles p) ζ := by
  simp only [localSplit_apply, finiteAdelicPointsSplit_apply_snd]
  exact (σ).pointsMap_diagonalPoints _ ζ

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
private theorem stableAtP_iff_conj {y z : Gp} :
    KottwitzLocal.IsStablyConjugate y z ↔ IsConj (baseGeometricPoints y) (baseGeometricPoints z) := by
  unfold KottwitzLocal.IsStablyConjugate
  rw [isConj_comm, isConj_iff]
  exact ⟨fun ⟨k, hk⟩ => ⟨k⁻¹, by simpa only [inv_inv] using hk⟩,
    fun ⟨k, hk⟩ => ⟨k⁻¹, by simpa only [inv_inv] using hk⟩⟩

/-- In a regular elliptic geometric fibre, the \(p\)-orbital measures can be
chosen on rational lifts with the common reference tangent normalization.
The away orbital integral is constant across the fibre and the real sum
contributes the coefficient trace. -/
abbrev RegularEllipticGeometricFibreNormalizationStatement
    (M : RegularStableCentralizerMeasures D a p)
    (R : ReferenceCentralizerHaar (diag M.reference)) : Prop :=
  ∀ [SecondCountableTopology Gf] [CompactSpace (τ M.reference).realSlice],
    D.IsDivision → IsRegularRational D M.reference →
    R.measure = M.finite.atP.map ((σ).similitudeCentralizerPointsContinuousEquiv M.reference Fp) →
    ∀ (Q : FiniteCentralizerQuotient (τ M.reference) M.finite.product)
      (x : Gaway),
    (⟨a.representative.val, x, 1⟩ : KottwitzTriple D p ℚ).HasMatchingAwayComponents →
    ∀ (m₁ : Measure G₁) (mp : Measure Gp) (maway : Measure Gaway)
      [m₁.IsHaarMeasure] [mp.IsHaarMeasure] [maway.IsHaarMeasure],
    let m := realFiniteAmbientMeasure m₁ (splitFiniteAmbientMeasure p mp maway)
    m.IsMulRightInvariant →
    ∀ (r : ∀ b : Fibre x, RegularAdelicLift D a b.val)
      (d : ∀ b : Fibre x, RegularGeometricOrbitalData D M m (r b).val),
    (∀ b, (d b).measures.rational Set.univ = M.rational Set.univ) →
    let γ := γr a.representative.val
    ∀ (f : Gℝ → ℂ),
    KottwitzReal.IsRegularSemisimple D C γ → KottwitzReal.IsElliptic D C γ → Continuous f →
    KottwitzReal.HasStableOrbitalValuesAt D C ρ m₁ f γ →
    ∀ (_ : KottwitzReal.StableClassMeasures D C m₁ γ)
      (_ : ConjugacyRepresentatives (MonoidHom.id Gp) (StableAtP M.reference)),
    ∃ b₀ : Fibre x,
      let ζ := (r b₀).val
      let μ := M.finite.away.map (((d b₀).transport.pointsContinuousEquiv (PrimeToFiniteAdeles p)).trans
        (centralizerAwayContinuousEquiv p ζ))
      μ.IsHaarMeasure ∧ ∃ (hμR : μ.IsMulRightInvariant),
        letI := hμR
        ∃ (ν : Measure (LeftQuotient (Caway ζ))),
        IsCompatible (Caway ζ) maway μ ν ∧
        ∃ (rP : ConjugacyRepresentatives (MonoidHom.id Gp) (StableAtP M.reference))
          (oP : RegularOrbitalMeasures (MonoidHom.id Gp) mp (StableAtP M.reference)),
        (∀ i, R.volume.AssociatedOrdinaryHaar (rP.rep i : Gp) (oP.centralizer (rP.rep i))) ∧
        ∀ (fp : Gp → ℂ) (fa : Gaway → ℂ),
          (∑ᶠ b : Fibre x, (relativeHasseMultiplicity D M.reference : ℂ) *
            (d b).measures.term (orbitTest σ f
              (fun y => fp (localSplit p σ y).1 * fa (localSplit p σ y).2) (r b).val)) =
          ((relativeHasseMultiplicity D M.reference : ℂ) * (Q.covolume : ℂ) *
            orbitalIntegral (γaway ζ) ν fa * χ M.reference) *
          ∑ i, orbitalIntegral (rP.rep i : Gp) (oP.quotient (rP.rep i)) fp

set_option maxHeartbeats 2400000 in
theorem regularEllipticGeometricFibreNormalization
    {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {θ : ℂ →+* PadicAlgCl p} (Cp : GeometricChart c θ)
    (M : RegularStableCentralizerMeasures D a p)
    (R : ReferenceCentralizerHaar (diag M.reference)) :
    RegularEllipticGeometricFibreNormalizationStatement C ρ M R := by
  classical
  intro _ _ hD hγ hR Q x hAway m₁ mp maway _ _ _ m hm r d hr γ f hregular hell hf hvalues rReal rp
  let : IsSimpleRing A := D.simple
  let Aaway := PrimeToFiniteAdeles p
  let : T2Space Aaway := t2Space_primeToFiniteAdeles p
  let : T2Space Gaway := (σ).points_t2Space Aaway
  let : T2Space Gp := (σ).points_t2Space Fp
  let : LocallyCompactSpace (Gp × Gaway) :=
    (localSplit p σ).toHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let : LocallyCompactSpace Gaway := (isOpenQuotientMap_snd (X := Gp)).locallyCompactSpace
  let : LocallyCompactSpace Gp := (isOpenQuotientMap_fst (Y := Gaway)).locallyCompactSpace
  let ζ (b : Fibre x) := (r b).val
  let e (b : Fibre x) := (d b).transport
  let ep (b : Fibre x) := (e b).pointsContinuousEquiv Fp |>.trans
    (centralizerAtPContinuousEquiv p (ζ b))
  let ea (b : Fibre x) := (e b).pointsContinuousEquiv Aaway |>.trans
    (centralizerAwayContinuousEquiv p (ζ b))
  have hdata (b : Fibre x) := regularGeometricEllipticTerm M Q m₁ mp maway hm (d b) (hr b)
  choose hpH haH hpR haR qp qa hqp hqa hterm using hdata
  have hstableP : IsConj (baseGeometricPoints (diag a.representative.val))
      (baseGeometricPoints (diag M.reference)) := by
    simpa only [baseGeometricPoints, pointsMap_diagonalPoints] using
      (IsGeometricallyConjugate.overField (L := PadicAlgCl p) M.sameClass)
  have hX (y : Gp) : y ∈ StableAtP a.representative.val ↔ y ∈ StableAtP M.reference := by
    change KottwitzLocal.IsStablyConjugate _ _ ↔ KottwitzLocal.IsStablyConjugate _ _
    rw [stableAtP_iff_conj, stableAtP_iff_conj]
    exact ⟨hstableP.symm.trans, hstableP.trans⟩
  let rpA := replaceReps rp (fun y => (hX y).mp)
    (fun i => ⟨(rp.rep i).val, (hX _).mpr (rp.rep i).property⟩) (fun _ => IsConj.refl _)
  let rr := realRepresentatives D C rReal
  obtain ⟨equiv, hequiv⟩ := regularAdelicFibreEquivalence D p a x hAway rr rpA
  obtain ⟨i₀, _⟩ := rr.covers ⟨γ, IsConj.refl _⟩
  obtain ⟨j₀, _⟩ := rp.covers ⟨diag M.reference, stableAtP_iff_conj.mpr (IsConj.refl _)⟩
  let bₚ (j : Fin rp.count) : Fibre x := equiv.symm (i₀, j)
  let b₀ := bₚ j₀
  have hp (b : Fibre x) : IsConj (γp (ζ b)) (localSplit p σ (Quotient.out b.val).val.2).1 :=
    ((MonoidHom.fst Gp Gaway).comp (localSplit p σ).toMonoidHom).map_isConj (r b).property.2.2
  have ha (b : Fibre x) : IsConj (γaway (ζ b)) x :=
    (((MonoidHom.snd Gp Gaway).comp (localSplit p σ).toMonoidHom).map_isConj
      (r b).property.2.2).trans ((regularAdelicAwayClass_eq_iff D p a b.val x).mp b.property)
  have hrep (j : Fin rp.count) : IsConj (rp.rep j : Gp) (γp (ζ (bₚ j))) := by
    have hc := (hequiv (bₚ j)).2.trans (hp (bₚ j)).symm
    change IsConj (rp.rep (equiv (bₚ j)).2 : Gp) (γp (ζ (bₚ j))) at hc
    have hj : equiv (bₚ j) = (i₀, j) := equiv.apply_symm_apply _
    rw [hj] at hc
    exact hc
  let rP := replaceReps rp (Y := StableAtP M.reference) (fun _ h => h)
    (fun j => ⟨γp (ζ (bₚ j)), stableAtP_iff_conj.mpr
      ((stableAtP_iff_conj.mp (rp.rep j).property).trans (baseGeometricPoints.map_isConj (hrep j)))⟩)
    hrep
  let rPA := replaceReps rP (fun y => (hX y).mp)
    (fun i => ⟨(rP.rep i).val, (hX _).mpr (rP.rep i).property⟩) (fun _ => IsConj.refl _)
  obtain ⟨oP, hoC, hoQ⟩ := orbitalMeasuresAtRepresentatives (μ := mp) rP
    (fun i => M.finite.atP.map (ep (bₚ i))) (fun i => qp (bₚ i))
    (fun i => hpH (bₚ i)) (fun i => hpR (bₚ i)) (fun i => hqp (bₚ i))
  refine ⟨b₀, haH b₀, haR b₀, qa b₀, hqa b₀, rP, oP, ?_, ?_⟩
  · intro i
    rw [hoC i]
    exact regularGeometricLiftAtPTangent Cp M R hD hγ
      (M.sameClass.symm.trans (r (bₚ i)).property.1) hR (e (bₚ i))
  intro fp fa
  have haOrb (b : Fibre x) :
      orbitalIntegral (γaway (ζ b)) (qa b) fa = orbitalIntegral (γaway (ζ b₀)) (qa b₀) fa := by
    obtain ⟨k, hk⟩ := isConj_iff.mp ((ha b).trans (ha b₀).symm)
    let : (M.finite.away.map (ea b)).IsMulRightInvariant := haR b
    let : (M.finite.away.map (ea b₀)).IsMulRightInvariant := haR b₀
    let : (M.finite.away.map (ea b₀)).IsHaarMeasure := haH b₀
    exact regularLiftOrbitalComparison Aaway (e b) (e b₀) M.finite.away maway hD hγ
      _ _ k (lift_away_eq_diagonal (p := p) (ζ b)) (lift_away_eq_diagonal (p := p) (ζ b₀)) hk
      (ea b) (ea b₀) (fun _ => rfl) (fun _ => rfl) (qa b) (qa b₀) (hqa b) (hqa b₀) fa
  have hpOrb (b : Fibre x) :
      orbitalIntegral (γp (ζ b)) (qp b) fp =
        orbitalIntegral (rP.rep (equiv b).2 : Gp) (oP.quotient (rP.rep (equiv b).2)) fp := by
    let i := (equiv b).2
    have hc : IsConj (γp (ζ b)) (γp (ζ (bₚ i))) :=
      ((hp b).trans (hequiv b).2.symm).trans (hrep i)
    obtain ⟨k, hk⟩ := isConj_iff.mp hc
    let : (M.finite.atP.map (ep b)).IsMulRightInvariant := hpR b
    let : (M.finite.atP.map (ep (bₚ i))).IsMulRightInvariant := hpR (bₚ i)
    let : (M.finite.atP.map (ep (bₚ i))).IsHaarMeasure := hpH (bₚ i)
    rw [hoQ i]
    exact regularLiftOrbitalComparison Fp (e b) (e (bₚ i)) M.finite.atP mp hD hγ
      _ _ k (lift_atP_eq_diagonal (p := p) (ζ b)) (lift_atP_eq_diagonal (p := p) (ζ (bₚ i))) hk
      (ep b) (ep (bₚ i)) (fun _ => rfl) (fun _ => rfl)
      (qp b) (qp (bₚ i)) (hqp b) (hqp (bₚ i)) fp
  let cls (i : Fin rP.count) := ConjClasses.mk (rP.rep i : Gp)
  have hinj : Function.Injective cls := fun i j h =>
    rP.distinct i j (ordinary_iff_twisted.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h))
  let O (i : Fin rP.count) := orbitalIntegral (rP.rep i : Gp) (oP.quotient (rP.rep i)) fp
  let P (y : Gp) := Function.extend cls O 0 (ConjClasses.mk y)
  have hP (y z : Gp) (h : IsConj y z) : P y = P z :=
    congrArg (Function.extend cls O 0) (ConjClasses.mk_eq_mk_iff_isConj.mpr h)
  have hPr (i : Fin rP.count) : P (rP.rep i) = O i := hinj.extend_apply _ _ i
  let w := (relativeHasseMultiplicity D M.reference : ℂ) * (Q.covolume : ℂ) *
    orbitalIntegral (γaway (ζ b₀)) (qa b₀) fa
  let term (b : Fibre x) := (relativeHasseMultiplicity D M.reference : ℂ) *
    (d b).measures.term (orbitTest σ f
      (fun y => fp (localSplit p σ y).1 * fa (localSplit p σ y).2) (ζ b))
  have hfactor (b : Fibre x) : term b = w *
      ((∫ g : G₁, KottwitzReal.orbitalTest D (Quotient.out b.val).val.1 f
        (g⁻¹ * normalized σ (Quotient.out b.val).val.1 * g) ∂m₁) *
        P (localSplit p σ (Quotient.out b.val).val.2).1) := by
    have hy : IsConj (rP.rep (equiv b).2 : Gp) (localSplit p σ (Quotient.out b.val).val.2).1 :=
      (hrep (equiv b).2).symm.trans (hequiv b).2
    have hreal := real_average_conj D (μ := m₁) f (r b).property.2.1
    dsimp only [term, w]
    rw [hterm b f hf fp fa, haOrb, hpOrb, hreal, ← hP _ _ hy, hPr]
    dsimp only [O]
    ring
  have hsum := regularEllipticGeometricFibreSum D p C ρ a x hAway m₁ f hregular hell hf hvalues
    rReal rPA P w term hP hfactor
  have hstableReal : KottwitzReal.IsStablyConjugate D (γr a.representative.val) (γr M.reference) := by
    change IsConj ((σ).pointsMap ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) _)
      ((σ).pointsMap ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) _)
    simpa only [pointsMap_diagonalPoints] using (IsGeometricallyConjugate.overField (L := ℂ) M.sameClass)
  have hχ := KottwitzReal.harrisCoefficientTrace_stable D ρ hstableReal
  change (∑ᶠ b, term b) = (w * χ M.reference) * ∑ i, O i
  rw [hsum, hχ]
  have hlocal : (∑ j, P (rPA.rep j : Gp)) = ∑ i, O i := Finset.sum_congr rfl fun i _ => hPr i
  rw [hlocal]
  exact (mul_assoc w (χ M.reference) (∑ i, O i)).symm

end Langlands.Shimura.KottwitzGlobal
