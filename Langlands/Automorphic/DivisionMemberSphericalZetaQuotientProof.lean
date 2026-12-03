import Langlands.Automorphic.DivisionMemberSphericalZetaQuotientStatement
import Langlands.Automorphic.DivisionMemberZetaHaarChange
import Langlands.Automorphic.SplitSimpleAlgebraGammaExists
import Langlands.GroupScheme.FiniteAlgebraSplitLocalChart
import Langlands.Representation.GodementJacquet.UnitaryOccurrenceCoefficients
import Langlands.Representation.Hecke.CornerDetermination
import Langlands.Representation.Unitary.FinitePlaceFactorOccurrenceProof
import Langlands.TraceFormula.L2Factorization.FiniteClauses

/-! # Equality of zeta quotients for spherical local components -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Global Global.AdelicGroupPoints GroupScheme HarmonicAnalysis RankinSelberg GodementJacquet
open DiscreteHeckeIsolation TraceFormula.L2Factorization
open TraceFormula.IsotypicTrace
open scoped BigOperators

-- Keep the unit group scheme at its named interface in the local action comparisons.
set_option allowUnsafeReducibility true in
attribute [local irreducible] FiniteAlgebraUnits.groupScheme

local instance unitsIsAffine {k C : Type} [Field k] [Ring C] [Algebra k C] {n : ℕ}
    (b : Module.Basis (Fin n) k C) : IsAffine (FiniteAlgebraUnits.groupScheme b).X.left :=
  FiniteAlgebraUnits.groupScheme_isAffine b

local instance unitsSmooth {k C : Type} [Field k] [Ring C] [Algebra k C] {n : ℕ}
    (b : Module.Basis (Fin n) k C) : Smooth (FiniteAlgebraUnits.groupScheme b).X.hom :=
  FiniteAlgebraUnits.groupScheme_smooth b

section LocalModel

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A] {r : ℕ} {p : Global.FinitePlace E}

local notation "G'" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)
local notation "B" => FiniteCompletion E p ⊗[E] A
local notation "L₂" => Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E G')
local notation "Gₚ" => PlaceGroupPoints E G' (Sum.inr p)
local notation "Gₘ" => FiniteLocalGL E (r + 1) p

local instance matrixTopology : TopologicalSpace Gₘ :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopology (r + 1)
local instance matrixTopologicalGroup : IsTopologicalGroup Gₘ :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopologicalGroup (r + 1)
local instance matrixMeasurable : MeasurableSpace Gₘ := borel Gₘ
local instance matrixBorel : BorelSpace Gₘ := ⟨rfl⟩
local instance sphericalHaar :
    (Unramified.sphericalHaar (CompletionPadic.padicField p) r).IsHaarMeasure :=
  Unramified.sphericalHaar_isHaar (CompletionPadic.padicField p) r
local instance algebraTopology : TopologicalSpace B := moduleTopology (FiniteCompletion E p) B
local instance algebraModuleTopology : IsModuleTopology (FiniteCompletion E p) B := ⟨rfl⟩

local notation "K₀" => Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r
local notation "hK₀" => Unramified.sphericalOpenSubgroup_isCompact (CompletionPadic.padicField p) r
local notation "μ₀" => Unramified.sphericalHaar (CompletionPadic.padicField p) r

set_option backward.isDefEq.respectTransparency false in
private abbrev splitChart
    (s : B ≃ₐ[FiniteCompletion E p] Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)) :
    Gₚ ≃ₜ* Gₘ :=
  FiniteAlgebraUnits.PlaceChart.splitChart A p r s

private abbrev unitChart (p : Global.FinitePlace E) :
    PlaceGroupPoints E G' (.inr p) ≃ₜ* (FiniteCompletion E p ⊗[E] A)ˣ :=
  FiniteAlgebraUnits.PlaceChart.placeChart A p
    (AlgEquiv.refl : (FiniteCompletion E p ⊗[E] A) ≃ₐ[FiniteCompletion E p] _)

/-- Read the unit-group elements in the split chart. -/
private abbrev matrixUnitChart
    (s : B ≃ₐ[FiniteCompletion E p] Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)) :
    Bˣ ≃ₜ* Gₘ :=
  (unitChart (A := A) p).symm.trans (splitChart (A := A) (p := p) (r := r) s)

set_option maxHeartbeats 1000000 in
private theorem placeCoefficient_matrixUnitChart
    (s : B ≃ₐ[FiniteCompletion E p] Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p))
    (hG' : IsConnectedReductive G') (y z : L₂) (g : Gₘ) :
    placeCoefficient (E := E) (A := A) hG' p y z
        ((matrixUnitChart (A := A) (p := p) (r := r) s).symm g : Bˣ) =
      ⟪y, divisionL2LocalAction hG' p s g z⟫_ℂ := by
  let c := splitChart (A := A) (p := p) (r := r) s
  let u : Bˣ := unitChart (A := A) p (c.symm g)
  have hu : IsUnit (u : B) := u.isUnit
  have hu' : hu.unit = u := IsUnit.unit_of_val_units hu
  have hc : (placeUnitChart (A := A) p).symm u = c.symm g := by
    change (unitChart (A := A) p).symm ((unitChart (A := A) p) (c.symm g)) = c.symm g
    exact (unitChart (A := A) p).symm_apply_apply _
  change placeCoefficient (E := E) (A := A) hG' p y z (u : B) = _
  unfold placeCoefficient
  rw [dite_eq_left hu, hu', hc]
  rfl

set_option maxHeartbeats 4000000 in
/-- A spherical summand supplies a smooth local model with the same corner character. All
of the summand's local coefficients are in the coefficient space of this model. -/
private theorem exists_sphericalModel
    (s : B ≃ₐ[FiniteCompletion E p] Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p))
    (hG' : IsConnectedReductive G')
    (T : Submodule ℂ L₂)
    (hT : Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction E G' centralSplitTorusCharacter hG') T)
    (χ : Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ)
    (hχ : HasSphericalHeckeCharacterOn (divisionL2LocalAction hG' p s) T χ) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (π : Representation ℂ Gₘ V) (hπ : IsAdmissible π), π.IsIrreducible ∧
      (∃ v : fixedVectors π (K₀).toSubgroup, (v : V) ≠ 0 ∧
        ∀ a, Hecke.cornerAction μ₀ π hπ.1 K₀ hK₀ a v = χ a • v) ∧
      ∀ f ∈ memberCoefficients hG' p T,
        (fun g : Gₘ =>
          f ((matrixUnitChart (A := A) (p := p) (r := r) s).symm g : Bˣ)) ∈
          biSmoothMatrixCoefficients π := by
  let : CompleteSpace T := hT.1.completeSpace_coe
  let : ∀ v : Global.FinitePlace E, TotallyDisconnectedSpace (PlaceGroupPoints E G' (.inr v)) :=
    FiniteAlgebraUnits.PlaceChart.totallyDisconnectedSpace A
  let P := restrictAction (Rb E G' hG') T (summand_invariant E G' hG' T hT)
  let c := splitChart (A := A) (p := p) (r := r) s
  let incl := (ofPlace E G' (.inr p)).comp c.symm.toMonoidHom
  obtain ⟨V, _, _, ρ, hρ, hρirr, j, hj₀, hj⟩ :=
    exists_finite_factor E G' hG' T hT finitePlaceFactorOccurrence p
  let π : Representation ℂ Gₘ V := ρ.comp c.symm.toMonoidHom
  have hπ : IsAdmissible π := UnitaryOccurrence.isAdmissible_comp c.symm hρ
  have hπsmooth : IsSmooth π := hπ.1
  have hπirr : π.IsIrreducible := UnitaryOccurrence.isIrreducible_comp c.symm.toMulEquiv hρirr
  have hsplit : ∀ a, ∃ g b, a = incl g * b ∧ ∀ g', incl g' * b = b * incl g' := by
    intro a
    obtain ⟨g, b, hab, hb⟩ := Langlands.TraceFormula.IsotypicTrace.exists_split E G' p a
    refine ⟨c g, b, ?_, fun g' => hb (c.symm g')⟩
    change a = ofPlace E G' (.inr p) (c.symm (c g)) * b
    simpa only [ContinuousMulEquiv.symm_apply_apply] using hab
  have hjπ : ∀ g v, j (π g v) = P (incl g) (j v) := fun g v => hj (c.symm g) v
  have hocc := unitaryOccurrenceCoefficients _ _ _ _ P incl π j
    (summand_restrict_inner E G' hG' T hT) hsplit
    (summand_restrict_irreducible E G' hG' T hT) hπ hπirr hjπ hj₀
  have hact (g : Gₘ) (x : T) : ((P (incl g) x : T) : L₂) =
      divisionL2LocalAction hG' p s g (x : L₂) := rfl
  refine ⟨V, inferInstance, inferInstance, π, hπ, hπirr, ?_, ?_⟩
  · obtain ⟨x, hxT, hx₀⟩ := hχ.1
    let xT : T := ⟨((x : smoothVectors (divisionL2LocalAction hG' p s)) : L₂), hxT⟩
    have hxfix : xT ∈ UnitaryOccurrence.fixedSpace (P.comp incl) (K₀).toSubgroup := by
      refine UnitaryOccurrence.mem_fixedSpace.mpr (fun k hk => Subtype.ext ?_)
      change ((P (incl k) xT : T) : L₂) = (xT : L₂)
      rw [hact]
      exact congrArg Subtype.val (x.property ⟨k, hk⟩)
    have hnfix : UnitaryOccurrence.fixedSpace (P.comp incl) (K₀).toSubgroup ≠ ⊥ := by
      intro hbot
      have hxT₀ : xT = 0 := by simpa only [hbot, Submodule.mem_bot] using hxfix
      have hxval : ((x : smoothVectors (divisionL2LocalAction hG' p s)) : L₂) = 0 :=
        congrArg (fun (t : T) => (t : L₂)) hxT₀
      exact hx₀ (Subtype.ext (Subtype.ext hxval))
    have hnfixπ := hocc.1 K₀ hK₀ hnfix
    obtain ⟨v, hvmem, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnfixπ
    let vK : fixedVectors π (K₀).toSubgroup := ⟨v, hvmem⟩
    refine ⟨vK, hv₀, ?_⟩
    let τ := divisionL2LocalAction hG' p s
    let j₀ := T.subtype.comp j
    have hj₀π : ∀ g v, j₀ (π g v) = τ g (j₀ v) := by
      intro g v
      exact (congrArg Subtype.val (hjπ g v)).trans (hact g (j v))
    let J := smoothLift hπsmooth (j₀.intertwiningMap_of_isIntertwiningMap π τ hj₀π)
    let J₀ := fixedVectorsMap J (K₀).toSubgroup
    let val₂ (x : fixedVectors (smoothPart τ) (K₀).toSubgroup) : L₂ := x.val.val
    have hval (u : fixedVectors π (K₀).toSubgroup) : val₂ (J₀ u) = (j u : T).val := rfl
    have hjinj := injective_of_isIrreducible (P.comp incl) π hπirr j hjπ hj₀
    have hJinj : Function.Injective J₀ := by
      intro u v huv
      have h := congrArg val₂ huv
      rw [hval, hval] at h
      exact Subtype.ext (hjinj (Subtype.ext h))
    intro a
    have hmem : val₂ (J₀ vK) ∈ T := hval vK ▸ (j vK : T).property
    have hJHecke : J₀ (Hecke.cornerAction μ₀ π hπsmooth K₀ hK₀ a vK) =
        smoothSphericalHeckeAction (p := p) (r := r) τ a (J₀ vK) :=
      Hecke.cornerAction_intertwiner μ₀ π hπsmooth K₀ hK₀ (isSmooth_smoothPart τ) J a vK
    have hTHecke : smoothSphericalHeckeAction (p := p) (r := r) τ a (J₀ vK) =
        χ a • J₀ vK := hχ.2 a (J₀ vK) hmem
    exact hJinj (hJHecke.trans (hTHecke.trans (map_smul J₀ (χ a) vK).symm))
  · have hfixed (x : T) (hxs : IsPlaceSmooth hG' p (x : L₂)) :
        ∃ K : OpenSubgroup Gₘ, IsCompact (K : Set Gₘ) ∧
          x ∈ UnitaryOccurrence.fixedSpace (P.comp incl) K.toSubgroup := by
      obtain ⟨K, hKo, hKx⟩ := hxs
      obtain ⟨J, hJc, hJK⟩ := exists_isCompact_openSubgroup_le (⟨K, hKo⟩ : OpenSubgroup Gₚ)
      let Jₘ := J.comap c.symm.toMonoidHom c.symm.continuous
      refine ⟨Jₘ, c.symm.toHomeomorph.isCompact_preimage.mpr hJc,
        UnitaryOccurrence.mem_fixedSpace.mpr ?_⟩
      intro g hg
      have hcg : c.symm g ∈ J := hg
      apply Subtype.ext
      change RestrictionSplitCentre.canonicalL2RightAction E G' centralSplitTorusCharacter hG'
        (ofPlace E G' (.inr p) (c.symm g)) (x : L₂) = (x : L₂)
      exact hKx (c.symm g) (hJK hcg)
    rintro f ⟨y, hyT, z, hzT, hy, hz, rfl⟩
    let yT : T := ⟨y, hyT⟩
    let zT : T := ⟨z, hzT⟩
    obtain ⟨J, hJc, hyfix⟩ := hfixed yT hy
    obtain ⟨K, hKc, hzfix⟩ := hfixed zT hz
    have hcoeffEq :
        (fun g : Gₘ => placeCoefficient (E := E) (A := A) hG' p y z
          ((matrixUnitChart (A := A) (p := p) (r := r) s).symm g : Bˣ)) =
        (fun g : Gₘ => ⟪yT, P (incl g) zT⟫_ℂ) := by
      funext g
      exact (placeCoefficient_matrixUnitChart (A := A) (p := p) (r := r) s hG' y z g).trans
        (congrArg (fun w : L₂ => inner ℂ y w) (hact g zT).symm)
    rw [hcoeffEq]
    exact hocc.2 J K hJc hKc yT hyfix zT hzfix

end LocalModel

private theorem eventually_ne_zero_of_finite_zeros {f : ℝ → ℂ}
    (h : {t : ℝ | f t = 0}.Finite) : ∀ᶠ t : ℝ in Filter.atTop, f t ≠ 0 := by
  obtain ⟨a, ha⟩ := h.bddAbove
  filter_upwards [Filter.eventually_gt_atTop a] with t ht ht0
  exact (not_le_of_gt ht) (ha ht0)

open RationalEvaluation (RegularAt) in
/-- Recover the quotient before the change of Haar measure. Its reflected dual value is
eventually nonzero when the common multiplier and the direct continuation are nonzero. -/
private theorem eventually_scaled_quotient {q : ℕ} (hq : 1 < q)
    {b : ℂ} (hb : b ≠ 0) {gam R R' : RatFunc ℂ} (hgam : gam ≠ 0) (hR : R ≠ 0)
    (h : GammaFunctionalEquation q 1 0 gam (RatFunc.C b * R) (RatFunc.C (b * b) * R')) :
    R' ≠ 0 ∧ ∀ᶠ t : ℝ in Filter.atTop,
      b * (R'.eval (RingHom.id ℂ) (spectralPoint q (1 - (t : ℂ))) /
        R.eval (RingHom.id ℂ) (spectralPoint q t)) = gam.eval (RingHom.id ℂ) (spectralPoint q t) := by
  have hconst {z k : ℂ} : RegularAt (RatFunc.C k) z := by
    simp [RegularAt, RatFunc.denom_C]
  have hvalues : ∀ᶠ t : ℝ in Filter.atTop,
      R'.eval (RingHom.id ℂ) (spectralPoint q (1 - (t : ℂ))) ≠ 0 ∧
      b * (R'.eval (RingHom.id ℂ) (spectralPoint q (1 - (t : ℂ))) /
        R.eval (RingHom.id ℂ) (spectralPoint q t)) = gam.eval (RingHom.id ℂ) (spectralPoint q t) := by
    filter_upwards [
      eventually_ne_zero_of_finite_zeros (finite_spectralPoint_roots hq (RatFunc.num_ne_zero hR)),
      eventually_ne_zero_of_finite_zeros (finite_spectralPoint_roots hq (RatFunc.denom_ne_zero R)),
      eventually_ne_zero_of_finite_zeros
        (finite_reflected_spectralPoint_roots hq (RatFunc.denom_ne_zero R')),
      eventually_ne_zero_of_finite_zeros (finite_spectralPoint_roots hq (RatFunc.num_ne_zero hgam)),
      eventually_ne_zero_of_finite_zeros (finite_spectralPoint_roots hq (RatFunc.denom_ne_zero gam))]
      with t hrn hrd hr'd hgn hgd
    have hr : RegularAt R (spectralPoint q t) := hrd
    have hr' : RegularAt R' (spectralPoint q (1 - (t : ℂ))) := hr'd
    have heq := h (t : ℂ) (hconst.mul hr) (hconst.mul hr') hgd
    simp only [pow_zero, one_mul, RationalEvaluation.eval_mul hconst hr,
      RationalEvaluation.eval_mul hconst hr', RatFunc.eval_C, RingHom.id_apply] at heq
    have hcancel := mul_left_cancel₀ hb (by
      simpa only [mul_assoc, mul_left_comm (gam.eval (RingHom.id ℂ) (spectralPoint q t)) b]
        using heq :
      b * (b * R'.eval (RingHom.id ℂ) (spectralPoint q (1 - (t : ℂ)))) =
        b * (gam.eval (RingHom.id ℂ) (spectralPoint q t) *
          R.eval (RingHom.id ℂ) (spectralPoint q t)))
    have hr₀ : R.eval (RingHom.id ℂ) (spectralPoint q t) ≠ 0 := by
      simpa only [RatFunc.eval, Polynomial.eval₂_id] using div_ne_zero hrn hrd
    have hg₀ : gam.eval (RingHom.id ℂ) (spectralPoint q t) ≠ 0 := by
      simpa only [RatFunc.eval, Polynomial.eval₂_id] using div_ne_zero hgn hgd
    refine ⟨?_, ?_⟩
    · intro hz
      exact (mul_ne_zero hg₀ hr₀) (by rwa [hz, mul_zero, eq_comm] at hcancel)
    · rw [← mul_div_assoc]
      exact (div_eq_iff hr₀).mpr hcancel
  refine ⟨?_, hvalues.mono fun _ ht => ht.2⟩
  intro hzero
  obtain ⟨t, ht⟩ := hvalues.exists
  exact ht.1 (by simp [hzero])

set_option maxHeartbeats 4000000 in
/-- Both summands have the same Godement–Jacquet multiplier in the split chart. -/
theorem divisionMemberSphericalZetaQuotient : DivisionMemberSphericalZetaQuotientStatement := by
  intro E _ _ r A _ _ _ _ _ _ hG' p s χ ψ T T₁ meas R R' R₁ R₁'
    hT hT₁ hχ hχ₁ hmeas hR hdata hR₁ hdata₁
  let F := FiniteCompletion E p
  let B := F ⊗[E] A
  let M := Matrix (Fin (r + 1)) (Fin (r + 1)) F
  let G := FiniteAlgebraUnits.groupScheme (Module.finBasis E A)
  let L₂ := Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E G)
  let Fp := CompletionPadic.padicField p
  let TF := CompletionPadic.topologicalData p
  let q := TF.residueCardinality
  let Gₘ := FiniteLocalGL E (r + 1) p
  let : TopologicalSpace B := moduleTopology F B
  let : MeasurableSpace B := borel B
  let : TopologicalSpace Gₘ := Fp.canonicalGeneralLinearTopology (r + 1)
  let : IsTopologicalGroup Gₘ := Fp.canonicalGeneralLinearTopologicalGroup (r + 1)
  let : MeasurableSpace Gₘ := borel Gₘ
  let : BorelSpace Gₘ := ⟨rfl⟩
  let mK := Unramified.sphericalHaar Fp r
  let : mK.IsHaarMeasure := Unramified.sphericalHaar_isHaar Fp r
  let K := Unramified.sphericalOpenSubgroup Fp r
  have hK := Unramified.sphericalOpenSubgroup_isCompact Fp r
  obtain ⟨V, _, _, ρ, hρ, hρirr, ⟨v, hv₀, hv⟩, hcoeff⟩ :=
    exists_sphericalModel (A := A) (p := p) (r := r) s hG' T hT χ hχ
  obtain ⟨W, _, _, σ, hσ, hσirr, ⟨w, hw₀, hw⟩, hcoeff₁⟩ :=
    exists_sphericalModel (A := A) (p := p) (r := r) s hG' T₁ hT₁ χ hχ₁
  obtain ⟨hρsmooth, hρfinite⟩ := hρ
  obtain ⟨hσsmooth, hσfinite⟩ := hσ
  have hvne : v ≠ 0 := fun h => hv₀ (congrArg Subtype.val h)
  have hwne : w ≠ 0 := fun h => hw₀ (congrArg Subtype.val h)
  obtain ⟨e⟩ := Hecke.nonempty_equiv_of_cornerAction_eq_zero_iff mK K hK
    hρsmooth hρirr hσsmooth hσirr v w hv₀ hw₀ (by
      intro a
      rw [hv a, hw a]
      simp only [smul_eq_zero, hvne, hwne, or_false])
  have hsame := biSmoothMatrixCoefficients_equiv e
  let c := matrixUnitChart (A := A) (p := p) (r := r) s
  let π : Representation ℂ Bˣ V := ρ.comp c.toMonoidHom
  have hπ := UnitaryOccurrence.isAdmissible_comp c (ρ := ρ) ⟨hρsmooth, hρfinite⟩
  have hπirr := UnitaryOccurrence.isIrreducible_comp c.toMulEquiv hρirr
  have hcentral : Algebra.IsCentral F B := Algebra.IsCentral.of_algEquiv F M B s.symm
  have hsimple : IsSimpleRing B := IsSimpleRing.of_ringEquiv s.symm.toRingEquiv inferInstance
  have hrank : Module.finrank F B = (r + 1) ^ 2 := by
    rw [s.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self, mul_one, pow_two]
  obtain ⟨gam, hgam, m, hm, hΓ⟩ :=
    splitSimpleAlgebraGammaExists (CompletionPadic.residuePrime p) Fp TF
      (r + 1) B hcentral hsimple hrank ⟨s⟩ ψ V π hπ hπirr
  obtain ⟨b, hb, hbmeasure, htransport⟩ :=
    divisionMemberZetaHaarChange E A hG' p ψ (r + 1) T meas m hmeas hm
  obtain ⟨b₁, hb₁, hbmeasure₁, htransport₁⟩ :=
    divisionMemberZetaHaarChange E A hG' p ψ (r + 1) T₁ meas m hmeas hm
  have hbeq : b₁ = b := by
    let : BorelSpace B := ⟨rfl⟩
    let : IsModuleTopology F B := ⟨rfl⟩
    let : IsTopologicalAddGroup B := IsModuleTopology.isTopologicalAddGroup F B
    let : LocallyCompactSpace F :=
      AdelicSpaceLevelTopologyProof.finiteCompletion_locallyCompactSpace E p
    obtain ⟨_, ⟨e⟩⟩ := FiniteAlgebraUnits.exists_coordinateHomeomorph F (C := B)
    let : LocallyCompactSpace B := e.locallyCompactSpace_iff.mpr inferInstance
    let : meas.IsAddHaarMeasure := hmeas
    obtain ⟨U, hUc, hU0⟩ := exists_compact_mem_nhds (0 : B)
    have hpos : 0 < meas U := Measure.measure_pos_of_mem_nhds meas hU0
    have hfinite : meas U ≠ ⊤ := hUc.measure_lt_top.ne
    have hU : meas.real U ≠ 0 := (ENNReal.toReal_pos hpos.ne' hfinite).ne'
    have h := congrArg (fun m' : Measure B => m'.real U) (hbmeasure₁.symm.trans hbmeasure)
    simp only [measureReal_nnreal_smul_apply] at h
    exact NNReal.coe_injective (mul_right_cancel₀ hU h)
  subst b₁
  let d : ℂ := ((b : ℝ) : ℂ)
  have hd : d ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact_mod_cast hb.ne'
  have applyGamma (U : Submodule ℂ L₂)
      (hcoeffU : ∀ f ∈ memberCoefficients hG' p U,
        (fun g : Gₘ => f (c.symm g : Bˣ)) ∈ biSmoothMatrixCoefficients ρ)
      {S S' : RatFunc ℂ}
      (hpair : IsMemberZetaPair hG' p ψ (r + 1) U m S S') :
      GammaFunctionalEquation q 1 0 gam S S' := by
    obtain ⟨Φ, f, hf, hz, hz'⟩ := hpair
    refine hΓ Φ f ⟨?_, ?_⟩ S S' hz hz'
    · change (fun u : Bˣ => f (u : B)) ∈ biSmoothMatrixCoefficients (ρ.comp c.toMonoidHom)
      rw [biSmoothMatrixCoefficients_comp_equiv ρ c]
      refine Submodule.mem_map.mpr ⟨_, hcoeffU f hf, funext fun u => ?_⟩
      change f (c.symm (c u) : Bˣ) = f u
      rw [c.symm_apply_apply]
    · rintro x hx
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hf
      simp [placeCoefficient, hx]
  have hΓR := applyGamma T hcoeff (htransport R R' hdata)
  have hΓR₁ := applyGamma T₁ (fun f hf => by
    rw [hsame]
    exact hcoeff₁ f hf) (htransport₁ R₁ R₁' hdata₁)
  obtain ⟨hdual, hE⟩ := eventually_scaled_quotient TF.residueCardinality_gt_one hd hgam hR hΓR
  have hE₁ := (eventually_scaled_quotient TF.residueCardinality_gt_one hd hgam hR₁ hΓR₁).2
  refine ⟨hdual, ?_⟩
  filter_upwards [hE, hE₁] with t ht ht₁
  exact mul_left_cancel₀ hd (ht.trans ht₁.symm)

end Langlands.Automorphic.DivisionHeckeClass
