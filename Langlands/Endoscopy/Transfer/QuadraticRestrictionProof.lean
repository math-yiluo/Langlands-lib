import Langlands.Endoscopy.Transfer.QuadraticRestriction
import Langlands.Endoscopy.EllipticSL2.LocalProof

/-! # Splitting the quadratic GL₂ orbit into two rational SL₂ orbits -/

noncomputable section
open scoped MatrixGroups
open Langlands.LocalClassField Langlands.QuotientIntegration Matrix.SpecialLinearGroup MeasureTheory
namespace Langlands.Endoscopy.Transfer.QuadraticGL2
open EllipticSL2 SimultaneousTransfer

variable {F : Type} [Field F] {d : F} {z : Torus d} {u : Fˣ}

private theorem charts_exist [CharZero F] [Fact (¬ IsSquare d)] (hz : z.val.val.im ≠ 0) :
    Nonempty (Charts z u) := by
  have hex (i : Bool) := ((conjugacy.{0,0} F d z hz).2.1 (orbitRep z u i)).mp
    (orbitRep_trace z u i)
  choose a ha using hex
  refine ⟨fun i => basisSwap F * (a i)⁻¹, fun i => ?_⟩
  rw [← conjugate_embed, ← ha i]
  group

private theorem piece_injective (c : Charts z u) (i : Bool) : Function.Injective (c.piece i) := by
  intro x y
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      intro e
      change leftQuotientMap (stabilizer z) (c.g i * toGL x) =
        leftQuotientMap (stabilizer z) (c.g i * toGL y) at e
      rw [cosets_eq, c.conj_mul, c.conj_mul] at e
      have h := toGL_injective e
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      change (y * x⁻¹)⁻¹ * orbitRep z u i * (y * x⁻¹) = orbitRep z u i
      calc
        _ = x * (y⁻¹ * orbitRep z u i * y) * x⁻¹ := by group
        _ = _ := by rw [← h]; group

private theorem charts_bijective [Fact (¬ IsSquare d)] (hl : LocalClasses d)
    (hz : z.val.val.im ≠ 0) (hu : u ∉ normSubgroup d) (c : Charts z u) :
    Function.Bijective (fun x : Pieces z u => c.piece x.1 x.2) := by
  have hb := orbitClass_bijective hl hz hu
  constructor
  · rintro ⟨i, x⟩ ⟨j, y⟩ (e : c.piece i x = c.piece j y)
    have hij : i = j := by
      apply hb.1
      apply Quotient.sound
      change IsConj (orbitRep z u i) (orbitRep z u j)
      induction x using Quotient.inductionOn with
      | h s =>
        induction y using Quotient.inductionOn with
        | h t =>
          change leftQuotientMap (stabilizer z) (c.g i * toGL s) =
            leftQuotientMap (stabilizer z) (c.g j * toGL t) at e
          rw [cosets_eq, c.conj_mul, c.conj_mul] at e
          have h := toGL_injective e
          apply isConj_iff.mpr
          refine ⟨t * s⁻¹, ?_⟩
          calc
            _ = t * (s⁻¹ * orbitRep z u i * s) * t⁻¹ := by group
            _ = _ := by rw [h]; group
    subst j
    rw [piece_injective c i e]
  · intro q
    induction q using Quotient.inductionOn with
    | h x =>
      let y := x⁻¹ * toGL (llEmbed z) * x
      have hy : y.val.det = 1 := by
        change (Matrix.GeneralLinearGroup.det y).val = 1
        have h₁ : Matrix.GeneralLinearGroup.det (toGL (llEmbed z)) = 1 :=
          Units.ext (llEmbed z).property
        simp [y, map_mul, map_inv, h₁]
      let δ : SL(2, F) := ⟨y.val, hy⟩
      have hg : x⁻¹ * toGL (llEmbed z) * x = toGL δ := Units.ext rfl
      have ht := (classSign_ll hl hz x hg).1.2
      obtain ⟨i, hi⟩ := hb.2 (Quotient.mk _ ⟨δ, ht⟩)
      have h : IsConj (orbitRep z u i) δ := Quotient.exact hi
      obtain ⟨s, hs⟩ := isConj_iff.mp h
      refine ⟨⟨i, leftQuotientMap _ s⁻¹⟩, ?_⟩
      change leftQuotientMap (stabilizer z) (c.g i * toGL s⁻¹) = leftQuotientMap (stabilizer z) x
      rw [cosets_eq, c.conj_mul, inv_inv, hs, hg]

private theorem piece_continuous [TopologicalSpace F] [IsTopologicalRing F]
    (c : Charts z u) (i : Bool) : Continuous (c.piece i) := by
  apply (leftQuotient_isOpenQuotientMap (orbitCentralizer (orbitRep z u i))).isQuotientMap.continuous_iff.mpr
  exact (leftQuotient_isOpenQuotientMap (stabilizer z)).continuous.comp
    (continuous_const.mul continuous_toGL)

variable [Fact (¬ IsSquare d)]

private theorem kills (h : (normSubgroup d).index = 2) (hl : LocalClasses d)
    (hz : z.val.val.im ≠ 0) : stabilizer z ≤ (detTwist h).ker := by
  intro x hx
  have e := (classSign_ll hl hz x (δ := llEmbed z) hx).2
  have e₁ := (classSign_ll hl hz 1 (δ := llEmbed z) (by simp)).2
  have hn : normWeight d (-1) ≠ 0 := by
    intro hv
    have hv' := normWeight_sq (d := d) (neg_ne_zero.mpr one_ne_zero)
    rw [hv] at hv'
    norm_num at hv'
  apply Units.ext
  change normSign (Extension d) (Matrix.GeneralLinearGroup.det x) = 1
  have eq := mul_left_cancel₀ hn (e.symm.trans e₁)
  simpa [normSign] using eq

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

private theorem on_piece (h : (normSubgroup d).index = 2) (hl : LocalClasses d)
    (hz : z.val.val.im ≠ 0) (c : Charts z u) (f : GL (Fin 2) F → ℂ) (i : Bool)
    (q : orbitQuotient (orbitRep z u i)) :
    weightedOrbit (TwistedSpace.ofAut (MulEquiv.refl _)) (toGL (llEmbed z)) le_rfl (detTwist h) f
      (c.piece i q) = (detTwist h (c.g i) : ℂ) * Langlands.TraceFormula.twistedOrbitFunction
        (MonoidHom.id _) (orbitRep z u i) (f ∘ toGL) q := by
  induction q using Quotient.inductionOn with
  | h s =>
    have hs : detTwist h (toGL s) = 1 := by
      apply Units.ext
      change normSign (Extension d) (Matrix.GeneralLinearGroup.det (toGL s)) = 1
      rw [show Matrix.GeneralLinearGroup.det (toGL s) = 1 from Units.ext s.property]
      simp [normSign]
    simp only [Charts.piece, descend_mk, weightedOrbit, dite_eq_left (kills h hl hz)]
    change (detTwist h (c.g i * toGL s) : ℂ) *
      f ((c.g i * toGL s)⁻¹ * toGL (llEmbed z) * (c.g i * toGL s)) = _
    rw [map_mul, hs, mul_one, c.conj_mul]
    rfl

private theorem comparison [TopologicalSpace F] [IsTopologicalRing F] [SecondCountableTopology F]
    [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)] {dg : Measure (GL (Fin 2) F)}
    (h : (normSubgroup d).index = 2) (hl : LocalClasses d) (hz : z.val.val.im ≠ 0)
    (hu : u ∉ normSubgroup d) (v : AbsoluteValue F ℝ) (L : ℂ) (r : (Extension d)ˣ)
    (t : Fˣ) (ht : -r.val.im = (t : F)) (ν : OrbitMeasures z u)
    (m : OrbitMeasure dg (stabilizer z)) (f : GL (Fin 2) F → ℂ) (c : Charts z u)
    (hc : Split c ν m) (hf : TwistIntegrable h m f) :
    llFactor v L r z * twistedOrbitalIntegral (MulEquiv.refl _) (toGL (llEmbed z)) m (detTwist h) f =
      normWeight d (t : F) * (baseFactor v L z * orbitalDifference ν (f ∘ toGL)) := by
  let W := weightedOrbit (TwistedSpace.ofAut (MulEquiv.refl _)) (toGL (llEmbed z)) le_rfl
    (detTwist h) f
  let μ : Bool → Measure (LeftQuotient (stabilizer z)) := fun i => (ν i).map (c.piece i)
  have hem : m.ν = μ false + μ true := hc
  have hi (i : Bool) : Integrable W (μ i) := by
    have hW : Integrable W m.ν := hf
    rw [hem, integrable_add_measure] at hW
    cases i
    · exact hW.1
    · exact hW.2
  have hp (i : Bool) : llFactor v L r z * (∫ q, W q ∂μ i) =
      normWeight d (t : F) * (factor v L z (orbitRep z u i) * orbitValue ν (f ∘ toGL) i) := by
    rw [integral_map (piece_continuous c i).measurable.aemeasurable (hi i).aestronglyMeasurable]
    have hw := on_piece h hl hz c f i
    change (∀ q, W (c.piece i q) = _) at hw
    simp_rw [hw]
    rw [integral_const_mul, ← mul_assoc]
    have he : llFactor v L r z * (detTwist h (c.g i) : ℂ) =
        normWeight d (t : F) * factor v L z (orbitRep z u i) := by
      rw [← ht]
      exact llFactor_weighted v L hl r hz _ (c.conj i)
    rw [he, mul_assoc]
    rfl
  change llFactor v L r z * (∫ q, W q ∂m.ν) = _
  rw [hem, integral_add_measure (hi false) (hi true), mul_add, hp, hp,
    ← orbitSum_factor ν (f ∘ toGL) hl hz hu v L, orbitSum, Fintype.sum_bool, mul_add, add_comm]

/-- The regular matching equation on the determinant-one fibre. -/
theorem quadraticRestriction : QuadraticRestrictionStatement := by
  intro K _ _ a _ h b hb
  have hl : LocalClasses a := localClasses_of_index h
  constructor
  · intro w hw
    refine ⟨charts_exist hw, fun c => ⟨charts_bijective hl hw hb c, ?_⟩⟩
    intro _ _ i
    exact piece_continuous c i
  · intro _ _ _ _ _ dg _ v L r t ht ν m f hm
    dsimp only
    have he (w : Torus a) (hw : w.val.val.im ≠ 0) :=
      comparison h hl hw hb v L r t ht (ν w hw) (m w hw) f _ (hm w hw).1.choose_spec (hm w hw).2
    refine ⟨he, fun g => ?_⟩
    rw [transfers_iff_difference _ _ _ _ hl ν hb]
    exact forall_congr' fun w => forall_congr' fun hw => by rw [he w hw]

end Langlands.Endoscopy.Transfer.QuadraticGL2
