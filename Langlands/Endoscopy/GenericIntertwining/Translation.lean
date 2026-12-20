import Langlands.Endoscopy.GenericIntertwining.WeylProduct
import Langlands.Endoscopy.GenericIntertwining.Jacquet

/-! # Left translation in the unnormalized Weyl integral -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.Conjugator

open MeasureTheory HarmonicAnalysis.SmoothWeakIntegral Plancherel.StandardIntertwining Aubert.General

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]
    {D E F : Parabolic G} (ε : Conjugator D F) (w : Lift D E)
    {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The Weyl lift after first translating the source parabolic. -/
def residual : Lift F E where
  rep := w.rep * ε.rep⁻¹
  carries g := by
    have h := ε.carries (ε.rep⁻¹ * g * ε.rep)
    rw [← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right] at h
    refine h.symm.trans ((w.carries _).trans ?_)
    rw [mul_inv_rev, inv_inv]
    simp only [mul_assoc]

/-- There is no central discrepancy for this choice of representative. -/
def factor : LiftProduct ε.toLift (ε.residual w) w where
  z := 1
  central := (Subgroup.center D.M).one_mem
  rep := by simp [residual]

/-- Both integrals divide the target radical by the same subgroup. -/
theorem moved : movedRadical F.N (ε.residual w).rep = movedRadical D.N w.rep := by
  ext g
  change (w.rep * ε.rep⁻¹)⁻¹ * g * ((w.rep * ε.rep⁻¹)⁻¹)⁻¹ ∈ F.N ↔
    w.rep⁻¹ * g * (w.rep⁻¹)⁻¹ ∈ D.N
  rw [inv_inv, inv_inv, mul_inv_rev, inv_inv, ε.radical]
  simp only [mul_assoc]

private def sameQuotient {U U' : Subgroup G} (N : Subgroup G) (h : U = U') :
    QuotientSpace (U := U) N ≃ₜ QuotientSpace (U := U') N := by
  subst U'
  exact Homeomorph.refl _

private theorem sameQuotient_mk {U U' : Subgroup G} (N : Subgroup G) (h : U = U') (y : N) :
    sameQuotient N h (Quotient.mk _ y) = Quotient.mk _ y := by
  subst U'
  rfl

/-- The identity on representatives from the residual to the original quotient. -/
def quotient : (ε.residual w).domain ≃ₜ w.domain := sameQuotient E.N (ε.moved w)

theorem quotient_mk (y : E.N) : ε.quotient w (Quotient.mk _ y) = Quotient.mk _ y :=
  sameQuotient_mk E.N (ε.moved w) y

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]

/-- Precompose with left translation and identify the two target representations. -/
def translate (π : Representation ℂ D.M V)
    (J : (F.ind (ε.toLift.act π)).IntertwiningMap (E.ind ((ε.residual w).act (ε.toLift.act π)))) :
    (D.ind π).IntertwiningMap (E.ind (w.act π)) :=
  (E.map ((ε.factor w).align π)).comp (J.comp (ε.left π).toIntertwiningMap)

theorem translate_eval (π : Representation ℂ D.M V)
    (J : (F.ind (ε.toLift.act π)).IntertwiningMap (E.ind ((ε.residual w).act (ε.toLift.act π))))
    (f : D.sections π) (g : G) : E.eval (w.act π) (ε.translate w π J f) g =
      E.eval ((ε.residual w).act (ε.toLift.act π)) (J (ε.left π f)) g :=
  (ε.factor w).map_align_eval π rfl _ _

/-- A translated flat family is flat for the same compact model. -/
theorem flat {π : ℂ → Representation ℂ D.M V} {K : Subgroup G} (hε : ε.rep ∈ K)
    {f : ∀ z, D.sections (π z)} (hf : Flat D K π f) :
    Flat F K (fun z => ε.toLift.act (π z)) (fun z => ε.left (π z) (f z)) :=
  fun z _ hk => hf z _ (K.mul_mem (K.inv_mem hε) hk)

/-- Transport the actual integral, with the pushforward measure on the original quotient. -/
theorem realizes_translate (π : Representation ℂ D.M V)
    [MeasurableSpace (ε.residual w).domain] [BorelSpace (ε.residual w).domain]
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    {μ : Measure (ε.residual w).domain}
    {J : (F.ind (ε.toLift.act π)).IntertwiningMap (E.ind ((ε.residual w).act (ε.toLift.act π)))}
    (hJ : (ε.residual w).Realizes (ε.toLift.act π) μ J) :
    w.Realizes π (μ.map (ε.quotient w)) (ε.translate w π J) := by
  intro f g
  rw [translate_eval]
  obtain ⟨H, hH, hI⟩ := hJ (ε.left π f) g
  refine ⟨fun y => H ((ε.quotient w).symm y), ?_, ?_⟩
  · intro y
    dsimp only
    rw [← ε.quotient_mk w y, Homeomorph.symm_apply_apply, hH, left_eval]
    simp only [residual, mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel, one_mul]
  · apply (hasIntegral_map_equiv_iff (ρ := π) (ε.quotient w).toMeasurableEquiv μ _ _).mpr
    change HasIntegral π μ (fun y => H ((ε.quotient w).symm (ε.quotient w y))) _
    simp only [Homeomorph.symm_apply_apply]
    exact (hasIntegral_comp_continuousMulEquiv_iff π ε.toLift.levi.symm μ H _).mp hI

/-- Compare separately specified operators on the absolute convergence domain. -/
theorem eq_translate (π : Representation ℂ D.M V)
    (hM : IsClosed (D.M : Set G)) (hπ : IsSmooth π)
    [MeasurableSpace (ε.residual w).domain] [BorelSpace (ε.residual w).domain]
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    {μ : Measure (ε.residual w).domain} {ν : Measure w.domain}
    (hp : MeasurePreserving (ε.quotient w) μ ν)
    {J : (F.ind (ε.toLift.act π)).IntertwiningMap (E.ind ((ε.residual w).act (ε.toLift.act π)))}
    {W : (D.ind π).IntertwiningMap (E.ind (w.act π))}
    (hJ : (ε.residual w).Realizes (ε.toLift.act π) μ J) (hW : w.Realizes π ν W) :
    W = ε.translate w π J := by
  have h := ε.realizes_translate w π hJ
  rw [hp.map_eq] at h
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨H, hH, hI⟩ := hW f g
  exact hI.unique (compactCofinal hM) hπ ((hasWeylIntegral_iff_of_formula H hH).mp (h f g))

end Langlands.Endoscopy.GenericIntertwining.Conjugator
