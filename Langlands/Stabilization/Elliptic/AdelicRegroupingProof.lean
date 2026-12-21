import Langlands.Stabilization.Elliptic.AdelicRegrouping
import Langlands.Stabilization.Elliptic.AdelicFibreProof
import Langlands.Analysis.Local.QuotientCompatibleScaling

/-! # From the rational orbital sum to the adelic character expansion -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry MeasureTheory
open Langlands.BaseChange Langlands.Global Langlands.GroupScheme Langlands.TraceFormula
open Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Stabilization.Elliptic

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private theorem character_sum_zero {K : Type*} [CommGroup K] [Fintype K]
    {χ : K →* ℂˣ} (hχ : χ ≠ 1) : ∑ k, (χ k : ℂ) = 0 := by
  obtain ⟨b, hb⟩ : ∃ b, (χ b : ℂ) ≠ 1 := by
    by_contra! h
    exact hχ (MonoidHom.ext fun b => Units.ext (h b))
  refine eq_zero_of_mul_eq_self_left hb ?_
  simpa only [map_mul, Units.val_mul, Finset.mul_sum] using
    (Group.mulLeft_bijective b).sum_comp (fun k => (χ k : ℂ))

/-- Filter a finite support by the value of the localization map. -/
private theorem sum_by_fibre {C A : Type*} (p : C → A) (R : C → ℂ)
    (hR : (Function.support R).Finite) :
    (∑ᶠ c, R c) = ∑ᶠ a, ∑ᶠ c : {c // p c = a}, R c.val := by
  classical
  calc
    _ = ∑ c ∈ hR.toFinset, R c := finsum_eq_sum R hR
    _ = ∑ᶠ a, ∑ c ∈ hR.toFinset with p c = a, R c :=
      (finsum_sum_filter p hR.toFinset R).symm
    _ = _ := by
      apply finsum_congr
      intro a
      rw [← Finset.sum_subtype_eq_sum_filter]
      symm
      apply finsum_eq_sum_of_support_subset
      intro c hc
      simpa only [Finset.mem_coe, Finset.mem_subtype, hR.mem_toFinset, Function.mem_support] using hc

private theorem regroup {C A K : Type*} [CommGroup K] [Fintype K]
    (p : C → A) (O : A → ℂ) (R : C → ℂ) (hR : ∀ c, R c = O (p c))
    (hO : (Function.support O).Finite) (obs : A → K →* ℂˣ)
    (hobs : ∀ a, obs a = 1 ↔ a ∈ Set.range p) (e : A → ℂ) (he : ∀ c, e (p c) = 1)
    (τI τG : ℂ) (hcount : ∀ c, Finite {d // p d = p c} ∧
      τI * (Nat.card {d // p d = p c} : ℂ) = τG * (Fintype.card K : ℂ)) :
    let W := fun (a : A) (κ : K) => (obs a κ : ℂ) * e a * O a
    (∀ a, (Fintype.card K : ℂ)⁻¹ * (∑ κ : K, (obs a κ : ℂ)) =
      (Set.range p).indicator (fun _ => (1 : ℂ)) a) ∧
    (Function.support R).Finite ∧
    (Function.support (Function.uncurry W)).Finite ∧
    τI * (∑ᶠ c, R c) = τG * (∑ᶠ a, ∑ κ : K, W a κ) := by
  classical
  intro W
  have hzero (a : A) (ha : a ∉ Set.range p) : (∑ k, (obs a k : ℂ)) = 0 :=
    character_sum_zero (mt (hobs a).mp ha)
  have hfin : (Function.support R).Finite := by
    apply Set.Finite.of_finite_fibers p
    · apply hO.subset
      rintro _ ⟨c, hc, rfl⟩
      rwa [Function.mem_support, ← hR]
    · rintro _ ⟨c, _, rfl⟩
      have hf : {d | p d = p c}.Finite := (hcount c).1
      exact hf.subset fun _ hd => hd.2
  refine ⟨?_, hfin, ?_, ?_⟩
  · intro a
    by_cases ha : a ∈ Set.range p
    · have hn : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      rw [Set.indicator_of_mem ha, (hobs a).mpr ha]
      simp [hn]
    · rw [Set.indicator_of_notMem ha, hzero a ha, mul_zero]
  · apply (hO.prod (Set.finite_univ (α := K))).subset
    rintro ⟨a, k⟩ h
    refine ⟨?_, Set.mem_univ k⟩
    intro ha
    exact h (mul_eq_zero_of_right _ ha)
  · rw [sum_by_fibre p R hfin, mul_finsum, mul_finsum]
    apply finsum_congr
    intro a
    dsimp only [W]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    by_cases ha : a ∈ Set.range p
    · obtain ⟨c, rfl⟩ := ha
      let := (hcount c).1
      let := Fintype.ofFinite {d // p d = p c}
      have hconst (d : {d // p d = p c}) : R d.val = O (p c) := by rw [hR, d.property]
      rw [finsum_congr hconst, finsum_eq_sum_of_fintype, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← mul_assoc,
        (hcount c).2, (hobs _).mpr ⟨c, rfl⟩, he]
      simp [mul_assoc]
    · have hempty : (∑ᶠ c : {c // p c = a}, R c.val) = 0 :=
        finsum_eq_zero_of_forall_eq_zero fun c => (ha ⟨c.val, c.property⟩).elim
      rw [hempty, hzero a ha, zero_mul, zero_mul, mul_zero, mul_zero]

/-- For the identity twist the compatible quotient measure is forced by the
centralizer measure, so conjugate representatives give the same orbital integral. -/
private theorem orbitalValue_eq_of_conj {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] {dg : Measure H} [dg.IsHaarMeasure] {S : Set H}
    (m : RegularOrbitalMeasures (MonoidHom.id H) dg S) (hm : CentralizerMeasuresConjugate m)
    (f : H → ℂ) (x y : S) (hxy : ConjClasses.mk x.val = ConjClasses.mk y.val) :
    orbitalValue m f x = orbitalValue m f y := by
  obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hxy)
  have hy : twistedConj (MonoidHom.id H) g⁻¹ x.val = y.val := by
    simpa only [twistedConj, MonoidHom.id_apply, inv_inv] using hg
  have hS : twistedConj (MonoidHom.id H) g⁻¹ x.val ∈ S := hy.symm ▸ y.property
  let t : S := ⟨_, hS⟩
  let := m.rightInvariant x
  let := m.rightInvariant t
  let := m.haar t
  have hmap := isCompatible_map_twistedConj (MonoidHom.id H) x.val g⁻¹
    (m.centralizer x) (m.centralizer t) dg (hm x g⁻¹ hS) (m.quotient x) (m.compatible x)
  have hq := IsCompatible.unique (isClosed_twistedCentralizer (MonoidHom.id H) continuous_id t.val)
    (m.compatible t) hmap
  rw [show y = t from Subtype.ext hy.symm, orbitalValue, orbitalValue, hq]
  exact (twistedOrbitalIntegral_map_conj (MonoidHom.id H) x.val g⁻¹ (m.quotient x) f).2.symm

/-- Kottwitz (9.6.4) and the change of indices from (9.6.1) to (9.6.5) in a
single geometric class, including finite support on both sides. -/
theorem adelicRegrouping (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsSeparated G.X.hom] [QuasiCompact G.X.hom] (z : GeometricClass F G)
    (dg : Measure (AdelicGroupPoints F G)) [dg.IsHaarMeasure]
    (m : RegularOrbitalMeasures (MonoidHom.id (AdelicGroupPoints F G)) dg (adelicLocus F G z))
    (hm : CentralizerMeasuresConjugate m)
    (f : AdelicGroupPoints F G → ℂ)
    (hf : ∀ y : adelicLocus F G z,
      Integrable (twistedOrbitFunction (MonoidHom.id _) y.val f) (m.quotient y))
    (r : RationalRepresentatives F G z) (s : AdelicRepresentatives F G z)
    (hfin : (Function.support (orbitalValue m f ∘ adelicPoint F G z s)).Finite)
    (K : Type v) [CommGroup K] [Fintype K]
    (obs : AdelicClasses F G z → K →* ℂˣ)
    (hobs : ∀ a, obs a = 1 ↔ a ∈ Set.range (localize F G z))
    (e : AdelicClasses F G z → ℂ) (he : ∀ c, e (localize F G z c) = 1)
    (τI τG : ℝ) (hcount : CentralizerCount F G z τI τG (Fintype.card K)) :
    AdelicRegroupingStatement F G z dg m hm f hf r s hfin K obs hobs e he τI τG hcount := by
  refine regroup (localize F G z) (orbitalValue m f ∘ adelicPoint F G z s)
    (orbitalValue m f ∘ diagonalPoint F G z r) ?_ hfin obs hobs e he τI τG ?_
  · intro c
    apply orbitalValue_eq_of_conj m hm f
    change ConjClasses.map (extendSection F G (Adeles F)) (ConjClasses.mk (r c).val) =
      ConjClasses.mk (s (localize F G z c)).val
    rw [(r c).property, (s _).property]
    rfl
  · intro c
    have hx : ConjClasses.mk (extendSection F G (AlgebraicClosure F) (r c).val) = z := by
      change ConjClasses.map (extendSection F G (AlgebraicClosure F))
        (ConjClasses.mk (r c).val) = z
      rw [(r c).property]
      exact c.property
    obtain ⟨I, i, hi, hsmooth, hconn, hfinite, hcard⟩ := hcount _ hx
    obtain ⟨φ⟩ := adelicFibre F G z (r c).val hx I i hi
    have hr : rationalClass F G z (r c).val hx = c := Subtype.ext (r c).property
    rw [hr] at φ
    refine ⟨Finite.of_equiv _ φ.symm, ?_⟩
    rw [Nat.card_congr φ]
    exact_mod_cast hcard

end Langlands.Stabilization.Elliptic
