import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalTemperedStatements
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCompleteFlags
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenLeviSplit
import Langlands.LocalFactor.ComplexCharacterExistence
import Langlands.Representation.RealReductive.TemperedMinimalEmbedding

/-! # Tempered presentation in diagonal torus coordinates -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open ClassicalForm Langlands.RealReductive Langlands.LocalFactor.Archimedean _root_.MeasureTheory
open scoped _root_.Matrix

universe v w
variable {n N : ℕ}

/-- Separate the coordinates by restricting to the single-coordinate subgroups. -/
theorem exists_unitary_data_product (ψ : (Fin n → ℂˣ) →* ℂˣ) (hc : Continuous ψ)
    (hu : ∀ t, ‖(ψ t : ℂ)‖ = 1) :
    ∃ d : Fin n → ComplexCharacterData, IsUnitary (dataCharacter d) ∧
      ∀ t, ψ t = ∏ i, (d i).character (t i) := by
  let η (i : Fin n) : ℂˣ →ₜ* ℂˣ :=
    ⟨ψ.comp (MonoidHom.mulSingle (fun _ : Fin n => ℂˣ) i), hc.comp (continuous_mulSingle (A := fun _ : Fin n => ℂˣ) i)⟩
  refine ⟨fun i => complexCharacterData (η i), fun i z => hu (Pi.mulSingle i z), ?_⟩
  intro t
  change ψ t = ∏ i, ψ (Pi.mulSingle i (t i))
  rw [← map_prod, Finset.univ_prod_mulSingle]

theorem character_complexExponentialUnit (d : ComplexCharacterData) (x : ℝ) :
    (d.character (complexExponentialUnit x) : ℂ) = Complex.exp (2 * d.exponent * x) := by
  have hp := Real.exp_pos x
  have hne : (Real.exp x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [d.character_eq, coe_complexExponentialUnit, Complex.norm_real, Real.norm_of_nonneg hp.le,
    div_self hne, one_zpow, one_mul, Complex.cpow_def_of_ne_zero hne,
    ← Complex.ofReal_log hp.le, Real.log_exp, mul_comm]

private theorem linear_eq_of_exp_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E →ₗ[ℝ] ℂ) (h : ∀ x, Complex.exp (f x) = Complex.exp (g x)) : f = g := by
  ext x
  have he : (fun t : ℝ => Complex.exp ((t : ℂ) * f x)) = fun t : ℝ => Complex.exp ((t : ℂ) * g x) := by
    funext t
    simpa only [map_smul, Complex.real_smul] using h (t • x)
  have hd (c : ℂ) : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * c)) c 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const c).cexp)
  exact (hd (f x)).unique (he.symm ▸ hd (g x))

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) ℂ)]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) ℂ) G} {lab : Fin N → ℤ}

/-- Recover the specified compact character and split differential from the
same tuple of complex characters of a coordinate torus. -/
theorem exists_unitary_flag_data (P : FlagPair R lab) (hl : Function.Injective lab)
    (hr : ∀ (X : P.pair.splitPart) i, ((X : Matrix (Fin N) (Fin N) ℂ) i i).im = 0)
    (r : Fin n → Fin N) (ι : (Fin n → ℂˣ) →* P.pair.leviSubgroup) (hi : Continuous ι)
    (hs : Function.Surjective ι)
    (hrow : ∀ t i, (R.toUnits (ι t)).val (r i) (r i) = (t i : ℂ))
    (δ : (Fin n → ComplexCharacterData) → P.pair.zeroLeviSubgroup →* ℂˣ)
    (hδ : ∀ d (m : P.pair.zeroLeviSubgroup) (t : Fin n → ℂˣ),
      (∀ i, (R.toUnits m).val (r i) (r i) = (t i : ℂ)) → δ d m = ∏ i, (d i).character (t i))
    (χ : P.pair.zeroLeviSubgroup →* ℂˣ) (hχ : Continuous χ) (ν : P.pair.ComplexDual)
    (hu : ∀ x, ‖(χ x : ℂ)‖ = 1) (him : ∀ a, (ν a).re = 0) :
    ∃ d : Fin n → ComplexCharacterData, IsUnitary (dataCharacter d) ∧ χ = δ d ∧
      ν = exponentDual P.pair r (fun i => 2 * (d i).exponent) := by
  obtain ⟨ψ, hc, hunit, hm, ha⟩ := P.pair.exists_unitary_leviCharacter χ hχ ν hu him
  obtain ⟨d, hd, he⟩ := exists_unitary_data_product (ψ.comp ι) (hc.comp hi) (fun t => hunit (ι t))
  refine ⟨d, hd, ?_, ?_⟩
  · ext m : 1
    rw [← hm]
    obtain ⟨t, ht⟩ := hs ⟨m, m.2.1⟩
    refine (congrArg ψ ht.symm).trans ((he t).trans (hδ d m t ?_).symm)
    intro i
    have h := hrow t i
    rw [ht] at h
    exact h
  · apply linear_eq_of_exp_eq (E := P.pair.splitPart)
    intro X
    let a (i : Fin N) := ((X : Matrix (Fin N) (Fin N) ℂ) i i).re
    have hre (i : Fin N) : (a i : ℂ) = (X : Matrix (Fin N) (Fin N) ℂ) i i :=
      Complex.ext rfl (hr X i).symm
    have hx : (X : Matrix (Fin N) (Fin N) ℂ) = Matrix.diagonal fun i => algebraMap ℝ ℂ (a i) := by
      have his := ((P.scalar_of_injective hl) X X.2).1
      exact his.diagonal_diag.symm.trans (congrArg Matrix.diagonal (funext fun i => (hre i).symm))
    obtain ⟨t, ht⟩ := hs (P.pair.splitPartExp X)
    have ht' (i : Fin n) : t i = complexExponentialUnit (a (r i)) := by
      apply Units.ext
      have h := hrow t i
      rw [ht, toUnits_splitPartExp_diagonal P X a hx, Matrix.diagonal_apply_eq] at h
      exact h.symm
    change Complex.exp (ν X) = Complex.exp (∑ i, 2 * (d i).exponent *
      (X : Matrix (Fin N) (Fin N) ℂ) (r i) (r i))
    have he' : ψ (ι t) = ∏ i, (d i).character (t i) := he t
    rw [← ha, ← ht, he', Units.coe_prod, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ht', character_complexExponentialUnit, hre]

/-- For an inner-type group with only minimal cuspidal pairs, a complete
flag and a parametrization of its Levi by diagonal torus coordinates give
the tempered presentation when all unitary principal series are irreducible. -/
theorem temperedFlagPresentation (P : FlagPair R lab) (hl : Function.Injective lab)
    (hR : R.IsInnerType) (hc : ∀ Q : ParabolicPair R, Q.IsCuspidal → Q.IsMinimal)
    (hr : ∀ (X : P.pair.splitPart) i, ((X : Matrix (Fin N) (Fin N) ℂ) i i).im = 0)
    (r : Fin n → Fin N) (ι : (Fin n → ℂˣ) →* P.pair.leviSubgroup) (hi : Continuous ι)
    (hs : Function.Surjective ι)
    (hrow : ∀ t i, (R.toUnits (ι t)).val (r i) (r i) = (t i : ℂ))
    (δ : (Fin n → ComplexCharacterData) → P.pair.zeroLeviSubgroup →* ℂˣ)
    (hδ : ∀ d (m : P.pair.zeroLeviSubgroup) (t : Fin n → ℂˣ),
      (∀ i, (R.toUnits m).val (r i) (r i) = (t i : ℂ)) → δ d m = ∏ i, (d i).character (t i))
    (hcont : ∀ d, Continuous (δ d))
    (I : (Fin n → ComplexCharacterData) → HilbertRepresentation.{v,v} G)
    (hI : ∀ d, I d = P.pair.normalizedInduction (HilbertRepresentation.ofCharacter (δ d) (hcont d))
      (exponentDual P.pair r (fun i => 2 * (d i).exponent)))
    (hiI : ∀ d, IsUnitary (dataCharacter d) → (I d).IsIrreducible)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] (μ : Measure R.zeroGroup)
    [μ.IsHaarMeasure] (π : HilbertRepresentation.{v,w} G) (hirr : π.IsIrreducible)
    (hu : π.IsUnitary) (htemp : IsTempered R π μ) :
    ∃ d, IsUnitary (dataCharacter d) ∧ IsUnitaryEquivalent π (I d) := by
  have hab (x y : P.pair.zeroLeviSubgroup) : x * y = y * x :=
    Subtype.ext (congrArg (fun z : P.pair.leviSubgroup => z.val) (P.levi_commute hl ⟨x,x.2.1⟩ ⟨y,y.2.1⟩).eq)
  obtain ⟨χ, hχ, ν, hunit, him, e, he⟩ :=
    temperedCharacterEmbedding P.pair (P.minimal_of_injective hl) hR hc hab μ π hirr hu htemp
  obtain ⟨d, hd, rfl', rfl''⟩ := exists_unitary_flag_data P hl hr r ι hi hs hrow δ hδ χ hχ ν hunit him
  subst χ ν
  have hir := hiI d hd
  refine ⟨d, hd, ?_⟩
  rw [hI] at hir ⊢
  exact ⟨LinearIsometryEquiv.ofSurjective e
    (HilbertRepresentation.surjective_of_isometry_intertwines (σ := π) hirr.1 hir e he), he⟩

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
