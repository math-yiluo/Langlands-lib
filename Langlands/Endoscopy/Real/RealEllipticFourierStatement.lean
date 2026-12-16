import Langlands.Endoscopy.Real.RealEllipticCohomologyStatement
import Langlands.Endoscopy.Real.RealEllipticLabelStatement
import Mathlib.Topology.Algebra.Group.Quotient

/-! # Continuous characters of the real twisted elliptic cohomology group -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal

namespace EllipticCohomology

variable {m : ℕ}

/-- On the first member of a boundary pair every entry is a positive real norm. -/
theorem boundary_pos (g : Points m) (i : Half m) :
    0 < (((boundary m g).val.1 i : ℂˣ) : ℂ).re := by
  change 0 < ((↑(g i / (star (g i))⁻¹) : ℂ)).re
  rw [div_inv_eq_mul, Units.val_mul, Units.coe_star, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re]
  exact Complex.normSq_pos.mpr (g i).ne_zero

/-- The fixed coordinates of the second member of a boundary pair are trivial. -/
theorem boundary_fixed (g : Points m) (i : Fin m) : (boundary m g).val.2 (some i) = 1 := by
  change g (some i) / g (some i) = 1
  exact div_self' _

/-- Detect the neutral class using closed conditions in the space of cycles. -/
theorem mem_boundary_iff (hg : RealEllipticCohomologyStatement) (p : cycles m) :
    p ∈ (boundary m).range ↔ (∀ i, 0 ≤ (p.val.1 i : ℂ).re) ∧ ∀ i, p.val.2 (some i) = 1 := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨fun i => (boundary_pos g i).le, boundary_fixed g⟩
  rintro ⟨hp, ht⟩
  obtain ⟨⟨s,t⟩, hst⟩ := (hg m).2 (classOf m p)
  change classOf m (representative m (s, pad m t)) = classOf m p at hst
  obtain ⟨g, he⟩ := (classOf_eq _ _).mp hst.symm
  have hs : s = 1 := by
    funext i
    change s i = 1
    rcases Int.units_eq_one_or (s i) with h|h
    · exact h
    have e := congrArg (fun x : cycles m => x.val.1 i) he
    change (boundary m g).val.1 i = p.val.1 i / ellipticSigns m s i at e
    have hn : ellipticSigns m s i = -1 := by
      apply Units.ext
      change ((s i : ℤ) : ℂ) = _
      simp [h]
    have hpos := boundary_pos g i
    rw [e, hn, div_neg, div_one, Units.val_neg, Complex.neg_re] at hpos
    exact False.elim ((not_lt_of_ge (neg_nonpos.mpr (hp i))) hpos)
  have hu : t = 1 := by
    funext i
    have e := congrArg (fun x : cycles m => x.val.2 (some i)) he
    change (boundary m g).val.2 (some i) = p.val.2 (some i) / Circle.toUnits (t i) at e
    rw [boundary_fixed, ht, one_div, eq_inv_iff_mul_eq_one, one_mul] at e
    exact Circle.ext (congrArg Units.val e)
  rw [hs, hu, map_one, show ((1 : PairSigns m), (1 : CompactElliptic m)) = 1 from rfl,
    map_one, div_one] at he
  exact ⟨g, he⟩

theorem boundary_closed (hg : RealEllipticCohomologyStatement) (m : ℕ) :
    IsClosed ((boundary m).range : Set (cycles m)) := by
  have he : ((boundary m).range : Set (cycles m)) =
      (⋂ i, {p : cycles m | 0 ≤ (p.val.1 i : ℂ).re}) ∩
      (⋂ i, {p : cycles m | p.val.2 (some i) = 1}) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe,
      mem_boundary_iff hg]
  rw [he]
  apply IsClosed.inter
  · exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const

theorem comparison_continuous (m : ℕ) : Continuous (comparison m) := by
  have hc : Continuous Circle.toUnits :=
    Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val
  have hs : Continuous (ellipticSigns m) := continuous_of_discreteTopology
  apply QuotientGroup.continuous_mk.comp
    (f := fun x : PairSigns m × (Fin m → Circle) => representative m (x.1, pad m x.2))
  apply Continuous.subtype_mk
  apply Continuous.prodMk (hs.comp continuous_fst)
  apply continuous_pi
  rintro (_|i)
  · exact continuous_const (y := Circle.toUnits 1)
  · exact hc.comp ((continuous_apply i).comp continuous_snd)

/-- The comparison uses the quotient topology on cycles modulo boundaries. -/
def coordinates (hg : RealEllipticCohomologyStatement) (m : ℕ) :
    PairSigns m × (Fin m → Circle) ≃ₜ* H1 m := by
  letI : T1Space (H1 m) := QuotientGroup.t1Space_iff.mpr (boundary_closed hg m)
  let e := MulEquiv.ofBijective (comparison m) (hg m)
  have hc : Continuous e.toEquiv := comparison_continuous m
  exact ⟨e, hc, hc.homeoOfEquivCompactToT2.continuous_invFun⟩

/-- A sign on each coordinate and an integral weight on each fixed circle. -/
abbrev Frequency (m : ℕ) := PairSigns m × Multiplicative (Fin m → ℤ)

/-- Evaluate a frequency on the coordinate group. -/
def wave (d : Frequency m) : (PairSigns m × (Fin m → Circle)) →ₜ* ℂˣ where
  toFun x := signLabel m d.1 x.1 * ∏ i, Circle.toUnits (x.2 i) ^ d.2.toAdd i
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul, mul_zpow,
      Finset.prod_mul_distrib, mul_mul_mul_comm]
  continuous_toFun := by
    have hc : Continuous Circle.toUnits :=
      Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val
    apply Continuous.mul
    · exact (continuous_of_discreteTopology (f := signLabel m d.1)).comp continuous_fst
    · exact continuous_finsetProd _ fun i _ => (hc.comp ((continuous_apply i).comp continuous_snd)).zpow _

/-- The character on cohomology determined by the coordinate formula. -/
def fourier (hg : RealEllipticCohomologyStatement) (m : ℕ) :
    Frequency m →* (H1 m →ₜ* ℂˣ) where
  toFun d := (wave d).comp ⟨(coordinates hg m).symm.toMulEquiv.toMonoidHom,
    (coordinates hg m).symm.continuous⟩
  map_one' := by
    ext p : 1
    let x := (coordinates hg m).symm p
    change signLabel m 1 x.1 * (∏ i : Fin m, Circle.toUnits (x.2 i) ^ (0 : Fin m → ℤ) i) = 1
    simp
  map_mul' d e := by
    ext p : 1
    let x := (coordinates hg m).symm p
    change wave (d * e) x = wave d x * wave e x
    change signLabel m (d.1 * e.1) x.1 * (∏ i, Circle.toUnits (x.2 i) ^
        (d.2.toAdd i + e.2.toAdd i)) = (signLabel m d.1 x.1 * ∏ i, Circle.toUnits (x.2 i) ^ d.2.toAdd i) *
        (signLabel m e.1 x.1 * ∏ i, Circle.toUnits (x.2 i) ^ e.2.toAdd i)
    rw [map_mul, MonoidHom.mul_apply, mul_mul_mul_comm]
    simp only [zpow_add, Finset.prod_mul_distrib]

theorem fourier_comparison (hg : RealEllipticCohomologyStatement) (d : Frequency m)
    (x : PairSigns m × (Fin m → Circle)) : fourier hg m d (comparison m x) = wave d x := by
  change wave d ((coordinates hg m).symm (coordinates hg m x)) = _
  rw [ContinuousMulEquiv.symm_apply_apply]

theorem fourier_representative (hg : RealEllipticCohomologyStatement) (d : Frequency m)
    (s : PairSigns m) (t : CompactElliptic m) :
    fourier hg m d (classOf m (representative m (s, t))) =
      signLabel m d.1 s * ∏ i, Circle.toUnits (t (some i)) ^ d.2.toAdd i := by
  rw [class_representative, fourier_comparison]
  rfl

/-- Convert a character with trivial weight on the inverted coordinate to a frequency. -/
def frequency (s : PairSigns m) (b : Half m → ℕ) : Frequency m :=
  (s, Multiplicative.ofAdd fun i => (b (some i) : ℤ))

theorem fourier_frequency (hg : RealEllipticCohomologyStatement) (s : PairSigns m)
    (b : Half m → ℕ) (hb : b none = 0) (z : PairSigns m) (t : CompactElliptic m) :
    fourier hg m (frequency s b) (classOf m (representative m (z, t))) =
      signLabel m z s * ellipticCharacter b t := by
  rw [fourier_representative, signLabel_comm z s]
  change signLabel m s z * (∏ i, Circle.toUnits (t (some i)) ^ (b (some i) : ℤ)) =
    signLabel m s z * ∏ i : Option (Fin m), Circle.toUnits (t i) ^ b i
  rw [Fintype.prod_option, hb, pow_zero, one_mul]
  simp only [zpow_natCast]

end EllipticCohomology

open EllipticCohomology

/-- The continuous complex characters of the quotient, parametrized by signs and weights. -/
def RealEllipticFourierStatement : Prop :=
  ∀ m : ℕ, ∃! e : Frequency m ≃* (H1 m →ₜ* ℂˣ), ∀ d x, e d (comparison m x) = wave d x

variable {m : ℕ}

theorem RealEllipticFourierStatement.bijective (h : RealEllipticFourierStatement)
    (hg : RealEllipticCohomologyStatement) (m : ℕ) : Function.Bijective (fourier hg m) := by
  obtain ⟨e, he, _⟩ := h m
  have hfun : ⇑(fourier hg m) = ⇑e := by
    funext d
    ext p : 1
    obtain ⟨x, rfl⟩ := (hg m).2 p
    rw [he, fourier_comparison]
  rw [hfun]
  exact e.bijective

/-- Evaluation of the matched extensions on the actual geometric class. -/
theorem MatchesLabel.fourier {C : Type*} [Group C] {q : C →* ℤˣ} {p : C →* PairSigns m}
    {z : PairSigns m} {k : Fin m → ℕ}
    {E : ComponentExtension q (kernelLabel p q z) ≃ EllipticExtension (stableWeight k - torusRho m)}
    (h : MatchesLabel p q z k E) (hg : RealEllipticCohomologyStatement)
    (ρ : ComponentExtension q (kernelLabel p q z)) (s : C) (t : CompactElliptic m) :
    ρ.val s * (E ρ).val ⟨t, (q s)⁻¹⟩ =
      EllipticCohomology.fourier hg m (frequency (p s) (stableWeight k - torusRho m))
        (classOf m (representative m (z, t))) := by
  rw [h, fourier_frequency hg _ _ rfl]

end Langlands.Endoscopy.Real
