import Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftStatement
import Langlands.BaseChange.SigmaInducedIntertwiner
import Langlands.BaseChange.TwistedLocalDescent.DiscriminantWeight
import Langlands.Group.GL.ReindexCongr
import Langlands.Representation.Classification.InverseTransposeAnalyticProof
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.Representation.EquivalencePullback
import Langlands.Representation.Twist.SubquotientProof
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Auxiliary results for `κ`-lifts of generic unitary representations

Elementary facts used to deduce the `κ`-lift of generic unitary representations from the lift of
discrete series: eigenvectors of a generator of a cyclic extension for the signs of the transfer
factors (Dedekind's independence of characters), the comparison of the elements defining the
transfer factors of the blocks and of the whole group, invariance of `IsKappaLift` under
isomorphism of the representation of `GL_m(E)` and under reindexing along equalities of ranks,
an equivalence relation identifying blocks that are isomorphic up to reindexing, and the
behaviour of Galois conjugation on `|det|^s` twists and on square-integrability. See the paired
Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands GeneralLinear

universe u v uV uW uX

section Field

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]

/-- An extension of a field of characteristic zero has characteristic zero. -/
theorem charZero_of_algebra [CharZero F] : CharZero E :=
  charZero_of_injective_algebraMap (algebraMap F E).injective

/-- For a cyclic algebra of even degree `d` that is a field, some nonzero `x` has
`σ₀ x = -x`: the sum `Σ_{i<d} (-1)^i σ₀^i` is not identically zero by Dedekind's independence of
characters, and its values are `(-1)`-eigenvectors. -/
theorem exists_ne_zero_neg_eigenvector {σ₀ : E ≃ₐ[F] E} {d : ℕ} (hcyc : IsCyclicAlgebra σ₀ d)
    (hd : Even d) : ∃ x : E, x ≠ 0 ∧ σ₀ x = -x := by
  let f : Fin d → (E →* E) := fun i => ((σ₀ ^ (i : ℕ) : E ≃ₐ[F] E) : E →+* E).toMonoidHom
  have hf : Function.Injective f := by
    intro i j hij
    have h : (σ₀ ^ (i : ℕ)) = σ₀ ^ (j : ℕ) := by
      apply AlgEquiv.ext
      intro x
      exact DFunLike.congr_fun hij x
    have hord : orderOf σ₀ = d := hcyc.2.2.2.1
    exact Fin.ext (pow_injOn_Iio_orderOf (by simp [hord]) (by simp [hord]) h)
  have hli := (linearIndependent_monoidHom E E).comp f hf
  let T : E → E := fun y => ∑ i : Fin d, (-1 : E) ^ (i : ℕ) * (σ₀ ^ (i : ℕ)) y
  have hT : ∃ y, T y ≠ 0 := by
    by_contra! hcon
    have hsum : ∑ i : Fin d, ((-1 : E) ^ (i : ℕ)) • ((fun g : E →* E => (g : E → E)) ∘ f) i = 0 := by
      funext y
      simpa [T, f, Finset.sum_apply] using hcon y
    have h0 := Fintype.linearIndependent_iff.mp hli _ hsum ⟨0, hcyc.pos⟩
    simp at h0
  obtain ⟨y, hy⟩ := hT
  refine ⟨T y, hy, ?_⟩
  obtain ⟨k, rfl⟩ := hd
  have hpow : σ₀ ^ (k + k) = 1 := hcyc.pow_eq_one
  have hsplit : ∀ y : E, σ₀ (T y) = -(T y) := by
    intro y
    simp only [T, map_sum, map_mul, map_pow, map_neg, map_one]
    have hshift : ∀ i : Fin (k + k), σ₀ ((σ₀ ^ (i : ℕ)) y) = (σ₀ ^ ((i : ℕ) + 1)) y := by
      intro i
      rw [pow_succ', AlgEquiv.mul_apply]
    simp only [hshift]
    rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : E) ^ i * (σ₀ ^ (i + 1)) y),
      Fin.sum_univ_eq_sum_range (fun i => (-1 : E) ^ i * (σ₀ ^ i) y)]
    have hk : 0 < k + k := hcyc.pos
    obtain ⟨n, hn⟩ : ∃ n, k + k = n + 1 := ⟨k + k - 1, by omega⟩
    rw [hn] at hpow ⊢
    have hodd : (-1 : E) ^ n = -1 := by
      have : Odd n := by
        rcases Nat.even_or_odd n with h | h
        · exfalso
          obtain ⟨j, hj⟩ := h
          omega
        · exact h
      exact this.neg_one_pow
    have hterm : ∀ i ∈ Finset.range n, (-1 : E) ^ i * (σ₀ ^ (i + 1)) y =
        -((-1 : E) ^ (i + 1) * (σ₀ ^ (i + 1)) y) := by
      intro i _
      rw [pow_succ]
      ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ', hpow, AlgEquiv.one_apply, hodd]
    simp only [pow_zero, AlgEquiv.one_apply, one_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
    ring
  exact hsplit y

/-- For a cyclic field extension `E/F` of degree `d` and every `n`, some nonzero `x ∈ E` has
`σ₀ x = (-1)^{n(d-1)} x`. -/
theorem exists_ne_zero_sign_eigenvector {σ₀ : E ≃ₐ[F] E} {d : ℕ} (hcyc : IsCyclicAlgebra σ₀ d)
    (n : ℕ) : ∃ x : E, x ≠ 0 ∧ σ₀ x = (-1) ^ (n * (d - 1)) * x := by
  rcases Nat.even_or_odd (n * (d - 1)) with h | h
  · exact ⟨1, one_ne_zero, by rw [h.neg_one_pow, map_one, one_mul]⟩
  · have hd1 : Odd (d - 1) := (Nat.odd_mul.mp h).2
    have hd : Even d := by
      have := hcyc.pos
      obtain ⟨j, hj⟩ := hd1
      exact ⟨j + 1, by omega⟩
    obtain ⟨x, hx, hσ⟩ := exists_ne_zero_neg_eigenvector hcyc hd
    exact ⟨x, hx, by rw [h.neg_one_pow, hσ, neg_one_mul]⟩

/-- If `e₀` and the `e_a` are eigenvectors of `σ₀` for the signs `(-1)^{m(d-1)}` and
`(-1)^{m_a(d-1)}`, with `Σ m_a = m`, then `e₀ = h ∏ e_a` for some `h ∈ Fˣ`. -/
theorem exists_unit_mul_prod_eq {σ₀ : E ≃ₐ[F] E} {d m : ℕ} (hcyc : IsCyclicAlgebra σ₀ d)
    (B : BlockShape m) (e : Fin B.length → E) (he : ∀ a, e a ≠ 0)
    (hpar : ∀ a, σ₀ (e a) = (-1) ^ (B.size a * (d - 1)) * e a) (e₀ : E) (he₀ : e₀ ≠ 0)
    (hpar₀ : σ₀ e₀ = (-1) ^ (m * (d - 1)) * e₀) :
    ∃ h : Fˣ, algebraMap F E (h : F) * ∏ a, e a = e₀ := by
  set P := ∏ a, e a with hPdef
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => he a
  have hσP : σ₀ P = (-1) ^ (m * (d - 1)) * P := by
    rw [hPdef, map_prod]
    simp only [hpar]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul, B.sum_eq]
  have hsq : ((-1 : E) ^ (m * (d - 1))) * ((-1 : E) ^ (m * (d - 1))) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hfix : σ₀ (e₀ * P⁻¹) = e₀ * P⁻¹ := by
    rw [map_mul, map_inv₀, hpar₀, hσP, mul_inv, mul_mul_mul_comm]
    have hinv : ((-1 : E) ^ (m * (d - 1)))⁻¹ = (-1 : E) ^ (m * (d - 1)) :=
      inv_eq_of_mul_eq_one_right hsq
    rw [hinv, hsq, one_mul]
  obtain ⟨q, hq⟩ := hcyc.2.2.2.2 _ hfix
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [map_zero] at hq
    exact (mul_ne_zero he₀ (inv_ne_zero hP)) hq.symm
  refine ⟨Units.mk0 q hq0, ?_⟩
  rw [Units.val_mk0, hq, mul_assoc, inv_mul_cancel₀ hP, mul_one]

end Field

section Transport

/-- Composition of reindexings along equalities of sizes. -/
theorem reindex_finCongr_reindex_finCongr {R : Type*} [CommRing R] {n₁ n₂ n₃ : ℕ}
    (h₁ : n₁ = n₂) (h₂ : n₂ = n₃) (g : GeneralLinear n₁ R) :
    GeneralLinear.reindex (R := R) (finCongr h₂) (GeneralLinear.reindex (R := R) (finCongr h₁) g) =
      GeneralLinear.reindex (R := R) (finCongr (h₁.trans h₂)) g := by
  subst h₁
  subst h₂
  simp only [RankinSelberg.reindex_finCongr_self]

/-- `η_b` is isomorphic to `η_a` after the identification of `GL_{n_b}` with `GL_{n_a}` along an
equality of ranks. -/
def RankEquivalent {ι : Type*} {K : Type*} [CommRing K] (n : ι → ℕ) {X : ι → Type*}
    [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
    (η : ∀ a, Representation ℂ (GeneralLinear (n a) K) (X a)) (a b : ι) : Prop :=
  ∃ hab : n a = n b, Nonempty (Representation.Equiv
    ((η b).comp (GeneralLinear.reindex (R := K) (finCongr hab)).toMonoidHom) (η a))

section RankEquivalent

variable {ι : Type*} {K : Type*} [CommRing K] (n : ι → ℕ) {X : ι → Type*}
  [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
  (η : ∀ a, Representation ℂ (GeneralLinear (n a) K) (X a))

theorem rankEquivalent_refl (a : ι) : RankEquivalent n η a a :=
  ⟨rfl, ⟨Langlands.Classification.QuotientHom.equivOfApplyEq _ _ fun g => by
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      RankinSelberg.reindex_finCongr_self]⟩⟩

theorem rankEquivalent_symm {a b : ι} (h : RankEquivalent n η a b) : RankEquivalent n η b a := by
  obtain ⟨hab, ⟨φ⟩⟩ := h
  refine ⟨hab.symm, ⟨?_⟩⟩
  have e : Representation.Equiv (η b)
      (((η b).comp (GeneralLinear.reindex (R := K) (finCongr hab)).toMonoidHom).comp
        (GeneralLinear.reindex (R := K) (finCongr hab.symm)).toMonoidHom) :=
    Langlands.Classification.QuotientHom.equivOfApplyEq _ _ fun g => by
      simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
        reindex_finCongr_reindex_finCongr, RankinSelberg.reindex_finCongr_self]
  exact (e.trans (Cohomology.HyperextAbutment.equivComp φ _)).symm

theorem rankEquivalent_trans {a b c : ι} (h₁ : RankEquivalent n η a b)
    (h₂ : RankEquivalent n η b c) : RankEquivalent n η a c := by
  obtain ⟨hab, ⟨φ⟩⟩ := h₁
  obtain ⟨hbc, ⟨ψ⟩⟩ := h₂
  refine ⟨hab.trans hbc, ⟨?_⟩⟩
  have e : Representation.Equiv
      ((η c).comp (GeneralLinear.reindex (R := K) (finCongr (hab.trans hbc))).toMonoidHom)
      (((η c).comp (GeneralLinear.reindex (R := K) (finCongr hbc)).toMonoidHom).comp
        (GeneralLinear.reindex (R := K) (finCongr hab)).toMonoidHom) :=
    Langlands.Classification.QuotientHom.equivOfApplyEq _ _ fun g => by
      simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
        reindex_finCongr_reindex_finCongr]
  exact e.trans ((Cohomology.HyperextAbutment.equivComp ψ _).trans φ)

end RankEquivalent

/-- Two reindexings of the same representation along equalities of ranks are equivalent after
the comparison of the ranks, when the representations are those of equal indices. -/
theorem nonempty_equiv_comp_reindex_of_eq {ι : Type*} {K : Type*} [CommRing K] (n : ι → ℕ)
    {V : ι → Type*} [∀ r, AddCommGroup (V r)] [∀ r, Module ℂ (V r)]
    (π : ∀ r, Representation ℂ (GeneralLinear (n r) K) (V r)) {r r' : ι} (hr : r' = r)
    {na nb : ℕ} (p : na = n r) (p' : nb = n r') (q : na = nb) :
    Nonempty (Representation.Equiv
      (((π r').comp (GeneralLinear.reindex (R := K) (finCongr p')).toMonoidHom).comp
        (GeneralLinear.reindex (R := K) (finCongr q)).toMonoidHom)
      ((π r).comp (GeneralLinear.reindex (R := K) (finCongr p)).toMonoidHom)) := by
  subst hr
  exact ⟨Langlands.Classification.QuotientHom.equivOfApplyEq _ _ fun g => by
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      reindex_finCongr_reindex_finCongr]⟩

end Transport

section KappaLiftTransport

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E]

/-- A `κ`-lift of `τ` is a `κ`-lift of every representation isomorphic to `τ`, with the same
operator and constant. -/
theorem isKappaLift_of_equiv_left {d m : ℕ} {b : Module.Basis (Fin d) F E} {κ : Fˣ →* Circle}
    {σ₀ : E ≃ₐ[F] E} {e₀ : E} {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {W : Type uW} [AddCommGroup W] [Module ℂ W] {W' : Type uX} [AddCommGroup W'] [Module ℂ W']
    {τ : Representation ℂ (GeneralLinear m E) W} {hτ : IsAdmissible τ}
    {τ' : Representation ℂ (GeneralLinear m E) W'} (hτ' : IsAdmissible τ')
    {π : Representation ℂ (GeneralLinear (m * d) F) V} {hπ : IsAdmissible π}
    {A : Module.End ℂ V} {c : ℂ} (eτ : Representation.Equiv τ' τ)
    (h :
      haveI := LocalFieldTopology.generalLinear_t2Space F (m * d)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_t2Space E m
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E m
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
      IsKappaLift b κ σ₀ e₀ τ hτ π hπ A c) :
    haveI := LocalFieldTopology.generalLinear_t2Space F (m * d)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
    haveI := LocalFieldTopology.generalLinear_t2Space E m
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E m
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
    IsKappaLift b κ σ₀ e₀ τ' hτ' π hπ A c := by
  have := LocalFieldTopology.generalLinear_t2Space F (m * d)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
  have := LocalFieldTopology.generalLinear_t2Space E m
  have := LocalFieldTopology.generalLinear_locallyCompactSpace E m
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
  obtain ⟨hc, hA, htr⟩ := h
  refine ⟨hc, hA, ?_⟩
  let : MeasurableSpace (GeneralLinear (m * d) F) := borel _
  have : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear m E) := borel _
  have : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
  intro μG _ μH _ φ f hφ hf hmatch
  rw [htr μG μH φ f hφ hf hmatch]
  congr 1
  have hE : ∀ (g : GeneralLinear m E) (v : W'),
      eτ.toLinearEquiv (τ' g v) = τ g (eτ.toLinearEquiv v) := fun g v =>
    Representation.IntertwiningMap.isIntertwining τ' τ eτ.toIntertwiningMap g v
  exact (DFunLike.congr_fun
    (Character.distribution_eq_of_equivariant μH τ' hτ' τ hτ eτ.toLinearEquiv hE) f).symm

/-- A `κ`-lift is transported along an equality of ranks, reindexing both groups. The element
defining the transfer factor is a function of the rank. -/
theorem isKappaLift_comp_reindex {d : ℕ} {b : Module.Basis (Fin d) F E} {κ : Fˣ →* Circle}
    {σ₀ : E ≃ₐ[F] E} (ef : ℕ → E) {n n' : ℕ} (hn : n = n')
    {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ (GeneralLinear n' E) W} {hτ : IsAdmissible τ}
    {π : Representation ℂ (GeneralLinear (n' * d) F) V} {hπ : IsAdmissible π}
    {A : Module.End ℂ V} {c : ℂ}
    (hτ' : IsAdmissible (τ.comp (GeneralLinear.reindex (R := E) (finCongr hn)).toMonoidHom))
    (hπ' : IsAdmissible (π.comp (GeneralLinear.reindex (R := F)
      (finCongr (congrArg (· * d) hn))).toMonoidHom))
    (h :
      haveI := LocalFieldTopology.generalLinear_t2Space F (n' * d)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (n' * d)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (n' * d)
      haveI := LocalFieldTopology.generalLinear_t2Space E n'
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E n'
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E n'
      IsKappaLift b κ σ₀ (ef n') τ hτ π hπ A c) :
    haveI := LocalFieldTopology.generalLinear_t2Space F (n * d)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (n * d)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (n * d)
    haveI := LocalFieldTopology.generalLinear_t2Space E n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E n
    IsKappaLift b κ σ₀ (ef n) (τ.comp (GeneralLinear.reindex (R := E) (finCongr hn)).toMonoidHom)
      hτ' (π.comp (GeneralLinear.reindex (R := F) (finCongr (congrArg (· * d) hn))).toMonoidHom)
      hπ' A c := by
  subst hn
  have e1 : τ.comp (GeneralLinear.reindex (R := E) (finCongr (rfl : n = n))).toMonoidHom = τ := by
    ext g v
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      RankinSelberg.reindex_finCongr_self]
  have e2 : π.comp (GeneralLinear.reindex (R := F)
      (finCongr (congrArg (· * d) (rfl : n = n)))).toMonoidHom = π := by
    ext g v
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      RankinSelberg.reindex_finCongr_self]
  revert hτ' hπ'
  rw [e1, e2]
  intro _ _
  exact h

end KappaLiftTransport

section Galois

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [IsModuleTopology F E]

/-- The entrywise action of an `F`-automorphism of `E` on `GL_n(E)`, as an automorphism of
topological groups. -/
def entrywiseAutContinuous (σ : E ≃ₐ[F] E) (n : ℕ) :
    GeneralLinear n E ≃ₜ* GeneralLinear n E :=
  { entrywiseAut σ n with
    continuous_toFun := continuous_entrywiseAut σ n
    continuous_invFun := continuous_entrywiseAut_symm σ n }

omit [IsTopologicalRing F] in
@[simp]
theorem entrywiseAutContinuous_toMonoidHom (σ : E ≃ₐ[F] E) (n : ℕ) :
    (entrywiseAutContinuous σ n).toMonoidHom = (entrywiseAut σ n).toMonoidHom :=
  rfl

omit [IsTopologicalRing F] in
/-- `|det(g^σ)|_E = |det g|_E`. -/
theorem determinantNorm_entrywiseAut_eq (σ : E ≃ₐ[F] E) (n : ℕ) (g : GeneralLinear n E) :
    determinantNorm E n (entrywiseAut σ n g) = determinantNorm E n g := by
  apply Units.ext
  apply NNReal.eq
  rw [determinantNorm_coe, determinantNorm_coe,
    ← TwistedLocalDescent.normalizedAbs_ofInstances,
    ← TwistedLocalDescent.normalizedAbs_ofInstances]
  have h := congrArg (fun a : NNReal => (a : ℝ))
    (congrArg Units.val (normalizedAbsUnits_algEquiv σ (GeneralLinear.determinant g)))
  simp only [LocalFieldData.normalizedAbsUnits_coe] at h
  convert h using 2
  change ((Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map (σ : E →+* E) g) : Eˣ) :
    E) = _
  rw [Matrix.GeneralLinearGroup.map_det]

omit [IsTopologicalRing F] in
/-- Galois conjugation commutes with the real power twists `ν^s`. -/
theorem realPowerTwist_comp_entrywiseAut (σ : E ≃ₐ[F] E) (n : ℕ) (s : ℝ) {X : Type uX}
    [AddCommGroup X] [Module ℂ X] (η : Representation ℂ (GeneralLinear n E) X) :
    (realPowerTwist (determinantNorm E n) s η).comp (entrywiseAut σ n).toMonoidHom =
      realPowerTwist (determinantNorm E n) s (η.comp (entrywiseAut σ n).toMonoidHom) := by
  ext g v
  simp only [MonoidHom.coe_comp, Function.comp_apply, realPowerTwist_apply,
    MulEquiv.coe_toMonoidHom, determinantNorm_entrywiseAut_eq]

end Galois

section SquareIntegrable

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Square-integrability is preserved by composition with a topological group automorphism. -/
theorem isSquareIntegrable_comp_continuousMulEquiv_of {n : ℕ} {X : Type uX} [AddCommGroup X]
    [Module ℂ X] (η : Representation ℂ (GeneralLinear n K) X)
    (θ : GeneralLinear n K ≃ₜ* GeneralLinear n K) (h : IsSquareIntegrable η) :
    IsSquareIntegrable (η.comp θ.toMonoidHom) := by
  let := centralQuotientMeasurableSpace K n
  have := centralQuotientBorelSpace K n
  intro μ _
  exact isSquareIntegrableModCenter_comp_continuousMulEquiv η θ μ (h _)

end SquareIntegrable

end Langlands.BaseChange
