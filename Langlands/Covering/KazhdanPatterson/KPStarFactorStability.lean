import Langlands.Covering.KazhdanPatterson.KPStarFactorTransport
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationDeterminantCharacter

/-! # Local stability of a star-sign factor in a fixed root field -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.Polynomial LocalClassField LocalField Filter Classical
open scoped _root_.Topology

variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [NeZero (2 : F)] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [NeZero (2 : E)]

/-- The quadratic symbol on field elements, with value one at zero entries as
in the definition of the star sign. -/
def kpQuadraticEntrySign (x y : E) : ℤˣ :=
  if h : x ≠ 0 ∧ y ≠ 0 then hilbertSymbol E (Units.mk0 x h.1) (Units.mk0 y h.2) else 1

private theorem nearby_square_ratio {x : E} (hx : x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∃ t : Eˣ, y = x * (t : E) ^ 2 := by
  have h : ∀ᶠ z : E in 𝓝 1, ∃ t : Eˣ, z = (t : E) ^ 2 := by
    have hop : Topology.IsOpenEmbedding (Units.val : Eˣ → E) := by
      refine ⟨Units.isEmbedding_val₀, ?_⟩
      have hr : Set.range (Units.val : Eˣ → E) = {0}ᶜ := by
        ext z
        exact ⟨fun ⟨u, hu⟩ => hu ▸ u.ne_zero, fun hz => ⟨Units.mk0 z hz, rfl⟩⟩
      rw [hr]
      exact isOpen_compl_singleton
    have he : Filter.map (Units.val : Eˣ → E) (𝓝 1) = 𝓝 1 := hop.map_nhds_eq 1
    rw [← he,
      ← localFieldPowerMapOpenAtOne_units (F := E) 2 (by simpa using (NeZero.ne (2 : E)))]
    change ∀ᶠ t : Eˣ in 𝓝 1, ∃ s : Eˣ, ((t ^ 2 : Eˣ) : E) = (s : E) ^ 2
    exact Eventually.of_forall fun t => ⟨t, Units.val_pow_eq_pow_val _ _⟩
  have ht : Tendsto (fun y : E => y / x) (𝓝 x) (𝓝 1) := by
    simpa only [id_eq, div_self hx] using (continuous_id.div_const x).tendsto x
  filter_upwards [ht.eventually h] with y hy
  obtain ⟨t, ht⟩ := hy
  exact ⟨t, by rw [← ht, mul_div_cancel₀ _ hx]⟩

/-- Local constancy of the quadratic symbol away from zero in each variable. -/
theorem kpQuadraticEntrySign_eventually {I : Type*} {l : Filter I} {x y : E} {u v : I → E}
    (hx : x ≠ 0) (hy : y ≠ 0) (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y)) :
    ∀ᶠ i in l, kpQuadraticEntrySign (u i) (v i) = kpQuadraticEntrySign x y := by
  filter_upwards [hu.eventually (nearby_square_ratio hx), hv.eventually (nearby_square_ratio hy)]
    with i hi hj
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hj
  have h1 : u i ≠ 0 := ha.symm ▸ mul_ne_zero hx (pow_ne_zero _ a.ne_zero)
  have h2 : v i ≠ 0 := hb.symm ▸ mul_ne_zero hy (pow_ne_zero _ b.ne_zero)
  have he : Units.mk0 (u i) h1 = Units.mk0 x hx * a ^ 2 := Units.ext ha
  have he' : Units.mk0 (v i) h2 = Units.mk0 y hy * b ^ 2 := Units.ext hb
  rw [kpQuadraticEntrySign, dite_eq_left ⟨h1, h2⟩, kpQuadraticEntrySign, dite_eq_left ⟨hx, hy⟩,
    he, he', hilbertSymbol_mul_sq_left, hilbertSymbol_mul_sq_right]

/-- The symbol is unchanged by a field isomorphism, by the norm criterion. -/
theorem kpQuadraticEntrySign_map (e : F ≃+* E) (x y : F) :
    kpQuadraticEntrySign (e x) (e y) = kpQuadraticEntrySign x y := by
  by_cases hx : x = 0
  · simp [hx, kpQuadraticEntrySign]
  by_cases hy : y = 0
  · simp [hy, kpQuadraticEntrySign]
  have hx' := (map_ne_zero_iff e e.injective).mpr hx
  have hy' := (map_ne_zero_iff e e.injective).mpr hy
  rw [kpQuadraticEntrySign, dite_eq_left ⟨hx', hy'⟩, kpQuadraticEntrySign, dite_eq_left ⟨hx, hy⟩]
  suffices h : ∀ a b : ℤˣ, (a = 1 ↔ b = 1) → a = b by
    apply h
    rw [hilbertSymbol_eq_one_iff, hilbertSymbol_eq_one_iff]
    simp only [Units.val_mk0]
    constructor
    · rintro ⟨s, t, ht⟩
      exact ⟨e.symm s, e.symm t, e.injective (by simpa using ht)⟩
    · rintro ⟨s, t, ht⟩
      exact ⟨e s, e t, by simpa using congrArg e ht⟩
  intro a b hab
  rcases Int.units_eq_one_or a with ha | ha
  · exact ha.trans (hab.mp ha).symm
  rcases Int.units_eq_one_or b with hb | hb
  · exact False.elim ((by decide : (-1 : ℤˣ) ≠ 1) (ha.symm.trans (hab.mpr hb)))
  exact ha.trans hb.symm

variable [Algebra F E]

/-- Evaluate a factor after identifying its root field with a fixed field. -/
theorem kpStarSignFactor_eq_entrySign (r : ℕ) (χ P : F[X]) (hi : Irreducible P)
    (e : AdjoinRoot P ≃ₐ[F] E) :
    kpStarSignFactor r χ P = kpQuadraticEntrySign (e (AdjoinRoot.root P))
      (kpStarSecondEntry r χ (e (AdjoinRoot.root P))) := by
  let : Fact (Irreducible P) := ⟨hi⟩
  let : FiniteDimensional F (AdjoinRoot P) := (AdjoinRoot.powerBasis hi.ne_zero).finite
  let := FiniteExtension.normedField F (AdjoinRoot P)
  let := FiniteExtension.valuativeRel F (AdjoinRoot P)
  have := FiniteExtension.isLocalField F (AdjoinRoot P)
  have : NeZero (2 : AdjoinRoot P) :=
    ⟨fun h => two_ne_zero ((algebraMap F (AdjoinRoot P)).injective (by rw [map_ofNat, map_zero]; exact h))⟩
  have he : kpStarSecondEntry r χ (e (AdjoinRoot.root P)) =
      e (kpStarSecondEntry r χ (AdjoinRoot.root P)) := by
    simp only [kpStarSecondEntry, map_div₀, map_mul, map_pow, map_neg, map_one, map_ofNat,
      ← aeval_algHom_apply]
  rw [he, ← show (fun x => e.toRingEquiv x) = e from rfl]
  rw [kpQuadraticEntrySign_map, kpStarSignFactor, dite_eq_left hi]
  rfl

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [NeZero (2 : F)] [NeZero (2 : E)] in
private theorem tendsto_aeval_of_coeff {I : Type} {l : Filter I} {x : E} {u : I → E}
    {χ : F[X]} {ψ : I → F[X]} {r : ℕ} (h : Continuous (algebraMap F E))
    (hχ : χ.natDegree = r) (hψ : ∀ i, (ψ i).natDegree = r)
    (hc : ∀ k, Tendsto (fun i => (ψ i).coeff k) l (𝓝 (χ.coeff k)))
    (hu : Tendsto u l (𝓝 x)) : Tendsto (fun i => aeval (u i) (ψ i)) l (𝓝 (aeval x χ)) := by
  have he (z : E) (P : F[X]) (hp : P.natDegree = r) :
      aeval z P = ∑ k ∈ Finset.range (r + 1), algebraMap F E (P.coeff k) * z ^ k := by
    conv_lhs => rhs; rw [P.as_sum_range_C_mul_X_pow]
    simp only [hp, map_sum, map_mul, aeval_C, map_pow, aeval_X]
  simp_rw [he _ _ hχ, fun i => he (u i) (ψ i) (hψ i)]
  exact tendsto_finsetSum _ fun k _ => ((h.tendsto _).comp (hc k)).mul (hu.pow k)

/-- For irreducible factors with their root fields identified with one local field,
coefficient convergence and convergence of the chosen roots stabilize the sign
provided both limiting symbol entries are nonzero. -/
def KPStarFactorStabilityStatement : Prop :=
  ∀ {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [NeZero (2 : F)] [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [NeZero (2 : E)] [Algebra F E], Continuous (algebraMap F E) →
  ∀ {I : Type} {l : Filter I} {r : ℕ} {χ : F[X]} {ψ : I → F[X]} {x : E} {u : I → E},
    χ.natDegree = r → (∀ i, (ψ i).natDegree = r) →
    (∀ k, Tendsto (fun i => (ψ i).coeff k) l (𝓝 (χ.coeff k))) → Tendsto u l (𝓝 x) →
    x ≠ 0 → kpStarSecondEntry r χ x ≠ 0 →
    ∀ᶠ i in l, ∀ Q : F[X], Irreducible Q → ∀ e : AdjoinRoot Q ≃ₐ[F] E,
      e (AdjoinRoot.root Q) = u i → kpStarSignFactor r (ψ i) Q =
        kpQuadraticEntrySign x (kpStarSecondEntry r χ x)

theorem kpStarFactorStability : KPStarFactorStabilityStatement := by
  intro F E _ _ _ _ _ _ _ _ _ _ _ h I l r χ ψ x u hχ hψ hc hu hx hy
  have hv : Tendsto (fun i => kpStarSecondEntry r (ψ i) (u i)) l (𝓝 (kpStarSecondEntry r χ x)) := by
    exact (tendsto_const_nhds.mul (tendsto_aeval_of_coeff h hχ hψ hc hu.neg)).div
      (tendsto_const_nhds.mul hu) (mul_ne_zero two_ne_zero hx)
  filter_upwards [kpQuadraticEntrySign_eventually hx hy hu hv] with i hi
  intro Q hQ e he
  rw [kpStarSignFactor_eq_entrySign r _ Q hQ e, he]
  exact hi

end Langlands.KazhdanPatterson
