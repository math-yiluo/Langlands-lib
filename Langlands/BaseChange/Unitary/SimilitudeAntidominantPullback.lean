import Langlands.BaseChange.Unitary.SimilitudePositiveOrders
import Langlands.BaseChange.Unitary.PrincipalSeriesChamberDescent

/-! # Antidominant characters and pullback along the torus norm -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open PrincipalSeries Langlands.Group.RelativeWeyl

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

private theorem initial_sum_height (p : Equiv.Perm (Fin n)) (k : ℕ) :
    0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
      (((i.rev : ℤ) - i) - (((p i).rev : ℤ) - p i)) := by
  let f (i : Fin n) : ℤ := (i.rev : ℤ) - i
  let a : ℤ := (n : ℤ) - 1 - 2 * k
  let g (i : Fin n) := max (f i - a) 0
  have he : ∑ i, (g i - g (p i)) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp p g, sub_self]
  rw [← he, Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  have := Fin.val_rev i
  have := Fin.val_rev (p i)
  unfold g f a
  split <;> omega

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- Test the logarithm on the cone of nonnegative partial sums. -/
def NonnegativeOnPositiveOrders (χ : C.principalSeriesBorel.UnramifiedCharacter) : Prop :=
  ∀ t : C.T, C.HasPositiveOrders t → 0 ≤ Real.log ‖(χ.toMonoidHom t : ℂ)‖

variable {T : TorusCoordinates C.principalSeriesBorel} {R : RootData T}

/-- The height cocharacter minus any Weyl translate has nonnegative partial sums. -/
theorem hasPositiveOrders_height_sub (h2 : IsUnit (2 : S)) (R : RootData T)
    {τ : T.Lattice} (hτ : ∀ w i, (C.fullMatrixChart h2).latticeOrd T w i τ = (i.rev : ℤ) - i)
    (x : C.principalSeriesBorel.W) :
    C.HasPositiveOrders (T.atUniformizer (τ - R.actLattice x τ)) := by
  let M := C.fullMatrixChart h2
  let p := M.model.weylPerm x
  have he (w i) : C.diagonalOrd (T.atUniformizer (τ - R.actLattice x τ)) w i =
      ((i.rev : ℤ) - i) - (((((p w)⁻¹ i).rev) : ℤ) - (p w)⁻¹ i) := by
    change M.latticeOrd T w i (τ - R.actLattice x τ) = _
    rw [map_sub, hτ]
    have h : M.latticeOrd T w (p w ((p w)⁻¹ i)) (R.actLattice x τ) =
        M.latticeOrd T w ((p w)⁻¹ i) τ := M.latticeOrd_action M.model M.toHom_incl R x τ w _
    rw [show p w ((p w)⁻¹ i) = i from (p w).apply_symm_apply i, hτ] at h
    rw [h]
  constructor
  · intro w k
    simp only [he]
    exact initial_sum_height (p w)⁻¹ k
  intro w
  simp only [he]
  rw [Finset.sum_sub_distrib, Equiv.sum_comp (p w)⁻¹ (fun i => (i.rev : ℤ) - i), sub_self]

theorem antidominant_iff_positiveOrders (h2 : IsUnit (2 : S))
    (hR : C.HasMatrixRootData T R (MonoidHom.id C.T) none)
    (χ : C.principalSeriesBorel.UnramifiedCharacter) :
    R.IsAntidominant χ ↔ C.NonnegativeOnPositiveOrders χ := by
  have hq : 0 < Real.log (T.q : ℝ) := Real.log_pos (by exact_mod_cast T.one_lt_q)
  constructor
  · intro hχ t ht
    have h := C.mu_nonneg_of_positiveOrders h2 hR χ hχ t ht
    erw [T.mu_toAdd_valuation, le_div_iff₀ hq, zero_mul] at h
    exact h
  intro hχ
  let M := C.fullMatrixChart h2
  obtain ⟨τ, hτ⟩ := M.exists_height T
  have hp : R.IsRegularPositive τ := by
    intro j
    obtain ⟨e, he, hj⟩ := M.exists_entry_root T R hR j
    rw [hj]
    change 0 < M.latticeOrd T e.1 e.2.1 τ - M.latticeOrd T e.1 e.2.2 τ
    rw [hτ, hτ]
    have h1 := Fin.val_rev e.2.1
    have h2' := Fin.val_rev e.2.2
    have h3 : (e.2.1 : ℕ) < e.2.2 := he.1
    omega
  apply ((C.hasReflectionDescent h2 hR).antidominant_iff hp χ).mpr
  intro x
  have h : 0 ≤ T.muHom χ (τ - R.actLattice x τ) :=
    div_nonneg (hχ _ (C.hasPositiveOrders_height_sub h2 R hτ x)) hq.le
  rw [map_sub, sub_nonneg] at h
  exact h

/-- A maximum of the absolute parameter on the orbit of a regular cocharacter
produces an antidominant translate. -/
theorem exists_antidominant_translate (h2 : IsUnit (2 : S))
    (hR : C.HasMatrixRootData T R (MonoidHom.id C.T) none)
    (χ : C.principalSeriesBorel.UnramifiedCharacter) :
    ∃ r : C.principalSeriesBorel.WeylRepresentative, R.IsAntidominant (r.translate χ) := by
  have : Finite C.principalSeriesBorel.W :=
    Finite.of_injective _ (C.principalSeriesMatrixModel h2).weylPerm_injective
  obtain ⟨τ, hτ⟩ := (C.fullMatrixChart h2).exists_regularPositive hR
  obtain ⟨x, -, hx⟩ := Set.exists_max_image Set.univ (fun x => T.mu χ (R.actLattice x τ))
    (Set.finite_univ) ⟨1, Set.mem_univ _⟩
  let r := C.weylRepresentative h2 x⁻¹
  have hr : r.classOf = x⁻¹ := C.classOf_weylRepresentative h2 _
  have he (t : T.Lattice) : T.mu (r.translate χ) t = T.mu χ (R.actLattice x t) := by
    change Real.log ‖(χ.toMonoidHom (torusAction C.principalSeriesBorel.borel.M
      r.classOf⁻¹ (T.atUniformizer t)) : ℂ)‖ / Real.log (T.q : ℝ) = _
    rw [← T.mu_toAdd_valuation, R.valuation_equivariant, hr, inv_inv,
      TorusCoordinates.atUniformizer, T.valuation_uniformizer]
    rfl
  refine ⟨r, ((C.hasReflectionDescent h2 hR).antidominant_iff hτ _).mpr ?_⟩
  intro w
  rw [he, he, ← R.actLattice_mul]
  exact hx _ (Set.mem_univ _)

end SimilitudeModel

theorem weylCharacter_mul_translate {G : Type*} [Group G] [TopologicalSpace G]
    {B : BorelData G} (η : B.UnramifiedCharacter) (w : B.W) (r : B.WeylRepresentative) :
    η.weylCharacter (w * r.classOf) = (r.translate η).weylCharacter w := by
  apply MonoidHom.ext
  intro t
  have h := map_mul (torusAction B.borel.M) r.classOf⁻¹ w⁻¹
  rw [← mul_inv_rev] at h
  exact congrArg η.toMonoidHom (DFunLike.congr_fun h t)

theorem pullback_translate_eq {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] {B : BorelData G} {B₀ : BorelData H}
    {σ : CyclicBorelAction B} (N : σ.NormComparison B₀) (χ : B₀.UnramifiedCharacter)
    (s : B₀.WeylRepresentative) : (N.pullback χ).weylCharacter (N.fixedEquiv s.classOf).val =
      (N.pullback (s.translate χ)).toMonoidHom := by
  apply MonoidHom.ext
  intro t
  have h := N.equivariant s.classOf⁻¹ t
  rw [map_inv N.fixedEquiv] at h
  exact congrArg χ.toMonoidHom h

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)
  {T₀ : TorusCoordinates D.base.principalSeriesBorel} {R₀ : RootData T₀}
  {T : TorusCoordinates D.upper.principalSeriesBorel} {R : RootData T}

/-- Pullback preserves antidominance for the two matrix root systems. -/
theorem antidominant_pullback
    (hR₀ : D.base.HasMatrixRootData T₀ R₀ (MonoidHom.id D.base.T) none)
    (hR : D.upper.HasMatrixRootData T R (MonoidHom.id D.upper.T) none)
    {χ : D.base.principalSeriesBorel.UnramifiedCharacter} (hχ : R₀.IsAntidominant χ) :
    R.IsAntidominant (D.normComparison.pullback χ) := by
  have h2 := (two_ne_zero (α := F)).isUnit
  have h2' : IsUnit (2 : D.extension.L) := by
    have h := h2.map (algebraMap F D.extension.L)
    rwa [map_ofNat] at h
  apply (D.upper.antidominant_iff_positiveOrders h2' hR _).mpr
  intro t ht
  exact (D.base.antidominant_iff_positiveOrders h2 hR₀ χ).mp hχ _
    (D.hasPositiveOrders_torusNorm t ht)

/-- In a stable orbit, descend to an antidominant character with antidominant pullback. -/
theorem exists_antidominant_pullback
    (hR₀ : D.base.HasMatrixRootData T₀ R₀ (MonoidHom.id D.base.T) none)
    (hR : D.upper.HasMatrixRootData T R (MonoidHom.id D.upper.T) none)
    (η : D.upper.principalSeriesBorel.UnramifiedCharacter) (x : D.upper.principalSeriesBorel.W)
    (hx : (D.cyclicTranslate η).toMonoidHom = η.weylCharacter x) :
    ∃ χ, R₀.IsAntidominant χ ∧ R.IsAntidominant (D.normComparison.pullback χ) ∧
      ∃ w, η.weylCharacter w = (D.normComparison.pullback χ).toMonoidHom := by
  obtain ⟨χ, r, hr⟩ := D.exists_pullback_of_stable T₀ η x hx
  obtain ⟨s, hs⟩ := D.base.exists_antidominant_translate (two_ne_zero (α := F)).isUnit hR₀ χ
  let w := (D.normComparison.fixedEquiv s.classOf).val
  refine ⟨s.translate χ, hs, D.antidominant_pullback hR₀ hR hs, w * r.classOf, ?_⟩
  rw [weylCharacter_mul_translate η w r, ← hr]
  exact pullback_translate_eq D.normComparison χ s

end UnramifiedSimilitudeDatum
end Langlands.BaseChange.Unitary
