import Langlands.BaseChange.CharacterFunction
import Langlands.Representation.Smooth.IsotypicQuotient
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Twisted characters from characters of an open subgroup (Clifford theory)

Let `G` be a locally profinite group, `H` an open subgroup, `ρ` an irreducible admissible
representation of `G` on a complex vector space `V`, and `A` an endomorphism of `V` with
`ρ(g) ∘ A = c(g) · (A ∘ ρ(g))`, where `c : G → ℂ` takes values in the `e`-th roots of unity
(`e > 0`), `c(g) = 1` exactly on `H`, and `A^e = 1`. The eigenspaces `V_z` of `A` are stable
under `H`, `ρ(g)` maps `V_z` onto `V_{c(g)⁻¹ z}`, and each nonzero `V_z` is an irreducible
admissible representation of `H`. The twisted trace is
`tr(ρ(φ) ∘ A) = Σ_z z · tr ρ_z(φ|_H)` (Henniart–Lemaire 2010, 2.7). Hence, if the characters of
the irreducible admissible representations of `H` are given by locally integrable functions,
so is the twisted character of `ρ` and `A`, by a function vanishing off `H`
(`exists_isTwistedCharacterFunction_of_openSubgroup`).

The ingredients: restriction of test functions to `H` and extension of functions by zero to
`G`, with the restriction of a Haar measure of `G` to `H`; additivity of the twisted
distribution in the endomorphism; the trace identity for an endomorphism that cuts out an
`H`-stable subspace (`twistedDistribution_eq_distribution_of_cut`); the eigenprojectors
`P_z = e⁻¹ Σ_{j<e} z⁻ʲ Aʲ`; irreducibility and admissibility of the eigenspaces. See the paired
Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands

universe uG uV

section ExtendByZero

variable {G : Type uG} [Group G] (H : Subgroup G)

open Classical in
/-- Extension by zero of a function on `H` to `G`. -/
def extendByZero (Θ : H → ℂ) : G → ℂ := fun g => if hg : g ∈ H then Θ ⟨g, hg⟩ else 0

theorem extendByZero_coe (Θ : H → ℂ) (h : H) : extendByZero H Θ (h : G) = Θ h := by
  simp [extendByZero]

theorem extendByZero_of_not_mem (Θ : H → ℂ) {g : G} (hg : g ∉ H) : extendByZero H Θ g = 0 := by
  simp [extendByZero, hg]

end ExtendByZero

section OpenSubgroup

variable {G : Type uG} [Group G] [TopologicalSpace G] (H : Subgroup G) (hH : IsOpen (H : Set G))

include hH in
/-- Restriction of test functions to an open subgroup. -/
def restrictTestFunction [IsTopologicalGroup G] : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H where
  toFun φ := ⟨fun h => φ (h : G), φ.locallyConstant.comp_continuous continuous_subtype_val,
    φ.hasCompactSupport.comp_isClosedEmbedding
      (H.isClosed_of_isOpen hH).isClosedEmbedding_subtypeVal⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem restrictTestFunction_apply [IsTopologicalGroup G] (φ : SchwartzBruhat G) (h : H) :
    restrictTestFunction H hH φ h = φ (h : G) := rfl

include hH in
/-- Near a point of `H` at which `Θ` is locally constant, its extension by zero is locally
constant; near a point off the closed subgroup `H`, the extension vanishes identically. -/
theorem extendByZero_eventually_eq [IsTopologicalGroup G] (Θ : H → ℂ) (g : G)
    (hg : ∀ hgH : g ∈ H, ∀ᶠ x in nhds (⟨g, hgH⟩ : H), Θ x = Θ ⟨g, hgH⟩) :
    ∀ᶠ x in nhds g, extendByZero H Θ x = extendByZero H Θ g := by
  by_cases hgH : g ∈ H
  · have he := hH.isOpenEmbedding_subtypeVal.map_nhds_eq (⟨g, hgH⟩ : H)
    change Filter.map ((↑) : H → G) (nhds (⟨g, hgH⟩ : H)) = nhds g at he
    rw [← he, Filter.eventually_map]
    filter_upwards [hg hgH] with x hx
    rw [extendByZero_coe, hx, ← extendByZero_coe H Θ ⟨g, hgH⟩]
  · have hc : IsOpen ((H : Set G)ᶜ) := (H.isClosed_of_isOpen hH).isOpen_compl
    filter_upwards [hc.mem_nhds hgH] with x hx
    rw [extendByZero_of_not_mem H Θ hx, extendByZero_of_not_mem H Θ hgH]

section Measure

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]

include hH in
/-- The inclusion of an open subgroup is a measurable embedding for the Borel σ-algebras. -/
theorem measurableEmbedding_subtypeVal : MeasurableEmbedding ((↑) : H → G) :=
  hH.isOpenEmbedding_subtypeVal.measurableEmbedding

include hH in
/-- The restriction of a Haar measure of `G` to the open subgroup `H` is a Haar measure. -/
theorem isHaarMeasure_comap_subtypeVal [IsTopologicalGroup G] (μ : Measure G) [μ.IsHaarMeasure] :
    (μ.comap ((↑) : H → G)).IsHaarMeasure :=
  Measure.IsHaarMeasure.comap (mH := inferInstance) μ (f := H.subtype)
    hH.isOpenEmbedding_subtypeVal

include hH in
/-- Integration over `H` for the restricted measure is integration over `G` of the function cut
off by the indicator of `H`. -/
theorem integral_comap_subtypeVal (μ : Measure G) (F : G → ℂ) :
    ∫ h : H, F h ∂(μ.comap ((↑) : H → G)) = ∫ g, (H : Set G).indicator F g ∂μ := by
  have he := measurableEmbedding_subtypeVal H hH
  rw [← he.integral_map, he.map_comap, Subtype.range_coe,
    integral_indicator hH.measurableSet]

include hH in
/-- The extension by zero of a function locally integrable on `H` for the restricted measure is
locally integrable on `G`. -/
theorem locallyIntegrable_extendByZero [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (μ : Measure G) (Θ : H → ℂ)
    (hΘ : LocallyIntegrable Θ (μ.comap ((↑) : H → G))) :
    LocallyIntegrable (extendByZero H Θ) μ := by
  have he := measurableEmbedding_subtypeVal H hH
  rw [locallyIntegrable_iff]
  intro k hk
  have hind : extendByZero H Θ = (H : Set G).indicator (extendByZero H Θ) := by
    funext g
    by_cases hg : g ∈ H
    · rw [Set.indicator_of_mem (show g ∈ (H : Set G) from hg)]
    · rw [Set.indicator_of_notMem (show g ∉ (H : Set G) from hg)]
      exact extendByZero_of_not_mem H Θ hg
  have hkH : IsCompact (((↑) : H → G) ⁻¹' k) :=
    (H.isClosed_of_isOpen hH).isClosedEmbedding_subtypeVal.isCompact_preimage hk
  have h1 : IntegrableOn (extendByZero H Θ ∘ ((↑) : H → G)) (((↑) : H → G) ⁻¹' k)
      (μ.comap ((↑) : H → G)) := by
    have : extendByZero H Θ ∘ ((↑) : H → G) = Θ := funext (extendByZero_coe H Θ)
    rw [this]
    exact hΘ.integrableOn_isCompact hkH
  rw [← he.integrableOn_map_iff, he.map_comap, Subtype.range_coe] at h1
  unfold IntegrableOn at h1 ⊢
  rw [hind, integrable_indicator_iff hH.measurableSet]
  unfold IntegrableOn
  rw [Measure.restrict_restrict hH.measurableSet]
  rw [Measure.restrict_restrict hk.measurableSet] at h1
  rwa [Set.inter_comm]

end Measure

end OpenSubgroup

section DistributionLinear

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
  (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)

/-- The twisted distribution is additive in the endomorphism. -/
theorem twistedDistribution_add (A B : Module.End ℂ V) :
    twistedDistribution μ ρ hρ (A + B) =
      twistedDistribution μ ρ hρ A + twistedDistribution μ ρ hρ B := by
  ext f
  let T := Character.finiteRankIntegratedAction μ ρ hρ f
  change FiniteRankEnd.trace (⟨T.val.comp (A + B), T.property.comp_right _⟩ : finiteRankEnd V) =
    FiniteRankEnd.trace (⟨T.val.comp A, T.property.comp_right _⟩ : finiteRankEnd V) +
    FiniteRankEnd.trace (⟨T.val.comp B, T.property.comp_right _⟩ : finiteRankEnd V)
  rw [← map_add]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  exact LinearMap.comp_add _ _ _

/-- The twisted distribution of the zero endomorphism vanishes. -/
theorem twistedDistribution_zero : twistedDistribution μ ρ hρ 0 = 0 := by
  have h := twistedDistribution_smul μ ρ hρ 0 0
  rwa [zero_smul, zero_smul] at h

/-- The twisted distribution of a finite sum of endomorphisms is the sum. -/
theorem twistedDistribution_sum {ι : Type*} (s : Finset ι) (A : ι → Module.End ℂ V) :
    twistedDistribution μ ρ hρ (∑ i ∈ s, A i) = ∑ i ∈ s, twistedDistribution μ ρ hρ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [twistedDistribution_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
      twistedDistribution_add, ih]

end DistributionLinear

section Cut

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  (H : Subgroup G) (hH : IsOpen (H : Set G))
  [MeasurableSpace H] [BorelSpace H] [LocallyCompactSpace H]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

include hH in
/-- Let `W` be an `H`-stable subspace and `P` an endomorphism with image in `W` that is the
identity on `ρ(h) W` for `h ∈ H` and kills `ρ(g) W` for `g ∉ H`. Then the twisted trace
`tr(ρ(φ) ∘ P)` on `G` is the character of `W` at the restriction of `φ` to `H`, for the
restriction of the Haar measure. -/
theorem twistedDistribution_eq_distribution_of_cut (μ : Measure G) [μ.IsHaarMeasure]
    (ν : Measure H) [IsFiniteMeasureOnCompacts ν] [ν.IsMulLeftInvariant]
    (hν : ν = μ.comap ((↑) : H → G))
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
    (W : Subrepresentation (ρ.comp H.subtype)) (hW : IsAdmissible W.toRepresentation)
    (P : Module.End ℂ V) (hPW : ∀ v, P v ∈ W.toSubmodule)
    (hin : ∀ g ∈ H, ∀ w ∈ W.toSubmodule, P (ρ g w) = ρ g w)
    (hout : ∀ g ∉ H, ∀ w ∈ W.toSubmodule, P (ρ g w) = 0)
    (φ : SchwartzBruhat G) :
    twistedDistribution μ ρ hρ P φ =
      Character.distribution ν W.toRepresentation hW (restrictTestFunction H hH φ) := by
  classical
  let T := Hecke.integratedAction μ ρ hρ.1 φ
  let S := LinearMap.range T
  have : FiniteDimensional ℂ S :=
    FiniteRankEnd.finiteDimensional_range (Character.finiteRankIntegratedAction μ ρ hρ φ)
  let PW : V →ₗ[ℂ] W.toSubmodule := P.codRestrict W.toSubmodule hPW
  have hPWcoe : ∀ v, (PW v : V) = P v := fun _ => rfl
  -- the action of the restricted test function on `W`
  have hTw : ∀ w : W.toSubmodule,
      Hecke.integratedAction ν W.toRepresentation hW.1 (restrictTestFunction H hH φ) w =
        PW (T w) := by
    intro w
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro L
    rw [map_sub, sub_eq_zero, Hecke.integratedAction_dual]
    change _ = (L ∘ₗ PW) (T w)
    rw [Hecke.integratedAction_dual]
    let F : G → ℂ := fun g => φ g * (L ∘ₗ PW) (ρ g w)
    have hF : F = (H : Set G).indicator F := by
      funext g
      by_cases hg : g ∈ H
      · rw [Set.indicator_of_mem (show g ∈ (H : Set G) from hg)]
      · rw [Set.indicator_of_notMem (show g ∉ (H : Set G) from hg)]
        have h0 : PW (ρ g w) = 0 := by
          apply Subtype.ext
          rw [hPWcoe, hout g hg w w.2]
          rfl
        simp only [F, LinearMap.comp_apply, h0, map_zero, mul_zero]
    change _ = ∫ g, F g ∂μ
    rw [hF, ← integral_comap_subtypeVal H hH μ F, ← hν]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    have hh : PW (ρ h w) = W.toRepresentation h w := by
      apply Subtype.ext
      rw [hPWcoe, hin h h.2 w w.2]
      rfl
    simp only [F, LinearMap.comp_apply, hh, restrictTestFunction_apply]
  let f₁ : V →ₗ[ℂ] S := T.rangeRestrict ∘ₗ P
  let g₁ : S →ₗ[ℂ] V := S.subtype
  let f₂ : W.toSubmodule →ₗ[ℂ] S := T.rangeRestrict ∘ₗ W.toSubmodule.subtype
  let g₂ : S →ₗ[ℂ] W.toSubmodule := PW ∘ₗ S.subtype
  rw [twistedDistribution_apply, Character.distribution_apply,
    FiniteRankEnd.trace_eq_of_factorization _ f₁ g₁ (by ext v; rfl),
    FiniteRankEnd.trace_eq_of_factorization _ f₂ g₂ (by
      ext w
      rw [Character.finiteRankIntegratedAction_coe, hTw]
      rfl)]
  congr 1

end Cut

section Projectors

variable {V : Type uV} [AddCommGroup V] [Module ℂ V] (A : Module.End ℂ V) (e : ℕ)

/-- For an endomorphism `A` with `A ^ e = 1` and a complex number `z` with `z ^ e = 1`, the
operator `P_z = e⁻¹ Σ_{j<e} z⁻ʲ Aʲ` is the projection onto the `z`-eigenspace of `A` along the
other eigenspaces. -/
def eigenProjector (z : ℂ) : Module.End ℂ V :=
  ((e : ℂ)⁻¹) • ∑ j ∈ Finset.range e, (z⁻¹) ^ j • A ^ j

variable {A e}

/-- `A ∘ P_z = z • P_z`: the image of `P_z` lies in the `z`-eigenspace. -/
theorem mul_eigenProjector (he : 0 < e) (hA : A ^ e = 1) {z : ℂ} (hz : z ^ e = 1) :
    A * eigenProjector A e z = z • eigenProjector A e z := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow he.ne'] at hz
    exact zero_ne_one hz
  let f : ℕ → Module.End ℂ V := fun j => (z⁻¹) ^ j • A ^ j
  have hshift : ∑ j ∈ Finset.range e, f (j + 1) = ∑ j ∈ Finset.range e, f j := by
    have h1 := Finset.sum_range_succ' f e
    rw [Finset.sum_range_succ] at h1
    have hfe : f e = f 0 := by
      simp only [f, inv_pow, hz, hA, inv_one, one_smul, pow_zero]
    rw [hfe] at h1
    exact (add_right_cancel h1).symm
  have hterm : ∀ j, A * f j = z • f (j + 1) := by
    intro j
    simp only [f, mul_smul_comm, smul_smul, pow_succ', mul_inv_cancel_left₀ hz0]
  unfold eigenProjector
  rw [mul_smul_comm, smul_comm z]
  congr 1
  change A * ∑ j ∈ Finset.range e, f j = z • ∑ j ∈ Finset.range e, f j
  rw [Finset.mul_sum, ← hshift, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => hterm j

/-- On an eigenvector with eigenvalue `ν`, `Aʲ` acts by `νʲ`. -/
theorem pow_apply_of_eigen {w : V} {ν : ℂ} (hw : A w = ν • w) (j : ℕ) :
    (A ^ j) w = ν ^ j • w := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hw, smul_smul, pow_succ]

/-- `P_z` fixes the `z`-eigenspace. -/
theorem eigenProjector_apply_of_eigen_eq (he : 0 < e) {w : V} {z : ℂ} (hz : z ≠ 0)
    (hw : A w = z • w) : eigenProjector A e z w = w := by
  unfold eigenProjector
  rw [LinearMap.smul_apply, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, pow_apply_of_eigen hw, smul_smul, ← mul_pow,
    inv_mul_cancel₀ hz, one_pow, one_smul, Finset.sum_const, Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast he.ne'),
    one_smul]

/-- `P_z` kills an eigenvector whose eigenvalue `ν ≠ z` is an `e`-th root of unity. -/
theorem eigenProjector_apply_of_eigen_ne (he : 0 < e) {w : V} {z ν : ℂ} (hz : z ^ e = 1)
    (hν : ν ^ e = 1) (hne : ν ≠ z) (hw : A w = ν • w) : eigenProjector A e z w = 0 := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow he.ne'] at hz
    exact zero_ne_one hz
  unfold eigenProjector
  rw [LinearMap.smul_apply, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, pow_apply_of_eigen hw, smul_smul]
  rw [← Finset.sum_smul]
  have hx : z⁻¹ * ν ≠ 1 := by
    intro h
    apply hne
    have h' := congrArg (fun t => z * t) h
    simp only [← mul_assoc, mul_inv_cancel₀ hz0, one_mul, mul_one] at h'
    exact h'
  have hxe : (z⁻¹ * ν) ^ e = 1 := by rw [mul_pow, inv_pow, hz, hν, inv_one, one_mul]
  have hsum : ∑ j ∈ Finset.range e, z⁻¹ ^ j * ν ^ j = 0 := by
    simp only [← mul_pow]
    rw [geom_sum_eq hx, hxe, sub_self, zero_div]
  rw [hsum, zero_smul, smul_zero]

/-- For a primitive `e`-th root of unity `ζ`, the projectors `P_{ζ^k}`, `k < e`, sum to the
identity. -/
theorem sum_eigenProjector {ζ : ℂ} (hζ : IsPrimitiveRoot ζ e) (he : 0 < e) :
    ∑ k ∈ Finset.range e, eigenProjector A e (ζ ^ k) = 1 := by
  unfold eigenProjector
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range e, ∑ k ∈ Finset.range e, ((ζ ^ k)⁻¹) ^ j • A ^ j =
      (if j = 0 then (e : ℂ) else 0) • A ^ j := by
    intro j hj
    rw [← Finset.sum_smul]
    congr 1
    have hpow : ∀ k, ((ζ ^ k)⁻¹) ^ j = ((ζ ^ j)⁻¹) ^ k := by
      intro k
      rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
    simp only [hpow]
    split_ifs with h0
    · subst h0
      simp
    · have hx : (ζ ^ j)⁻¹ ≠ 1 := by
        rw [Ne, inv_eq_one]
        exact hζ.pow_ne_one_of_pos_of_lt h0 (Finset.mem_range.1 hj)
      have hxe : ((ζ ^ j)⁻¹) ^ e = 1 := by
        rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, inv_one]
      rw [geom_sum_eq hx, hxe, sub_self, zero_div]
  rw [Finset.sum_congr rfl hinner]
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_range, he, ↓reduceIte, pow_zero,
    smul_smul]
  rw [inv_mul_cancel₀ (by exact_mod_cast he.ne'), one_smul]

end Projectors

section CutIrreducible

variable {G : Type uG} [Group G] (H : Subgroup G)
  {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

/-- Let `W` be an `H`-stable subspace and `P` an endomorphism fixing `W` pointwise that is the
identity on `ρ(h) W` for `h ∈ H` and kills `ρ(g) W` for `g ∉ H`. If `ρ` is irreducible and
`W ≠ 0`, then `W` is an irreducible representation of `H`: the `G`-translates of a nonzero
`H`-stable subspace `U ⊆ W` span `V`, and `P` maps their span into `U`. -/
theorem isIrreducible_of_cut (hirr : ρ.IsIrreducible) (W : Subrepresentation (ρ.comp H.subtype))
    (hW : W ≠ ⊥) (P : Module.End ℂ V) (hfix : ∀ w ∈ W.toSubmodule, P w = w)
    (hin : ∀ g ∈ H, ∀ w ∈ W.toSubmodule, P (ρ g w) = ρ g w)
    (hout : ∀ g ∉ H, ∀ w ∈ W.toSubmodule, P (ρ g w) = 0) :
    W.toRepresentation.IsIrreducible := by
  have hne : (⊥ : Subrepresentation W.toRepresentation) ≠ ⊤ := by
    obtain ⟨w, hwW, hw0⟩ : ∃ w ∈ W.toSubmodule, w ≠ 0 := by
      by_contra! h
      apply hW
      apply Subrepresentation.toSubmodule_injective
      exact (Submodule.eq_bot_iff _).2 h
    intro h
    have hmem : (⟨w, hwW⟩ : W.toSubmodule) ∈ (⊤ : Subrepresentation W.toRepresentation) := trivial
    rw [← h] at hmem
    exact hw0 (congrArg Subtype.val ((Submodule.mem_bot ℂ).1 hmem))
  refine { exists_pair_ne := ⟨⊥, ⊤, hne⟩, eq_bot_or_eq_top := fun U => ?_ }
  by_cases hU : U = ⊥
  · exact Or.inl hU
  right
  let U' : Submodule ℂ V := U.toSubmodule.map W.toSubmodule.subtype
  let X : Subrepresentation ρ :=
    { toSubmodule := ⨆ g : G, U'.map (ρ g)
      apply_mem_toSubmodule := fun g' v hv => by
        have hle : (⨆ g : G, U'.map (ρ g)).map (ρ g') ≤ ⨆ g : G, U'.map (ρ g) := by
          rw [Submodule.map_iSup]
          refine iSup_le fun g => ?_
          rw [← Submodule.map_comp]
          refine le_iSup_of_le (g' * g) ?_
          rw [map_mul]
          rfl
        exact hle (Submodule.mem_map_of_mem hv) }
  have hU'X : U' ≤ X.toSubmodule := by
    refine le_iSup_of_le 1 ?_
    intro x hx
    rw [map_one]
    exact ⟨x, hx, rfl⟩
  have hXtop : X = ⊤ := by
    rcases hirr.eq_bot_or_eq_top X with h | h
    · exfalso
      apply hU
      apply Subrepresentation.toSubmodule_injective
      change U.toSubmodule = ⊥
      rw [Submodule.eq_bot_iff]
      intro u hu
      have hu' : (u : V) ∈ X.toSubmodule := hU'X (Submodule.mem_map_of_mem hu)
      rw [h] at hu'
      exact Subtype.ext ((Submodule.mem_bot ℂ).1 hu')
    · exact h
  have hPX : X.toSubmodule.map P ≤ U' := by
    change (⨆ g : G, U'.map (ρ g)).map P ≤ U'
    rw [Submodule.map_iSup]
    refine iSup_le fun g => ?_
    rw [Submodule.map_le_iff_le_comap]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    change P (ρ g u) ∈ U'
    by_cases hg : g ∈ H
    · rw [hin g hg u u.2]
      refine ⟨W.toRepresentation ⟨g, hg⟩ u, U.apply_mem_toSubmodule ⟨g, hg⟩ hu, rfl⟩
    · rw [hout g hg u u.2]
      exact U'.zero_mem
  apply Subrepresentation.toSubmodule_injective
  refine eq_top_iff.2 fun w _ => ?_
  have hwX : (w : V) ∈ X.toSubmodule := by rw [hXtop]; trivial
  have hPw : P w ∈ U' := hPX (Submodule.mem_map_of_mem hwX)
  rw [hfix w w.2] at hPw
  obtain ⟨u, hu, hu'⟩ := hPw
  have : u = w := Subtype.ext hu'
  rw [← this]
  exact hu

end CutIrreducible

section RestrictAdmissible

variable {G : Type uG} [Group G] [TopologicalSpace G]
  (H : Subgroup G) (hH : IsOpen (H : Set G))
  {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

include hH in
/-- A subrepresentation of the restriction of an admissible representation to an open subgroup
is admissible. -/
theorem isAdmissible_subrepresentation_restrict (hρ : IsAdmissible ρ)
    (W : Subrepresentation (ρ.comp H.subtype)) : IsAdmissible W.toRepresentation := by
  constructor
  · intro w
    obtain ⟨K, hK⟩ := hρ.1 (w : V)
    refine ⟨K.comap H.subtype continuous_subtype_val, fun k => ?_⟩
    apply Subtype.ext
    exact hK ⟨(k.1 : G), k.2⟩
  · intro K
    let KG : OpenSubgroup G :=
      { toSubgroup := K.toSubgroup.map H.subtype
        isOpen' := by
          have h := hH.isOpenEmbedding_subtypeVal.isOpenMap _ K.isOpen
          have he : ((K.toSubgroup.map H.subtype : Subgroup G) : Set G) =
              Subtype.val '' (K : Set H) := by
            ext x
            simp
          change IsOpen ((K.toSubgroup.map H.subtype : Subgroup G) : Set G)
          rw [he]
          exact h }
    have : Module.Finite ℂ (fixedVectors ρ KG.toSubgroup) := hρ.2 KG
    let f : fixedVectors W.toRepresentation K.toSubgroup →ₗ[ℂ] fixedVectors ρ KG.toSubgroup :=
      LinearMap.codRestrict _ (W.toSubmodule.subtype ∘ₗ (fixedVectors _ K.toSubgroup).subtype)
        (fun x => by
          rintro ⟨k, ⟨k', hk', rfl⟩⟩
          have := x.2 ⟨k', hk'⟩
          exact congrArg Subtype.val this)
    have hf : Function.Injective f := by
      intro x y hxy
      have h := congrArg (fun z : fixedVectors ρ KG.toSubgroup => (z : V)) hxy
      apply Subtype.ext
      apply Subtype.ext
      exact h
    exact Module.Finite.of_injective f hf

end RestrictAdmissible

section Clifford

variable {G : Type uG} [Group G] {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- If `ρ(g) ∘ A = c(g) · (A ∘ ρ(g))` with `c(g) ≠ 0`, then `ρ(g)` maps the `z`-eigenspace of
`A` into its `c(g)⁻¹ z`-eigenspace. -/
theorem apply_eigen_of_twist {ρ : Representation ℂ G V} {A : Module.End ℂ V} {c : G → ℂ}
    (hc : ∀ g, ρ g ∘ₗ A = c g • (A ∘ₗ ρ g)) {g : G} (hcg : c g ≠ 0) {z : ℂ} {w : V}
    (hw : A w = z • w) : A (ρ g w) = ((c g)⁻¹ * z) • ρ g w := by
  have h := LinearMap.congr_fun (hc g) w
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, hw, map_smul] at h
  rw [mul_smul, h, smul_smul, inv_mul_cancel₀ hcg, one_smul]

/-- The `z`-eigenspace of `A` as a representation of `H`, when `c = 1` on `H`. -/
def eigenSubrepresentation (H : Subgroup G) (ρ : Representation ℂ G V) (A : Module.End ℂ V)
    (c : G → ℂ) (hc : ∀ g, ρ g ∘ₗ A = c g • (A ∘ₗ ρ g)) (hcH : ∀ g ∈ H, c g = 1) (z : ℂ) :
    Subrepresentation (ρ.comp H.subtype) where
  toSubmodule := Module.End.eigenspace A z
  apply_mem_toSubmodule h w hw := by
    rw [Module.End.mem_eigenspace_iff] at hw ⊢
    have h1 : c h = 1 := hcH h h.2
    have := apply_eigen_of_twist hc (g := (h : G)) (by rw [h1]; exact one_ne_zero) hw
    rw [h1, inv_one, one_mul] at this
    exact this

variable [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- **Clifford theory for an open subgroup.** Let `ρ` be an irreducible admissible representation
of `G`, `H` an open subgroup, `c : G → ℂ` with `c(g)^e = 1` and `c(g) = 1 ↔ g ∈ H`, and `A` an
endomorphism with `ρ(g) ∘ A = c(g) · (A ∘ ρ(g))` and `A^e = 1`, where `e > 0`. If the character of
every irreducible admissible representation of `H` is given by a function that is locally
constant near the points of `H` satisfying `R`, then the twisted character `φ ↦ tr(ρ(φ) ∘ A)` is
given by a function on `G`, vanishing off `H`, that is locally constant near every point of `G`
satisfying `R`. The function is `Σ_k ζ^k Θ_k` on `H`, where `ζ` is a primitive `e`-th root of
unity and `Θ_k` is the character of the `ζ^k`-eigenspace of `A` as a representation of `H`. -/
theorem exists_isTwistedCharacterFunction_of_openSubgroup
    (H : Subgroup G) (hH : IsOpen (H : Set G)) [LocallyCompactSpace H] (R : G → Prop)
    (hchar : ∀ {W : Type uV} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
      (hσ : IsAdmissible σ), σ.IsIrreducible →
        ∃ Θ : H → ℂ, IsCharacterFunction σ hσ Θ ∧ ∀ h : H, R h → ∀ᶠ x in nhds h, Θ x = Θ h)
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible)
    (A : Module.End ℂ V) (c : G → ℂ) (hc : ∀ g, ρ g ∘ₗ A = c g • (A ∘ₗ ρ g))
    (e : ℕ) (he : 0 < e) (hce : ∀ g, c g ^ e = 1) (hcH : ∀ g, c g = 1 ↔ g ∈ H)
    (hA : A ^ e = 1) :
    ∃ Θ : G → ℂ, IsTwistedCharacterFunction ρ hρ A Θ ∧
      ∀ g, R g → ∀ᶠ x in nhds g, Θ x = Θ g := by
  classical
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / e) with hζdef
  have hζ : IsPrimitiveRoot ζ e := Complex.isPrimitiveRoot_exp e he.ne'
  have hζe : ∀ k : ℕ, (ζ ^ k) ^ e = 1 := fun k => by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hζ0 : ∀ k : ℕ, ζ ^ k ≠ 0 := fun k => pow_ne_zero k (hζ.ne_zero he.ne')
  have hc0 : ∀ g, c g ≠ 0 := fun g h0 => by
    have := hce g
    rw [h0, zero_pow he.ne'] at this
    exact zero_ne_one this
  have hcH' : ∀ g ∈ H, c g = 1 := fun g hg => (hcH g).2 hg
  let W : ℕ → Subrepresentation (ρ.comp H.subtype) := fun k =>
    eigenSubrepresentation H ρ A c hc hcH' (ζ ^ k)
  let P : ℕ → Module.End ℂ V := fun k => eigenProjector A e (ζ ^ k)
  have hPW : ∀ k v, P k v ∈ (W k).toSubmodule := fun k v => by
    change P k v ∈ Module.End.eigenspace A (ζ ^ k)
    rw [Module.End.mem_eigenspace_iff]
    exact LinearMap.congr_fun (mul_eigenProjector he hA (hζe k)) v
  have hfix : ∀ k, ∀ w ∈ (W k).toSubmodule, P k w = w := fun k w hw =>
    eigenProjector_apply_of_eigen_eq he (hζ0 k) (Module.End.mem_eigenspace_iff.1 hw)
  have hin : ∀ k, ∀ g ∈ H, ∀ w ∈ (W k).toSubmodule, P k (ρ g w) = ρ g w := by
    intro k g hg w hw
    have h1 := apply_eigen_of_twist hc (hc0 g) (Module.End.mem_eigenspace_iff.1 hw)
    rw [hcH' g hg, inv_one, one_mul] at h1
    exact eigenProjector_apply_of_eigen_eq he (hζ0 k) h1
  have hout : ∀ k, ∀ g ∉ H, ∀ w ∈ (W k).toSubmodule, P k (ρ g w) = 0 := by
    intro k g hg w hw
    have h1 := apply_eigen_of_twist hc (hc0 g) (Module.End.mem_eigenspace_iff.1 hw)
    refine eigenProjector_apply_of_eigen_ne he (hζe k) ?_ ?_ h1
    · rw [mul_pow, inv_pow, hce g, inv_one, one_mul, hζe k]
    · intro heq
      apply hg
      rw [← hcH g]
      have h2 : (c g)⁻¹ = 1 := by
        have := congrArg (fun t => t * (ζ ^ k)⁻¹) heq
        simpa [mul_assoc, mul_inv_cancel₀ (hζ0 k)] using this
      exact inv_eq_one.1 h2
  have hadm : ∀ k, IsAdmissible (W k).toRepresentation := fun k =>
    isAdmissible_subrepresentation_restrict H hH ρ hρ (W k)
  -- the character function of each eigenspace
  have hΘk : ∀ k, ∃ Θ : H → ℂ, IsCharacterFunction (W k).toRepresentation (hadm k) Θ ∧
      ∀ h : H, R h → ∀ᶠ x in nhds h, Θ x = Θ h := by
    intro k
    by_cases hWk : W k = ⊥
    · refine ⟨0, fun ν _ => ⟨locallyIntegrable_zero, fun f => ?_⟩,
        fun h _ => Filter.Eventually.of_forall fun _ => rfl⟩
      have hWk' : (W k).toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hWk
      have hx0 : ∀ x : (W k).toSubmodule, x = 0 := fun x =>
        Subtype.ext ((Submodule.eq_bot_iff _).1 hWk' x x.2)
      have hT : Character.finiteRankIntegratedAction ν (W k).toRepresentation (hadm k) f = 0 :=
        Subtype.ext (LinearMap.ext fun x => (hx0 _).trans (hx0 _).symm)
      rw [Character.distribution_apply, hT, map_zero]
      simp
    · exact hchar (W k).toRepresentation (hadm k)
        (isIrreducible_of_cut H ρ hirr (W k) hWk (P k) (hfix k) (hin k) (hout k))
  choose Θk hΘk hlock using hΘk
  let ΘH : H → ℂ := fun h => ∑ k ∈ Finset.range e, ζ ^ k * Θk k h
  have hAsum : A = ∑ k ∈ Finset.range e, ζ ^ k • P k := by
    calc A = A * ∑ k ∈ Finset.range e, P k := by rw [sum_eigenProjector hζ he, mul_one]
      _ = ∑ k ∈ Finset.range e, ζ ^ k • P k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => mul_eigenProjector he hA (hζe k)
  refine ⟨extendByZero H ΘH, fun μ _ => ?_, fun g hg => ?_⟩
  · let ν : Measure H := μ.comap ((↑) : H → G)
    have _ : ν.IsHaarMeasure := isHaarMeasure_comap_subtypeVal H hH μ
    have hli : ∀ k, LocallyIntegrable (Θk k) ν := fun k => (hΘk k ν).1
    have hliH : LocallyIntegrable ΘH ν :=
      locallyIntegrable_finsetSum _ fun k _ => (hli k).smul (ζ ^ k)
    refine ⟨locallyIntegrable_extendByZero H hH μ ΘH hliH, fun φ => ?_⟩
    have hint : ∀ k, Integrable (fun h => restrictTestFunction H hH φ h * Θk k h) ν := fun k =>
      (hli k).integrable_smul_left_of_hasCompactSupport
        (restrictTestFunction H hH φ).continuous (restrictTestFunction H hH φ).hasCompactSupport
    have hrhs : ∫ x, φ x * extendByZero H ΘH x ∂μ =
        ∫ h, restrictTestFunction H hH φ h * ΘH h ∂ν := by
      have hF : (fun x => φ x * extendByZero H ΘH x) =
          (H : Set G).indicator (fun x => φ x * extendByZero H ΘH x) := by
        funext x
        by_cases hx : x ∈ H
        · rw [Set.indicator_of_mem (show x ∈ (H : Set G) from hx)]
        · rw [Set.indicator_of_notMem (show x ∉ (H : Set G) from hx),
            extendByZero_of_not_mem H ΘH hx, mul_zero]
      rw [hF, ← integral_comap_subtypeVal H hH μ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
      simp only [extendByZero_coe, restrictTestFunction_apply]
    have hsplit : ∫ h, restrictTestFunction H hH φ h * ΘH h ∂ν =
        ∑ k ∈ Finset.range e, ζ ^ k * ∫ h, restrictTestFunction H hH φ h * Θk k h ∂ν := by
      have hfun : (fun h => restrictTestFunction H hH φ h * ΘH h) =
          fun h => ∑ k ∈ Finset.range e, ζ ^ k * (restrictTestFunction H hH φ h * Θk k h) := by
        funext h
        simp only [ΘH, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hfun, integral_finsetSum _ fun k _ => (hint k).const_mul (ζ ^ k)]
      exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    rw [hrhs, hsplit, hAsum, twistedDistribution_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [twistedDistribution_smul, LinearMap.smul_apply, smul_eq_mul,
      twistedDistribution_eq_distribution_of_cut H hH μ ν rfl ρ hρ (W k) (hadm k) (P k)
        (hPW k) (hin k) (hout k), (hΘk k ν).2]
  · refine extendByZero_eventually_eq H hH ΘH g fun hgH => ?_
    have hall : ∀ᶠ x in nhds (⟨g, hgH⟩ : H), ∀ k ∈ Finset.range e,
        Θk k x = Θk k ⟨g, hgH⟩ :=
      (Filter.eventually_all_finset _).2 fun k _ => hlock k ⟨g, hgH⟩ hg
    filter_upwards [hall] with x hx
    exact Finset.sum_congr rfl fun k hk => by rw [hx k hk]

end Clifford

end Langlands.BaseChange
