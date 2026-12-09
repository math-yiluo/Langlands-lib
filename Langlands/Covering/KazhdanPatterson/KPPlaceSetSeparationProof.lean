import Langlands.Covering.KazhdanPatterson.KPPlaceSetSeparationIntegral
import Langlands.Covering.KazhdanPatterson.KPTorusStoneVonNeumannCenter

/-!
# The separation of the cosets `H̃_{*,𝔸}(S) η` by the Jacquet integrals

This module proves `KPPlaceSetWhittakerSeparationStatement`, the global form of Lemma I.3.1 of
Kazhdan and Patterson (*Metaplectic forms*, §I.3, p. 74; proof p. 75) at the places of a large
finite set `S`, in the place-set setting of §II.2, pp. 118–119.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open KTheory NumberField MeasureTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl)
open Filter _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

section Helpers

/-- For the permutation matrix `P` of the reversal of `Fin r`, `P l P⁻¹` is upper unitriangular for
every lower unitriangular `l`. -/
theorem permGL_revPerm_conj_mem_upperUnipotent {r : ℕ} {R : Type*} [CommRing R]
    {g : GeneralLinear r R} (hg : g ∈ lowerUnipotent r R) :
    GroupScheme.GeneralLinear.permGL R Fin.revPerm * g *
        (GroupScheme.GeneralLinear.permGL R Fin.revPerm)⁻¹ ∈ upperUnipotent r R := by
  have hentry (i j : Fin r) :
      (GroupScheme.GeneralLinear.permGL R Fin.revPerm * g *
        (GroupScheme.GeneralLinear.permGL R Fin.revPerm)⁻¹ : GeneralLinear r R) i j =
        (g : Matrix (Fin r) (Fin r) R) i.rev j.rev := by
    have h := GroupScheme.GeneralLinear.permGL_symm_conj_apply (A := R) (Fin.revPerm (n := r)) g i j
    rw [Fin.revPerm_symm] at h
    exact h
  rw [mem_lowerUnipotent_iff] at hg
  rw [mem_upperUnipotent_iff]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [hentry]
    exact hg.1 _ _ (Fin.rev_lt_rev.mpr hij)
  · rw [hentry]
    exact hg.2 i.rev

/-- A homomorphism into `ℂˣ` with continuous values in `ℂ` is continuous. -/
theorem continuous_units_of_continuous_val {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (χ : G →* ℂˣ) (h : Continuous fun g => (χ g : ℂ)) : Continuous χ := by
  refine Units.continuous_iff.mpr ⟨h, ?_⟩
  have heq : (fun g => (((χ g)⁻¹ : ℂˣ) : ℂ)) = (fun g => (χ g : ℂ)) ∘ fun g => g⁻¹ :=
    funext fun g => by rw [Function.comp_apply, map_inv]
  rw [heq]
  exact h.comp continuous_inv

end Helpers

section Characters

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {H : ∀ v, Subgroup (D.localCocycle v).Extension} {hH : IsKPLocalMaximalAbelianFamily D H}
  {hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D)}
  {ω' : kpAdelicLocalProduct D H →* ℂˣ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]

local notation "V" => NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation:max "E" v:max => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation:max "q" v:max => projection (D.localCocycle v)

/-- The local characters `λ_v` are continuous when `ω'` is continuous for the adelic topology. -/
theorem continuous_kpLocalSphericalCharacter
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hH : ∀ v, H v ≤ kpLocalTorusPreimage D v)
    (hωc : letI := D.adelicTopology; Continuous ω') (v : V) :
    Continuous (kpLocalSphericalCharacter D H hB ω' v) := by
  classical
  let := D.adelicTopology
  have := D.adelic_isTopologicalGroup hOpen
  have hp : Continuous (kpNumberFieldAdelicProjection D) :=
    (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ).continuous
  have hT : kpAdelicLocalProduct D H ≤ borelTorusPreimage (kpNumberFieldAdelicProjection D) :=
    kpAdelicLocalProduct_le_kpAdelicTorusPreimage D H hH
  have hδ := continuous_borelHalfModulus_of_le_borelTorusPreimage hp hT hB
  have hemb : Continuous (kpLocalSubgroupEmbedding D H v) :=
    ((D.continuous_localEmbedding hOpen v).comp continuous_subtype_val).subtype_mk _
  refine continuous_units_of_continuous_val _ ?_
  have heq : (fun m : H v => (kpLocalSphericalCharacter D H hB ω' v m : ℂ)) = fun m =>
      (ω' (kpLocalSubgroupEmbedding D H v m) : ℂ) *
        (borelHalfModulus (kpNumberFieldAdelicProjection D)
          ⟨kpLocalSubgroupEmbedding D H v m, hB (kpLocalSubgroupEmbedding D H v m).2⟩ : ℂ) :=
    funext fun m => by
      rw [kpLocalSphericalCharacter_eq_comp, MonoidHom.comp_apply, coe_kpAdelicSphericalCharacter]
  rw [heq]
  exact ((Units.continuous_val.comp hωc).comp hemb).mul (hδ.comp hemb)

/-- The characters `h ↦ λ_v(e h e⁻¹)` are continuous when `ω'` is. -/
theorem continuous_kpSeparationCharacter
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hωc : letI := D.adelicTopology; Continuous ω') (v : V) (e : kpLocalTorusPreimage D v) :
    Continuous (kpSeparationCharacter D hH hB ω' v e) := by
  have hlam := continuous_kpLocalSphericalCharacter (hB := hB) hOpen hπ hH.1 hωc v
  exact hlam.comp (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _)

omit [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
/-- The components of a family `b` with `σ(P_{w₀}) = D.coverMap b` lie over the permutation
matrix `P_{w₀}` of the reversal of `Fin r`. -/
theorem projection_eq_permGL_revPerm (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    {b : D.RestrictedLocalCovers}
    (hσb : σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm) = D.coverMap b) (v : V) :
    q v (b v) = GroupScheme.GeneralLinear.permGL (F v) Fin.revPerm := by
  change (b v).right = GroupScheme.GeneralLinear.permGL (F v) Fin.revPerm
  rw [← kpAdelicGLEval_projection_coverMap D b v, ← hσb, hσ]
  have h : kpAdelicGLEval r v (AdelicGL.rational K r (GroupScheme.GeneralLinear.permGL K Fin.revPerm)) =
      Matrix.GeneralLinearGroup.map ((kpAdeleEval v).comp (algebraMap K (Adeles K)))
        (GroupScheme.GeneralLinear.permGL K Fin.revPerm) :=
    Units.ext (Matrix.ext fun _ _ => rfl)
  rw [h, GroupScheme.GeneralLinear.map_permGL]

end Characters

section LocalData

/-- Near the identity matrix, the entries above the diagonal of `B M B⁻¹` lie in a given
neighbourhood of `0`. -/
theorem eventually_matrix_conj_entry_mem {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {r : ℕ} (B : GeneralLinear r R) {Ω : Set R} (hΩ : Ω ∈ 𝓝 0) :
    ∀ᶠ M in 𝓝 (1 : Matrix (Fin r) (Fin r) R), ∀ i j : Fin r, i < j →
      ((B : Matrix (Fin r) (Fin r) R) * M * ((B⁻¹ : GeneralLinear r R) : Matrix (Fin r) (Fin r) R))
        i j ∈ Ω := by
  rw [eventually_all]
  intro i
  rw [eventually_all]
  intro j
  by_cases hij : i < j
  · have hc : Continuous fun M : Matrix (Fin r) (Fin r) R =>
        ((B : Matrix (Fin r) (Fin r) R) * M *
          ((B⁻¹ : GeneralLinear r R) : Matrix (Fin r) (Fin r) R)) i j :=
      ((continuous_const.mul continuous_id).mul continuous_const).matrix_elem i j
    have h0 : ((B : Matrix (Fin r) (Fin r) R) * (1 : Matrix (Fin r) (Fin r) R) *
        ((B⁻¹ : GeneralLinear r R) : Matrix (Fin r) (Fin r) R) : Matrix (Fin r) (Fin r) R) i j =
        0 := by
      simp [Matrix.one_apply_ne (ne_of_lt hij)]
    have hΩ1 : Ω ∈ 𝓝 (((B : Matrix (Fin r) (Fin r) R) * (1 : Matrix (Fin r) (Fin r) R) *
        ((B⁻¹ : GeneralLinear r R) : Matrix (Fin r) (Fin r) R) : Matrix (Fin r) (Fin r) R) i j) := by
      rw [h0]
      exact hΩ
    have hpre := (hc.continuousAt (x := 1)).preimage_mem_nhds hΩ1
    filter_upwards [hpre] with M hM _ using hM
  · exact Eventually.of_forall fun M h => absurd h hij

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {hA : ∀ a : A, a ^ n = 1}
  {H : ∀ v, Subgroup (D.localCocycle v).Extension} {hH : IsKPLocalMaximalAbelianFamily D H}
  {hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D)}
  {ω' : kpAdelicLocalProduct D H →* ℂˣ}
  {S : Finset (NumberFieldPlace K)} {e : ∀ v, kpLocalTorusPreimage D v}
  {wt : ∀ v, (D.localCocycle v).Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]

local notation "V" => NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation:max "E" v:max => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation:max "q" v:max => projection (D.localCocycle v)

omit [NeZero n] in
/-- Near the identity of a local cover, the entries above the diagonal of `q_v(w g w⁻¹)` lie in a
given neighbourhood of `0`. -/
theorem eventually_projection_conj_entry_mem {v : V} (hπ : IsLocalHomeomorph (q v)) (w : E v)
    {Ω : Set (F v)} (hΩ : Ω ∈ 𝓝 0) :
    ∀ᶠ g in 𝓝 (1 : E v), ∀ i j : Fin r, i < j →
      (q v (w * g * w⁻¹) : Matrix (Fin r) (Fin r) (F v)) i j ∈ Ω := by
  rw [eventually_all]
  intro i
  rw [eventually_all]
  intro j
  by_cases hij : i < j
  · have hc : Continuous fun g : E v => (q v (w * g * w⁻¹) : Matrix (Fin r) (Fin r) (F v)) i j :=
      (Units.continuous_val.comp
        (hπ.continuous.comp ((continuous_const.mul continuous_id).mul continuous_const))).matrix_elem
        i j
    have h0 : (q v (w * 1 * w⁻¹) : Matrix (Fin r) (Fin r) (F v)) i j = 0 := by
      simp [Matrix.one_apply_ne (ne_of_lt hij)]
    have hΩ1 : Ω ∈ 𝓝 ((q v (w * 1 * w⁻¹) : Matrix (Fin r) (Fin r) (F v)) i j) := by
      rw [h0]
      exact hΩ
    have hpre := (hc.continuousAt (x := 1)).preimage_mem_nhds hΩ1
    filter_upwards [hpre] with g hg _ using hg
  · exact Eventually.of_forall fun g h => absurd h hij

/-- **The local data of the separating vector at the places of `S`.** Let the places outside `S`
be tame, `ω'` continuous, and, at the places of `S`, `q_v(w_v)⁻¹ u q_v(w_v)` lower unitriangular
for every upper unitriangular `u` and `q_v(w_v) l q_v(w_v)⁻¹` upper unitriangular for every lower
unitriangular `l`. For neighbourhoods `Ω v` of `0` (`v ∈ S`) there are functions `φ_v`
at the places of `S`: the indicator function of an open subgroup `K'_v` with a cell factorization
at a finite place, and `b_v ∘ q_v` for a continuous bump `b_v ≥ 0` at an infinite place. They are
real, nonnegative and nonzero at `1`; `φ_v(g) ≠ 0` puts the entries above the diagonal of
`q_v(w_v g w_v⁻¹)` into `Ω v`; the cell factors are right invariant under open neighbourhoods of
the identity at the finite places and have smooth slices at the infinite places; and they
separate as in `exists_nhds_separation_restrictedTensor_kpSeparationFactor`. -/
theorem exists_kpSeparationFactor_localData
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hωc : letI := D.adelicTopology; Continuous ω')
    (hS : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces (K := K) n)
    (hw : ∀ v ∈ S, ∀ u ∈ upperUnipotent r (F v),
      (q v (wt v))⁻¹ * u * q v (wt v) ∈ lowerUnipotent r (F v))
    (hw' : ∀ v ∈ S, ∀ l ∈ lowerUnipotent r (F v),
      q v (wt v) * l * (q v (wt v))⁻¹ ∈ upperUnipotent r (F v))
    {Ω : ∀ v, Set (F v)} (hΩ : ∀ v ∈ S, Ω v ∈ 𝓝 0) :
    ∃ φ : ∀ v, E v → ℂ,
      (∀ v ∈ S, ∀ g, (φ v g).im = 0 ∧ 0 ≤ (φ v g).re) ∧ (∀ v ∈ S, φ v 1 ≠ 0) ∧
      (∀ v ∈ S, ∀ g, φ v g ≠ 0 → ∀ i j : Fin r, i < j →
        (q v (wt v * g * (wt v)⁻¹) : Matrix (Fin r) (Fin r) (F v)) i j ∈ Ω v) ∧
      (∀ v' : IsDedekindDomain.HeightOneSpectrum (𝓞 K), (.inl v' : V) ∈ S →
        ∃ N : Set (E (.inl v')), IsOpen N ∧ (1 : E (.inl v')) ∈ N ∧
          ∀ g, ∀ k ∈ N, kpSeparationFactor D hA hH hB ω' S e wt φ (.inl v') (g * k) =
            kpSeparationFactor D hA hH hB ω' S e wt φ (.inl v') g) ∧
      (∀ (w' : NumberField.InfinitePlace K) (g : E (.inr w')),
        ∃ h ∈ ArchimedeanGL.smoothFunctions K r, ∀ᶠ y in 𝓝 (1 : E (.inr w')),
          ∀ x : InfiniteAdelicGL K r,
            q (.inr w') y = Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval w') x →
            kpSeparationFactor D hA hH hB ω' S e wt φ (.inr w') (g * y) = h x) ∧
      (∀ v ∈ S, ∃ Y : Set (E v), IsOpen Y ∧ (1 : E v) ∈ Y ∧
        ∀ l₁ l₂ y : E v, φ v l₁ ≠ 0 → φ v l₂ ≠ 0 → y ∈ Y →
          ∀ s ∈ kpLocalTorusPreimage D v, ∀ u ∈ kpLocalLiftedUnipotent D hA v,
            l₁ * ((wt v)⁻¹ * y * wt v) * l₂⁻¹ = s * u → s ∈ H v) := by
  classical
  have hHl := fun v => IsKPLocalMaximalAbelianFamily.isKPLocalMaximalAbelian D v hH
  have hμc := fun v => continuous_kpSeparationCharacter (hH := hH) (hB := hB) hOpen hπ hωc v (e v)
  have hinS : ∀ w' : NumberField.InfinitePlace K, (.inr w' : V) ∈ S := fun w' =>
    inr_mem_of_tame hS w'
  -- the finite places of `S`
  have hfin : ∀ v' : IsDedekindDomain.HeightOneSpectrum (𝓞 K), (.inl v' : V) ∈ S →
      ∃ K' : Subgroup (E (.inl v')), IsOpen (K' : Set (E (.inl v'))) ∧
        (∀ g ∈ K', ∀ i j : Fin r, i < j →
          (q (.inl v') (wt (.inl v') * g * (wt (.inl v'))⁻¹) :
            Matrix (Fin r) (Fin r) (F (.inl v'))) i j ∈ Ω (.inl v')) ∧
        IsKPCellFactorization (H (.inl v')) (kpLocalLiftedUnipotent D hA (.inl v'))
          (kpLocalConjugateUnipotent D (.inl v') hA (wt (.inl v'))) K' ∧
        (∀ h : H (.inl v'), (h : E (.inl v')) ∈ K' →
          kpSeparationCharacter D hH hB ω' (.inl v') (e (.inl v')) h = 1) ∧
        ∃ Y : Set (E (.inl v')), IsOpen Y ∧ (1 : E (.inl v')) ∈ Y ∧
          ∀ l₁ l₂ y : E (.inl v'), (K' : Set (E (.inl v'))).indicator 1 l₁ ≠ (0 : ℂ) →
            (K' : Set (E (.inl v'))).indicator 1 l₂ ≠ (0 : ℂ) → y ∈ Y →
            ∀ s ∈ kpLocalTorusPreimage D (.inl v'), ∀ u ∈ kpLocalLiftedUnipotent D hA (.inl v'),
              l₁ * ((wt (.inl v'))⁻¹ * y * wt (.inl v')) * l₂⁻¹ = s * u → s ∈ H (.inl v') := by
    intro v' hv
    obtain ⟨K', hK'o, hK'W, hfac, hμK, hsep⟩ := exists_isKPCellFactorization_separation_inl hA v'
      (hπ _) (hHl _) (wt _) (hw' _ hv) (hw _ hv) _ (hμc _)
      (eventually_projection_conj_entry_mem (hπ _) (wt _) (hΩ _ hv))
    exact ⟨K', hK'o, fun g hg => hK'W hg, hfac, hμK, hsep⟩
  choose! K' hK'o hK'W hK'fac hK'μ hK'sep using hfin
  -- the infinite places
  have hinf : ∀ w' : NumberField.InfinitePlace K,
      ∃ bf : Matrix (Fin r) (Fin r) (F (.inr w')) → ℝ, (∀ X, 0 ≤ bf X) ∧ bf 1 = 1 ∧
        (∀ g : E (.inr w'), bf (q (.inr w') g : Matrix (Fin r) (Fin r) (F (.inr w'))) ≠ 0 →
          ∀ i j : Fin r, i < j →
            (q (.inr w') (wt (.inr w') * g * (wt (.inr w'))⁻¹) :
              Matrix (Fin r) (Fin r) (F (.inr w'))) i j ∈ Ω (.inr w')) ∧
        (∀ g : E (.inr w'), ∃ h ∈ ArchimedeanGL.smoothFunctions K r,
          ∀ᶠ y in 𝓝 (1 : E (.inr w')), ∀ x : InfiniteAdelicGL K r,
            q (.inr w') y = Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval w') x →
            kpLocalCellFactor D (.inr w') hA (H (.inr w')) (wt (.inr w')) (e (.inr w'))
              (kpSeparationCharacter D hH hB ω' (.inr w') (e (.inr w')))
              (fun z => (bf (q (.inr w') z : Matrix (Fin r) (Fin r) (F (.inr w'))) : ℂ))
              (g * y) = h x) ∧
        ∃ Y : Set (E (.inr w')), IsOpen Y ∧ (1 : E (.inr w')) ∈ Y ∧
          ∀ l₁ l₂ y : E (.inr w'),
            bf (q (.inr w') l₁ : Matrix (Fin r) (Fin r) (F (.inr w'))) ≠ 0 →
            bf (q (.inr w') l₂ : Matrix (Fin r) (Fin r) (F (.inr w'))) ≠ 0 → y ∈ Y →
            ∀ s ∈ kpLocalTorusPreimage D (.inr w'), ∀ u ∈ kpLocalLiftedUnipotent D hA (.inr w'),
              l₁ * ((wt (.inr w'))⁻¹ * y * wt (.inr w')) * l₂⁻¹ = s * u → s ∈ H (.inr w') := by
    intro w'
    obtain ⟨W₀, hW₀, Y, hYo, hY1, hY⟩ :=
      exists_nhds_separation_inr (r := r) hA w' (hπ _) (hHl _) (wt (.inr w'))
    have hΩ' := eventually_matrix_conj_entry_mem (q (.inr w') (wt (.inr w'))) (hΩ _ (hinS w'))
    obtain ⟨bf, -, hb0, hb1, hbW, hsm⟩ := exists_smooth_kpLocalCellFactor_inr hA w' (hπ _)
      (hHl _) (wt _) (hw' _ (hinS w')) (hw _ (hinS w')) (hμc _) (Filter.inter_mem hW₀ hΩ')
    refine ⟨bf, hb0, hb1, fun g hg i j hij => ?_, fun g => hsm (e (.inr w') : E (.inr w')) g, Y, hYo, hY1,
      fun l₁ l₂ y h₁ h₂ hy => hY l₁ l₂ y (hbW _ h₁).1 (hbW _ h₂).1 hy⟩
    have h := (hbW _ hg).2 i j hij
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul]
    exact h
  choose bf hb0 hb1 hbsupp hbsm hbsep using hinf
  -- the functions `φ_v`
  obtain ⟨φ, hφl, hφr⟩ : ∃ φ : ∀ v, E v → ℂ,
      (∀ v' : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        φ (.inl v') = (K' v' : Set (E (.inl v'))).indicator 1) ∧
      ∀ w' : NumberField.InfinitePlace K, φ (.inr w') =
        fun z => (bf w' (q (.inr w') z : Matrix (Fin r) (Fin r) (F (.inr w'))) : ℂ) :=
    ⟨fun v => match v with
      | .inl v' => (K' v' : Set (E (.inl v'))).indicator 1
      | .inr w' => fun z => (bf w' (q (.inr w') z : Matrix (Fin r) (Fin r) (F (.inr w'))) : ℂ),
      fun _ => rfl, fun _ => rfl⟩
  refine ⟨φ, fun v hv g => ?_, fun v hv => ?_, fun v hv g hg => ?_, fun v' hv => ?_,
    fun w' g => ?_, fun v hv => ?_⟩
  · rcases v with v' | w'
    · rw [hφl]
      by_cases hg : g ∈ K' v'
      · simp [Set.indicator_of_mem (show g ∈ (K' v' : Set (E (.inl v'))) from hg)]
      · simp [Set.indicator_of_notMem (show g ∉ (K' v' : Set (E (.inl v'))) from hg)]
    · rw [hφr]
      simp [hb0 w']
  · rcases v with v' | w'
    · rw [hφl, Set.indicator_of_mem (show (1 : E (.inl v')) ∈ (K' v' : Set (E (.inl v'))) from
        (K' v').one_mem)]
      exact one_ne_zero
    · rw [hφr]
      simp [hb1 w']
  · rcases v with v' | w'
    · rw [hφl] at hg
      have hgK : g ∈ K' v' := by
        by_contra h
        exact hg (Set.indicator_of_notMem (show g ∉ (K' v' : Set (E (.inl v'))) from h) _)
      exact hK'W v' hv g hgK
    · rw [hφr] at hg
      exact hbsupp w' g fun h => hg (by simp only [h, Complex.ofReal_zero])
  · exact exists_isOpen_kpSeparationFactor_mul_eq hw hv (hK'o v' hv) (hK'fac v' hv) (hK'μ v' hv)
      (hφl v')
  · obtain ⟨h, hh, hev⟩ := hbsm w' g
    refine ⟨h, hh, ?_⟩
    filter_upwards [hev] with y hy x hx
    rw [kpSeparationFactor_of_mem (hinS w'), hφr]
    exact hy x hx
  · rcases v with v' | w'
    · obtain ⟨Y, hYo, hY1, hY⟩ := hK'sep v' hv
      refine ⟨Y, hYo, hY1, fun l₁ l₂ y h₁ h₂ hy => ?_⟩
      rw [hφl] at h₁ h₂
      exact hY l₁ l₂ y h₁ h₂ hy
    · obtain ⟨Y, hYo, hY1, hY⟩ := hbsep w'
      refine ⟨Y, hYo, hY1, fun l₁ l₂ y h₁ h₂ hy => ?_⟩
      rw [hφr] at h₁ h₂
      exact hY l₁ l₂ y (fun h => h₁ (by simp only [h, Complex.ofReal_zero])) (fun h => h₂ (by simp only [h, Complex.ofReal_zero])) hy

end LocalData

section Assembly

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {r : ℕ} {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))

omit [CompactSpace (AdeleQuotient K)] in
/-- **The separation of the cosets by the Jacquet integrals over `G̃_𝔸(S)`, for a general
restricted product cover.** If `H̃_{n,𝔸} Z̃_𝔸` commutes with the preimage `H̃_𝔸` of the diagonal
torus and `μ` is an additive Haar measure, then `KPPlaceSetWhittakerSeparationProperties` holds.
The set `S₀` consists of the places of a box in `𝔸_K` on which `ψ(-y)` is close to `1`, the
places that are not tame or at which a local character `λ_v` is nontrivial on `L_v ∩ H v`, the
places at which `L_v` is not open or `L_v ∩ H̃_v ⊄ H v`, and the places at which the component of
`σ(P_{w₀})` is not in `L_v`. For `η = D.coverMap a`, the section `f` is the restricted tensor
product of the factors `kpSeparationFactor` with `e_v = a_v`, `w_v` the components of `σ(P_{w₀})`
and the functions `φ_v` of `exists_kpSeparationFactor_localData`, and `f₀` is its sum over the
rational torus. -/
theorem kpPlaceSetWhittakerSeparationProperties_of_commute
    (hcent : ∀ m ∈ kpPowerCenterPreimage D c, ∀ x ∈ kpAdelicTorusPreimage D, m * x = x * m)
    (hμ : letI : MeasurableSpace (Adeles K) := borel _; μ.IsAddHaarMeasure) :
    KPPlaceSetWhittakerSeparationProperties D c hOpen hπ hA σ hσ ε μ := by
  classical
  intro ω hω H hH hc hB ω' hω' ψ hψc hψK hψ1
  let := D.adelicTopology
  have hωε : ∀ (x : A) (h : kpAdelicLocalProduct D H),
      (h : D.cocycle.Extension) = inl D.cocycle x → ω' h = ε x := by
    intro x h hx
    have hm : inl D.cocycle x ∈ kpPowerCenterPreimage D c := inl_mem_kpPowerCenterPreimage D c x
    rw [show h = ⟨inl D.cocycle x, hc hm⟩ from Subtype.ext hx, hω'.2.1 ⟨_, hm⟩, hω.2.1 x]
  -- a box in `𝔸_K` on which `ψ(-y)` is close to `1`
  have : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
  obtain ⟨C₀, hC₀, hC₀n⟩ := exists_compact_mem_nhds (0 : Adeles K)
  set δ : ℝ := 1 / (2 * ((r : ℝ) * r + 1)) with hδdef
  have hδpos : 0 < δ := by positivity
  have hδ : (r : ℝ) * r * δ ≤ 1 / 2 := by
    have h0 : (0 : ℝ) < 2 * ((r : ℝ) * r + 1) := by positivity
    rw [hδdef, mul_one_div, div_le_div_iff₀ h0 (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hψn : {y : Adeles K | ‖((ψ (-y) : Circle) : ℂ) - 1‖ < δ} ∈ 𝓝 (0 : Adeles K) := by
    have hcont : Continuous fun y : Adeles K => ‖((ψ (-y) : Circle) : ℂ) - 1‖ :=
      ((continuous_subtype_val.comp (hψc.comp continuous_neg)).sub continuous_const).norm
    have h0 : ‖((ψ (-0) : Circle) : ℂ) - 1‖ < δ := by simp [hδpos]
    exact (hcont.continuousAt (x := 0)).preimage_mem_nhds (IsOpen.mem_nhds isOpen_Iio h0)
  obtain ⟨Tψ, U, hU, hbox⟩ := exists_finset_kpAdeleEval_box_subset (Filter.inter_mem hC₀n hψn)
  -- the components of `σ(P_{w₀})`
  obtain ⟨b, hσb⟩ := D.coverMap_surjective (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))
  have hqb := projection_eq_permGL_revPerm σ hσ hσb.symm
  -- the places at which the local data are not spherical
  have hT : kpAdelicLocalProduct D H ≤ kpAdelicTorusPreimage D :=
    kpAdelicLocalProduct_le_kpAdelicTorusPreimage D H hH.1
  obtain ⟨Tχ, hTχt, hTχ⟩ := exists_finset_kpLocalSphericalCharacter_eq_one D H hB ω' hT hω'.1
  have hf1 : {v | ¬ IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}.Finite :=
    eventually_cofinite.mp hOpen
  have hf2 : {v | ¬ (D.liftedLevel v ⊓ kpLocalTorusPreimage D v ≤ H v)}.Finite :=
    eventually_cofinite.mp hH.2.2.2
  have hf3 : {v | b v ∉ D.liftedLevel v}.Finite := b.eventually
  refine ⟨Tψ ∪ Tχ ∪ hf1.toFinset ∪ hf2.toFinset ∪ hf3.toFinset, fun S hS η hη => ?_⟩
  have hTψS : Tψ ⊆ S := fun v hv => hS (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ hv))))
  have hS' : ∀ v ∉ S, v ∉ Tχ ∧ IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension) ∧
      D.liftedLevel v ⊓ kpLocalTorusPreimage D v ≤ H v ∧ b v ∈ D.liftedLevel v := by
    intro v hv
    have h : v ∉ Tψ ∪ Tχ ∪ hf1.toFinset ∪ hf2.toFinset ∪ hf3.toFinset := fun h => hv (hS h)
    simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or,
      not_not] at h
    exact ⟨h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  have hSt : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces (K := K) n := fun v hv =>
    hTχt v (hS' v hv).1
  have hLo : ∀ v ∉ S, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension) :=
    fun v hv => (hS' v hv).2.1
  have hlam : ∀ v ∉ S, ∀ m : H v, (m : (D.localCocycle v).Extension) ∈ D.liftedLevel v →
      kpLocalSphericalCharacter D H hB ω' v m = 1 := fun v hv => hTχ v (hS' v hv).1
  have hLH : ∀ v ∉ S, ∀ z ∈ kpLocalTorusPreimage D v, z ∈ D.liftedLevel v → z ∈ H v :=
    fun v hv z hz hzL => (hS' v hv).2.2.1 ⟨hzL, hz⟩
  have hbL : ∀ v ∉ S, b v ∈ D.liftedLevel v := fun v hv => (hS' v hv).2.2.2
  -- the element `η`
  obtain ⟨a, haL, rfl⟩ := (mem_kpPlaceSetCover_iff D S η).mp hη.2
  have ha := (coverMap_mem_kpAdelicTorusPreimage_iff D a).mp hη.1
  let e : ∀ v, kpLocalTorusPreimage D v := fun v => ⟨a v, ha v⟩
  let wt : ∀ v, (D.localCocycle v).Extension := fun v => b v
  have hw : ∀ v ∈ S, ∀ u ∈ upperUnipotent r (KTheory.placeCompletion K v),
      (projection (D.localCocycle v) (wt v))⁻¹ * u * projection (D.localCocycle v) (wt v) ∈
        lowerUnipotent r (KTheory.placeCompletion K v) := by
    intro v _ u hu
    rw [show projection (D.localCocycle v) (wt v) = _ from hqb v]
    exact permGL_revPerm_conj_mem_lowerUnipotent hu
  have hw' : ∀ v ∈ S, ∀ l ∈ lowerUnipotent r (KTheory.placeCompletion K v),
      projection (D.localCocycle v) (wt v) * l * (projection (D.localCocycle v) (wt v))⁻¹ ∈
        upperUnipotent r (KTheory.placeCompletion K v) := by
    intro v _ l hl
    rw [show projection (D.localCocycle v) (wt v) = _ from hqb v]
    exact permGL_revPerm_conj_mem_upperUnipotent hl
  -- the local data at the places of `S`
  let Ω : ∀ v, Set (KTheory.placeCompletion K v) := fun v =>
    U v ∩ (kpNumberFieldIntegralRings (K := K) v : Set (KTheory.placeCompletion K v))
  have hΩ0 : ∀ v ∈ S, Ω v ∈ 𝓝 0 := fun v _ => Filter.inter_mem (hU v)
    ((isOpen_kpNumberFieldIntegralRings v).mem_nhds (kpNumberFieldIntegralRings v).zero_mem)
  obtain ⟨φ, hφreal, hφ1, hφsupp, hlev, hslice, hsepS⟩ :=
    exists_kpSeparationFactor_localData (hA := hA) (hH := hH) (hB := hB) (e := e) hπ hOpen hω'.1
      hSt hw hw' hΩ0
  have hf := restrictedTensor_kpSeparationFactor_mem_borelInducedFunctions hOpen hπ σ hσ hSt hLo
    hlam hw hωε hω'.1 hlev hslice
  have hF := isGenuineLocalFactors_kpSeparationFactor (hA := hA) (hH := hH) (e := e) (φ := φ)
    hSt hlam hw hωε
  obtain ⟨W, hW, hWsep⟩ := exists_nhds_separation_restrictedTensor_kpSeparationFactor hOpen hSt
    hLo hlam hLH hw hωε hsepS
  have hf₀ := kpRationalTorusSum_mem_kpEisensteinSections (c := c) hσ hB hOpen hπ hA ω hc hω'
    (fun m hm t => hcent m hm _ (rational_diagonal_mem_kpAdelicTorusPreimage D σ hσ t)) hf
    ⟨W, hW, fun t g y hy h1 h2 =>
      hWsep _ g y (rational_diagonal_mem_kpAdelicTorusPreimage D σ hσ t) hy h1 h2⟩
  refine ⟨_, hf₀, _, hf, fun g => rfl,
    isKPSphericalPureTensorOutside_restrictedTensor_kpSeparationFactor hSt hlam hw hωε, ?_,
    fun η' hη' hne ν => kpPlaceSetWhittakerIntegral_flatBorelFamily_kpSeparationFactor_eq_zero
      hOpen hπ σ hσ μ ψ hF hw hLH (fun v => rfl) haL (fun v _ => rfl) hσb.symm hη' hne ν⟩
  refine kpPlaceSetWhittakerIntegral_kpSeparationFactor_ne_zero hOpen hπ σ hσ μ hμ ψ hψc hF hSt
    hLo hlam hw hf.1 (fun v => rfl) haL (fun v _ => rfl) hbL hσb.symm hφreal hφ1 hφsupp hC₀
    hδpos.le hδ fun y h1 h2 => ?_
  have hy := hbox y (fun v hv => (h1 v (hTψS hv)).1) fun v hv => by
    by_cases hvS : v ∈ S
    · exact (h1 v hvS).2
    · exact h2 v hvS
  exact ⟨hy.1, le_of_lt hy.2⟩

end Assembly

/-- **The separation of the cosets `H̃_{*,𝔸}(S) η` by the Jacquet integrals over `G̃_𝔸(S)`**
(Lemma I.3.1 of Kazhdan and Patterson, p. 74, at the places of `S`), on the number field cover
built from the Hilbert symbol. On this cover `H̃_{n,𝔸} Z̃_𝔸` is central in `H̃_𝔸`, by the
commutator formula for diagonal lifts in terms of the idelic Hilbert pairing, and the additive
Haar hypothesis on `μ` is the first component of `IsCovolumeOneAdeleHaar`;
`kpPlaceSetWhittakerSeparationProperties_of_commute` applies. -/
theorem kpPlaceSetWhittakerSeparation : KPPlaceSetWhittakerSeparationStatement.{u} := by
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε μ _ hμ
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  have hskew (a b : _root_.IdeleGroup K) :
      (ideleHilbertPairing hζ)⁻¹ b a = ((ideleHilbertPairing hζ)⁻¹ a b)⁻¹ := by
    simp only [MonoidHom.inv_apply, ideleHilbertPairing_swap hζ a b]
  have hexponent (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity _ _).mp a.property)
  refine kpPlaceSetWhittakerSeparationProperties_of_commute D c hOpen hπ _ _ _ ε μ
    (fun m hm x hx => ?_) hμ.1
  refine kpPowerCenterPreimage_central D c (ideleHilbertPairing hζ)⁻¹ hskew hexponent ?_ hm hx
  intro x y t w hx hy
  exact kpIdelicDiagonal_commute_iff hζ c D hc ρ s
    (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ) (ideleHilbertPairing hζ)⁻¹
    (Or.inr ⟨rfl, rfl⟩) (fun _ => rfl) hcoeff hx hy

end Langlands.KazhdanPatterson
