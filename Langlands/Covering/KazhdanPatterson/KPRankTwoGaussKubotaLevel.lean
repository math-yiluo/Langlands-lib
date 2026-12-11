import Langlands.Covering.KazhdanPatterson.CoverPrincipalLevel
import Langlands.Covering.KazhdanPatterson.KPLocalSplitDataOfTopology
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussCoordinateSplitting
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussLocalIdeal
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerGaussExpansionStatement
import Langlands.Covering.KazhdanPatterson.KPSimpleResidueLifts
import Langlands.Group.GL.MirabolicTailConullProof

/-! # Kubota splittings for the rank-two Gauss sum series -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter IsDedekindDomain KTheory Langlands.Global WeilHilbertSymbol
open GeneralLinear (transvectionUnit permutation)
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped NumberField _root_.Topology

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

section Local

variable {F : Type*} [Field F]

private theorem transvection_mem_principalCongruence (O : Subring F) (I : Ideal O)
    {i j : Fin 2} (hij : i ≠ j) (x : O) (hx : x ∈ I) :
    transvectionUnit i j hij (x : F) ∈ Conductor.principalCongruenceSubgroup O 1 I := by
  have h (z : O) (hz : z ∈ I) (r s : Fin 2) :
      ∃ a : O, a ∈ I ∧ (a : F) = Matrix.transvection i j (z : F) r s -
        (1 : Matrix (Fin 2) (Fin 2) F) r s := by
    rw [Matrix.transvection, Matrix.add_apply, add_sub_cancel_left, Matrix.single_apply]
    split
    · exact ⟨z, hz, rfl⟩
    · exact ⟨0, I.zero_mem, rfl⟩
  exact (Conductor.mem_principalCongruenceSubgroup_iff O 1 I _).mpr
    ⟨h x hx, h (-x) (I.neg_mem hx)⟩

private theorem coordinateDiagonal_mem_principalCongruence (O : Subring F) (I : Ideal O)
    (i : Fin 2) (a : Fˣ) (x : O) (hx : x ∈ I) (ha : (a : F) = 1 + x)
    (haInv : (↑(a⁻¹) : F) ∈ O) :
    kpCoordinateDiagonal i a ∈ Conductor.principalCongruenceSubgroup O 1 I := by
  have h (t : Fˣ) (z : O) (hz : z ∈ I) (ht : (t : F) - 1 = z) (r s : Fin 2) :
      ∃ b : O, b ∈ I ∧ (b : F) = kpCoordinateDiagonal i t r s -
        (1 : Matrix (Fin 2) (Fin 2) F) r s := by
    rw [kpCoordinateDiagonal_apply]
    change ∃ b : O, b ∈ I ∧ (b : F) =
      (GroupScheme.GeneralLinear.diagonalMatrixUnits F (Pi.mulSingle i t)).val r s - _
    rw [GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
    by_cases hrs : r = s
    · subst s
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      by_cases hri : r = i
      · subst r
        exact ⟨z, hz, by simpa only [Pi.mulSingle_eq_same] using ht.symm⟩
      · exact ⟨0, I.zero_mem, by simp [Pi.mulSingle_eq_of_ne hri]⟩
    · exact ⟨0, I.zero_mem, by simp [Matrix.diagonal_apply_ne _ hrs, Matrix.one_apply_ne hrs]⟩
  let inverse : O := ⟨(↑(a⁻¹) : F), haInv⟩
  have hInv : (↑(a⁻¹) : F) - 1 = ((-(inverse * x) : O) : F) := by
    change (↑(a⁻¹) : F) - 1 = -((↑(a⁻¹) : F) * (x : F))
    have hmul : (↑(a⁻¹) : F) * (a : F) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc
      (↑(a⁻¹) : F) - 1 = (↑(a⁻¹) : F) * (1 - (a : F)) := by rw [mul_sub, mul_one, hmul]
      _ = _ := by rw [ha]; ring
  refine (Conductor.mem_principalCongruenceSubgroup_iff O 1 I _).mpr
    ⟨h a x hx (by rw [ha]; ring), ?_⟩
  rw [← map_inv]
  exact h a⁻¹ _ (I.neg_mem (I.mul_mem_left inverse hx)) hInv

private theorem eventually_split_transvection [TopologicalSpace F] [IsTopologicalRing F]
    {A : Type*} [CommGroup A] {n : ℕ} (hn : (n : F) ≠ 0)
    (σ : CentralTwoCocycle (GeneralLinear 2 F) A) (hA : ∀ a : A, a ^ n = 1)
    (D : LocalSplitData (projection σ)) {i j : Fin 2} (hij : i ≠ j)
    (u : Multiplicative F →* σ.Extension)
    (hu : ∀ x : F, projection σ (u (Multiplicative.ofAdd x)) = transvectionUnit i j hij x) :
    ∀ᶠ x in 𝓝 (0 : F), ∀ hb : transvectionUnit i j hij x ∈ D.base,
      D.lift ⟨transvectionUnit i j hij x, hb⟩ = u (Multiplicative.ofAdd x) := by
  have htend : Tendsto (fun x : F => transvectionUnit i j hij (x / (n : F))) (𝓝 0) (𝓝 1) :=
    ((GeneralLinear.continuous_transvectionUnit i j hij).comp
      (continuous_id.div_const (n : F))).tendsto' 0 1 (by simp)
  have hbase := htend (D.base.isOpen.mem_nhds D.base.one_mem)
  filter_upwards [hbase] with x hx hb
  let g : D.base := ⟨transvectionUnit i j hij (x / (n : F)), hx⟩
  have hpow : Multiplicative.ofAdd (x / (n : F)) ^ n = Multiplicative.ofAdd x := by
    change (n • (x / (n : F)) : F) = x
    exact (nsmul_eq_mul n (x / (n : F))).trans (mul_div_cancel₀ x hn)
  have hg : g ^ n = ⟨transvectionUnit i j hij x, hb⟩ := by
    apply Subtype.ext
    change (transvectionUnit i j hij (x / (n : F))) ^ n = _
    rw [← hu, ← map_pow, ← map_pow, hpow, hu]
  have heq : D.lift g ^ n = u (Multiplicative.ofAdd (x / (n : F))) ^ n := by
    rw [pow_eq_kpNthPowerLift σ hA (D.lift g), pow_eq_kpNthPowerLift σ hA (u _),
      D.projects, hu]
  rw [← hg, map_pow, heq, ← map_pow, hpow]

end Local

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty}

set_option quotPrecheck false in
local notation "F[" v "]" => (NumberField.HeightOneSpectrum.adicAbv K v).Completion
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "R[" S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

private abbrev placeIntegers (v : FinitePlace K) : Subring (F[v]) := O (.inl v)

local notation "O[" v "]" => placeIntegers v

namespace KPRankTwoAdelicCoverData

variable (C : KPRankTwoAdelicCoverData hζ)

private theorem exists_finitePlaceOpenSplitting (v : FinitePlace K) :
    ∃ D : LocalSplitData (projection (C.datum.localCocycle (.inl v))),
      D.topology = C.localTopology (.inl v) := by
  let σ : CentralTwoCocycle (GeneralLinear 2 (F[v])) (rootsOfUnity n K) :=
    C.datum.localCocycle (.inl v)
  have hNA : NonarchimedeanGroup (GeneralLinear 2 (F[v])) :=
    LocalFieldTopology.generalLinear_nonarchimedean _ 2
  exact @LocalSplitData.exists_topology_eq _ _ _ _ _ hNA (projection σ)
    (C.localTopology (.inl v)) (C.localTopologicalGroup (.inl v))
    (C.isLocalHomeomorph_projection (.inl v))

/-- An open subgroup splitting at a finite place of the rank-two adelic cover. -/
def finitePlaceOpenSplitting (v : FinitePlace K) :
    LocalSplitData (projection (C.datum.localCocycle (.inl v))) :=
  (C.exists_finitePlaceOpenSplitting v).choose

theorem finitePlaceOpenSplitting_topology (v : FinitePlace K) :
    (C.finitePlaceOpenSplitting v).topology = C.localTopology (.inl v) :=
  (C.exists_finitePlaceOpenSplitting v).choose_spec

private theorem natCast_ne_zero_at_finitePlace (v : FinitePlace K) : (n : F[v]) ≠ 0 := by
  rw [← map_natCast (algebraMap K (F[v]))]
  exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (NeZero.ne n))

private theorem eventually_units_for_coordinate_splitting (v : FinitePlace K)
    (D : LocalSplitData (projection (C.datum.localCocycle (.inl v)))) :
    ∀ᶠ x in 𝓝 (0 : F[v]), ∃ a : (F[v])ˣ,
      (a : F[v]) = 1 + x ∧ (↑(a⁻¹) : F[v]) ∈ O (.inl v) ∧
      (∃ b : (F[v])ˣ, b ^ n = a) ∧
      ∀ i : Fin 2, ∃ hb : kpCoordinateDiagonal i a ∈ D.base,
        D.lift ⟨kpCoordinateDiagonal i a, hb⟩ = C.coordinateDiagonalLift (.inl v) i a := by
  let σ := C.datum.localCocycle (.inl v)
  have hn := natCast_ne_zero_at_finitePlace (n := n) v
  have he := powerMapOpenAtOne_units (F := F[v]) (R := F[v]) n hn
  have hroot : ∀ᶠ a : (F[v])ˣ in 𝓝 1, ∃ b : (F[v])ˣ, b ^ n = a := by
    rw [← he]
    exact Filter.eventually_map.mpr (Filter.Eventually.of_forall fun b => ⟨b, rfl⟩)
  have hInv : ∀ᶠ a : (F[v])ˣ in 𝓝 1, (↑(a⁻¹) : F[v]) ∈ O (.inl v) := by
    have ht := (Units.continuous_val.comp continuous_inv).tendsto' (1 : (F[v])ˣ) (1 : F[v])
      (by simp)
    exact ht ((isOpen_kpNumberFieldIntegralRings (.inl v)).mem_nhds (O (.inl v)).one_mem)
  have hlift (i : Fin 2) := D.eventually_lift_eq_of_powerMapOpenAtOne he
    σ.ker_projection_le_center (σ.ker_projection_pow n (fun z => Subtype.ext z.property))
    (kpCoordinateDiagonal i) (continuous_kpCoordinateDiagonal i)
    (C.coordinateDiagonalLift (.inl v) i) (C.projection_coordinateDiagonalLift (.inl v) i)
  let good : Set (F[v])ˣ := {a | (↑(a⁻¹) : F[v]) ∈ O (.inl v) ∧
    (∃ b : (F[v])ˣ, b ^ n = a) ∧
    ∀ i : Fin 2, ∃ hb : kpCoordinateDiagonal i a ∈ D.base,
      D.lift ⟨kpCoordinateDiagonal i a, hb⟩ = C.coordinateDiagonalLift (.inl v) i a}
  have hgood : good ∈ 𝓝 (1 : (F[v])ˣ) := hInv.and (hroot.and (eventually_all.mpr hlift))
  have himg : Units.val '' good ∈ 𝓝 (1 : F[v]) := by
    rw [← Units.val_one, ← Units.isOpenEmbedding_val.map_nhds_eq]
    exact image_mem_map hgood
  have hshift : Tendsto (fun x : F[v] => 1 + x) (𝓝 0) (𝓝 1) :=
    (continuous_const.add continuous_id).tendsto' 0 1 (add_zero 1)
  filter_upwards [hshift himg] with x hx
  obtain ⟨a, ha, heq⟩ := hx
  exact ⟨a, heq, ha⟩

private theorem exists_localKubotaSplitting (v : FinitePlace K)
    (u : Multiplicative (F[v]) →* (C.datum.localCocycle (.inl v)).Extension)
    (w : (C.datum.localCocycle (.inl v)).Extension)
    (hu : ∀ x : F[v], projection (C.datum.localCocycle (.inl v)) (u (Multiplicative.ofAdd x)) =
      transvectionUnit 0 1 (by decide) x)
    (hw : projection (C.datum.localCocycle (.inl v)) w = permutation 2 (F[v]) Fin.revPerm) :
    ∃ m : ℕ, ∀ b ≥ m,
      ∃ split : kpRankTwoWhittakerPrincipalCongruence v (kpRankTwoGaussLocalIdeal v b) →*
          (C.datum.localCocycle (.inl v)).Extension,
        (∀ g, projection (C.datum.localCocycle (.inl v)) (split g) = g.val) ∧
        (∀ x : O[v], x ∈ kpRankTwoGaussLocalIdeal v b →
          u (Multiplicative.ofAdd (x : F[v])) ∈ split.range ∧
            w * u (Multiplicative.ofAdd (x : F[v])) * w⁻¹ ∈ split.range) ∧
        (∀ x : O[v], x ∈ kpRankTwoGaussLocalIdeal v b →
          ∃ a : F[v], a ^ n = 1 + (x : F[v])) ∧
        ∀ (i : Fin 2) (a : (F[v])ˣ) (x : O[v]), x ∈ kpRankTwoGaussLocalIdeal v b →
          (a : F[v]) ^ n = 1 + (x : F[v]) →
          ∀ g, projection (C.datum.localCocycle (.inl v)) g = kpCoordinateDiagonal i a →
            g ^ n ∈ split.range := by
  let σ : CentralTwoCocycle (GeneralLinear 2 (F[v])) (rootsOfUnity n K) :=
    C.datum.localCocycle (.inl v)
  let D : LocalSplitData (projection σ) := C.finitePlaceOpenSplitting v
  have hn := natCast_ne_zero_at_finitePlace (n := n) v
  have hA (a : rootsOfUnity n K) : a ^ n = 1 := Subtype.ext a.property
  let wLocal : σ.Extension := w
  let uLocal : Multiplicative (F[v]) →* σ.Extension := u
  let lower := (MulAut.conj wLocal).toMonoidHom.comp uLocal
  have hl (x : F[v]) : projection σ (lower (Multiplicative.ofAdd x)) =
      transvectionUnit 1 0 (by decide) x := by
    change projection σ (wLocal * uLocal (Multiplicative.ofAdd x) * wLocal⁻¹) = _
    rw [map_mul, map_mul, map_inv]
    exact congrArg₂ (fun p t : GeneralLinear 2 (F[v]) => p * t * p⁻¹) hw (hu x) |>.trans
      (permutation_conj_transvectionUnit Fin.revPerm (by decide : (0 : Fin 2) ≠ 1) x)
  have hsmall := (eventually_split_transvection hn σ hA D (by decide : (0 : Fin 2) ≠ 1) u hu).and
    ((eventually_split_transvection hn σ hA D (by decide : (1 : Fin 2) ≠ 0) lower hl).and
      (C.eventually_units_for_coordinate_splitting v D))
  obtain ⟨a, ha⟩ := eventually_kpRankTwoGaussLocalIdeal_subset v hsmall
  obtain ⟨d, hd⟩ := eventually_kpRankTwoGaussPrincipalCongruence_subset v
    (D.base.isOpen.mem_nhds D.base.one_mem)
  refine ⟨max a d, fun b hb => ?_⟩
  let I := kpRankTwoGaussLocalIdeal v b
  let G := kpRankTwoWhittakerPrincipalCongruence v I
  have hbase : G ≤ D.base.toSubgroup := hd b ((le_max_right _ _).trans hb)
  let incl : G →* D.base := G.subtype.codRestrict D.base.toSubgroup (fun g => hbase g.property)
  have hnear (x : O[v]) (hx : x ∈ I) := ha b ((le_max_left _ _).trans hb) x hx
  refine ⟨D.lift.comp incl, fun g => D.projects (incl g), ?_, ?_, ?_⟩
  · intro x hx
    have hUpper := transvection_mem_principalCongruence _ I (by decide : (0 : Fin 2) ≠ 1) x hx
    have hLower := transvection_mem_principalCongruence _ I (by decide : (1 : Fin 2) ≠ 0) x hx
    exact ⟨⟨⟨_, hUpper⟩, (hnear x hx).1 (hbase hUpper)⟩,
      ⟨⟨_, hLower⟩, (hnear x hx).2.1 (hbase hLower)⟩⟩
  · intro x hx
    obtain ⟨t, ht, _, ⟨a, rfl⟩, _⟩ := (hnear x hx).2.2
    exact ⟨a, (Units.val_pow_eq_pow_val a n).symm.trans ht⟩
  · intro i a x hx hax g hg
    obtain ⟨t, ht, htInv, _, hdiag⟩ := (hnear x hx).2.2
    have hat : a ^ n = t := Units.ext ((Units.val_pow_eq_pow_val a n).trans (hax.trans ht.symm))
    have hmem := coordinateDiagonal_mem_principalCongruence _ I i t x hx ht htInv
    obtain ⟨_, heq⟩ := hdiag i
    refine ⟨⟨_, hmem⟩, ?_⟩
    exact heq.trans ((congrArg (fun z : (F[v])ˣ => C.coordinateDiagonalLift (.inl v) i z)
      hat.symm).trans (C.pow_eq_coordinateDiagonalLift (.inl v) i a g hg).symm)

/-- Every sufficiently deep collection of local levels can be refined to Kubota levels at the
    places in `S`, with the specified Gauss argument. -/
theorem exists_kpRankTwoGaussKubotaLevel {S : Finset (FinitePlace K)}
    (htame : ∀ v : FinitePlace K, v ∉ S → Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    {ψ : AddChar (Adeles K) Circle} (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (X : R[S])
    (u : ∀ v : FinitePlace K, Multiplicative (placeCompletion K (.inl v)) →*
      (C.datum.localCocycle (.inl v)).Extension)
    (w : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension)
    (hu : ∀ (v : FinitePlace K) (x : placeCompletion K (.inl v)),
      projection (C.datum.localCocycle (.inl v)) (u v (Multiplicative.ofAdd x)) =
        transvectionUnit 0 1 (by decide) x)
    (hw : ∀ v : FinitePlace K, projection (C.datum.localCocycle (.inl v)) (w v) =
      permutation 2 (placeCompletion K (.inl v)) Fin.revPerm)
    (m : FinitePlace K → ℕ) :
    ∃ e : FinitePlace K → ℕ, (∀ v, m v ≤ e v ∧ 0 < e v) ∧
      IsKPRankTwoGaussArgument ψ (kpRankTwoGaussLevelIdeal S e) (X : K) ∧
      ∃ L : KPRankTwoWhittakerLevels C.datum S,
        (∀ v, L.idealAt v = kpRankTwoGaussLocalIdeal v.val (e v.val)) ∧
        (∀ (v : {v : FinitePlace K // v ∈ S}) (x : O (.inl v.val)), x ∈ L.idealAt v →
          ∃ a : placeCompletion K (.inl v.val), a ^ n = 1 + (x : placeCompletion K (.inl v.val))) ∧
        IsKPRankTwoKubotaLevel C.datum L u w := by
  choose d hd using fun v => C.exists_localKubotaSplitting v (u v) (w v) (hu v) (hw v)
  obtain ⟨e, he, hX⟩ := exists_kpRankTwoGaussLevelIdeal_argument hψ X (fun v => max (m v) (d v))
  have hex (v : {v : FinitePlace K // v ∈ S}) :=
    hd v.val (e v.val) ((le_max_right _ _).trans (he v.val).1)
  choose split hsplit using hex
  let L : KPRankTwoWhittakerLevels C.datum S :=
    ⟨htame, fun v => kpRankTwoGaussLocalIdeal v.val (e v.val), split, fun v => (hsplit v).1⟩
  refine ⟨e, fun v => ⟨(le_max_left _ _).trans (he v).1, (he v).2⟩, hX, L,
    fun _ => rfl, fun v => (hsplit v).2.2.1, fun v => ⟨(hsplit v).2.1, ?_⟩⟩
  intro α β x y hx hy hα hβ m₁ m₂ hm₁ hm₂
  exact (split v).range.mul_mem
    ((hsplit v).2.2.2 0 α x hx hα m₁ (hm₁.trans (kpCoordinateDiagonal_apply 0 α).symm))
    ((hsplit v).2.2.2 1 β y hy hβ m₂ (hm₂.trans (kpCoordinateDiagonal_apply 1 β).symm))

end KPRankTwoAdelicCoverData

end Langlands.KazhdanPatterson
