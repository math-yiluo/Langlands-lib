import Langlands.Covering.KazhdanPatterson.KPTorusTameCentralizer
import Langlands.Covering.BrylinskiDeligne.ArchimedeanCoverPowers
import Langlands.GaloisCohomology.Local.Arithmetic.Powers
import Langlands.Group.GL.LocalFieldTopology
import Langlands.Global.IntegralFiniteAdeles

/-!
# Local topology of the covered diagonal torus

For positive degree, the local power-center preimage has finite index in the
covered torus. If the local extension is a topological group and its
projection is a local homeomorphism, that preimage is open. The
nonarchimedean topology of the finite-place base then gives an open subgroup
basis at the identity in the cover. At a tame finite place with an open lifted
level and a locally homeomorphic projection, the diagonal part of the lifted
level is compact.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.Topology NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity
open GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)
open NormalizedTwoCocycle.Extension (projection)
open scoped Pointwise Topology

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u w

section Diagonal

variable (R : Type u) [CommRing R] (r : ℕ)

/-- Diagonal tuples are coordinates on the range of the diagonal embedding. -/
def kpDiagonalTorusEquiv : (Fin r → Rˣ) ≃* (diagonalMatrixUnits (n := Fin r) R).range :=
  MulEquiv.ofBijective ((diagonalMatrixUnits (n := Fin r) R).codRestrict
    (diagonalMatrixUnits (n := Fin r) R).range (fun a => ⟨a, rfl⟩)) (by
    constructor
    · intro a b hab
      funext i
      apply Units.ext
      have h : diagonalMatrixUnits R a = diagonalMatrixUnits R b := congrArg Subtype.val hab
      simpa only [diagonalMatrixUnits_val, Matrix.diagonal_apply_eq] using
        congrArg (fun g : GeneralLinear r R => g.val i i) h
    · rintro ⟨g, ⟨a, rfl⟩⟩
      exact ⟨a, rfl⟩)

variable [TopologicalSpace R] [IsTopologicalRing R]

/-- Extracting the diagonal unit in each coordinate is continuous. -/
theorem continuous_kpDiagonalTorusEquiv_symm :
    Continuous (kpDiagonalTorusEquiv R r).symm := by
  let e := kpDiagonalTorusEquiv R r
  let T := (diagonalMatrixUnits (n := Fin r) R).range
  have hval (g : T) (i : Fin r) : (e.symm g i).val = g.val.val i i := by
    have h := congrArg (fun a : T => a.val.val i i) (e.apply_symm_apply g)
    change (diagonalMatrixUnits R (e.symm g)).val i i = g.val.val i i at h
    simpa only [diagonalMatrixUnits_val, Matrix.diagonal_apply_eq] using h
  apply continuous_pi
  intro i
  have hc : Continuous (fun g : T => g.val.val i i) :=
    (Units.continuous_val.comp continuous_subtype_val).matrix_elem i i
  refine Units.continuous_iff.mpr ⟨hc.congr fun g => (hval g i).symm, ?_⟩
  refine (hc.comp continuous_inv).congr fun g => ?_
  change (g⁻¹).val.val i i = ((e.symm g)⁻¹ i).val
  rw [← map_inv e.symm, hval]

end Diagonal

section OpenSubgroups

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group B]
  [TopologicalSpace B] [NonarchimedeanGroup B]

/-- A locally homeomorphic homomorphism to a nonarchimedean group gives an
open subgroup basis at the identity of its source. -/
theorem exists_openSubgroup_subset_of_isLocalHomeomorph (p : G →* B) (hp : IsLocalHomeomorph p)
    {N : Set G} (hN : N ∈ 𝓝 (1 : G)) :
    ∃ U : OpenSubgroup G, (U : Set G) ⊆ N := by
  obtain ⟨W, hWopen, hWone, hWinj⟩ := hp.isLocallyInjective (1 : G)
  obtain ⟨V, hVopen, hVone, hVV⟩ :=
    exists_open_nhds_one_mul_subset (inter_mem (hWopen.mem_nhds hWone) hN)
  have hVW (x : G) (hx : x ∈ V) : x ∈ W ∩ N := by
    simpa only [mul_one] using hVV (Set.mul_mem_mul hx hVone)
  have hPV : p '' V ∈ 𝓝 (1 : B) :=
    (hp.isOpenMap V hVopen).mem_nhds ⟨1, hVone, p.map_one⟩
  obtain ⟨U, hU⟩ := NonarchimedeanGroup.is_nonarchimedean _ hPV
  let H : Subgroup G :=
    { carrier := V ∩ p ⁻¹' (U : Set B)
      one_mem' := ⟨hVone, by
        change p 1 ∈ (U : Set B)
        rw [map_one]
        exact U.one_mem⟩
      mul_mem' := by
        rintro x y ⟨hxV, hx⟩ ⟨hyV, hy⟩
        have hxy : p (x * y) ∈ U := by
          rw [map_mul]
          exact U.mul_mem hx hy
        obtain ⟨z, hz, he⟩ := hU hxy
        have h := hWinj (hVW _ hz).1 (hVV (Set.mul_mem_mul hxV hyV)).1 he
        exact ⟨h ▸ hz, hxy⟩
      inv_mem' := by
        rintro x ⟨hxV, hx⟩
        have hxinv : p x⁻¹ ∈ U := by
          rw [map_inv]
          exact U.inv_mem hx
        obtain ⟨z, hz, he⟩ := hU hxinv
        have hpz : p (x * z) = p 1 := by rw [map_mul, he, map_inv, mul_inv_cancel, map_one]
        have h := hWinj (hVV (Set.mul_mem_mul hxV hz)).1 hWone hpz
        exact ⟨(eq_inv_of_mul_eq_one_right h) ▸ hz, hxinv⟩ }
  exact ⟨⟨H, hVopen.inter (U.isOpen.preimage hp.continuous)⟩, fun x hx => (hVW x hx.1).2⟩

end OpenSubgroups

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]

local notation "V" => KTheory.NumberFieldPlace K
local notation "E" => placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)

variable (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]

omit [NeZero n] in
/-- The local covers at finite places have an open subgroup basis at the identity. -/
theorem kpFiniteCover_exists_openSubgroup_subset (v : Langlands.Global.FinitePlace K)
    (hπ : IsLocalHomeomorph (projection (D.localCocycle (.inl v))))
    {N : Set (D.localCocycle (.inl v)).Extension} (hN : N ∈ 𝓝 1) :
    ∃ U : OpenSubgroup (D.localCocycle (.inl v)).Extension, (U : Set _) ⊆ N := by
  let Fv := (HeightOneSpectrum.adicAbv K v).Completion
  have : NonarchimedeanGroup (GeneralLinear r (E (.inl v))) :=
    LocalFieldTopology.generalLinear_nonarchimedean Fv r
  exact exists_openSubgroup_subset_of_isLocalHomeomorph _ hπ hN

/-- Recover the diagonal tuple of the projection of a covered torus element. -/
def kpLocalTorusCoordinates (v : V) : kpLocalTorusPreimage D v →* (Fin r → (E v)ˣ) :=
  (kpDiagonalTorusEquiv (E v) r).symm.toMonoidHom.comp
    ((projection (D.localCocycle v)).subgroupComap (diagonalMatrixUnits (n := Fin r) (E v)).range)

omit [NeZero n] [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
@[simp]
theorem diagonalMatrixUnits_kpLocalTorusCoordinates (v : V) (x : kpLocalTorusPreimage D v) :
    diagonalMatrixUnits (E v) (kpLocalTorusCoordinates D v x) =
      projection (D.localCocycle v) x.val :=
  congrArg Subtype.val ((kpDiagonalTorusEquiv (E v) r).apply_symm_apply
    ((projection (D.localCocycle v)).subgroupComap _ x))

omit [NeZero n] [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
theorem continuous_kpLocalTorusCoordinates (v : V)
    (hπ : IsLocalHomeomorph (projection (D.localCocycle v))) :
    Continuous (kpLocalTorusCoordinates D v) :=
  (continuous_kpDiagonalTorusEquiv_symm (E v) r).comp
    ((hπ.continuous.comp continuous_subtype_val).subtype_mk _)

private theorem kpPlace_natCast_ne_zero (v : V) : (n : E v) ≠ 0 := by
  have hn : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  intro h
  apply hn
  exact (algebraMap K (E v)).injective (by simpa only [map_natCast, map_zero])

private theorem kpUnitPowers_isOpen (v : V) :
    IsOpen ((powMonoidHom n : (E v)ˣ →* (E v)ˣ).range : Set (E v)ˣ) := by
  obtain v | v := v
  · let Fv := (HeightOneSpectrum.adicAbv K v).Completion
    change IsOpen ((powMonoidHom n : Fvˣ →* Fvˣ).range : Set Fvˣ)
    exact GaloisCohomology.Local.isOpen_range_powMonoidHom (K := Fv)
      (kpPlace_natCast_ne_zero (n := n) (.inl v))
  · change IsOpen ((powMonoidHom n : v.Completionˣ →* v.Completionˣ).range : Set v.Completionˣ)
    let e := InfinitePlace.Completion.extensionEmbedding v
    let : NontriviallyNormedField v.Completion :=
      { (inferInstance : NormedField v.Completion) with
        non_trivial := ⟨2, by
          rw [← (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero
            e.map_zero, map_ofNat, Complex.norm_two]
          exact one_lt_two⟩ }
    have hn : (n : v.Completion) ≠ 0 := kpPlace_natCast_ne_zero (n := n) (.inr v)
    exact Covering.BrylinskiDeligne.ArchimedeanCoverPowers.isOpen_range_powMonoidHom
      (K := v.Completion) hn

omit [NeZero n] [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
private theorem coord_mem_kpLocalPowerCenterPreimage (c : ℤ) (v : V)
    (x : kpLocalTorusPreimage D v)
    (hx : ∀ i, kpLocalTorusCoordinates D v x i ∈ (powMonoidHom n).range) :
    x.val ∈ kpLocalPowerCenterPreimage D c v := by
  refine ⟨kpLocalTorusCoordinates D v x, ?_, diagonalMatrixUnits_kpLocalTorusCoordinates D v x⟩
  refine ⟨1, ⟨1, by simp⟩, fun i => ?_⟩
  simpa only [div_one] using hx i

/-- The local power-center preimage is open in the covered torus. -/
theorem isOpen_kpLocalPowerCenterPreimage (c : ℤ) (v : V)
    (hπ : IsLocalHomeomorph (projection (D.localCocycle v))) :
    IsOpen ((kpLocalPowerCenterPreimage D c v).subgroupOf (kpLocalTorusPreimage D v) :
      Set (kpLocalTorusPreimage D v)) := by
  let B : Set (Fin r → (E v)ˣ) := Set.pi Set.univ fun _ =>
    ((powMonoidHom n : (E v)ˣ →* (E v)ˣ).range : Set (E v)ˣ)
  have hB : IsOpen B := isOpen_set_pi Set.finite_univ fun _ _ => kpUnitPowers_isOpen v
  have hW := hB.preimage (continuous_kpLocalTorusCoordinates D v hπ)
  have hone : (1 : kpLocalTorusPreimage D v) ∈ kpLocalTorusCoordinates D v ⁻¹' B := by
    rw [Set.mem_preimage, map_one]
    exact fun i _ => Subgroup.one_mem _
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  exact Filter.mem_of_superset (hW.mem_nhds hone) fun x hx =>
    coord_mem_kpLocalPowerCenterPreimage D c v x fun i => hx i (Set.mem_univ _)

private theorem finite_quotient_real_unit_powers :
    Finite (ℝˣ ⧸ (powMonoidHom (α := ℝˣ) n).range) := by
  let P := (powMonoidHom (α := ℝˣ) n).range
  let q := QuotientGroup.mk' P
  let f : Bool → ℝˣ ⧸ P := fun s => q (if s then -1 else 1)
  apply Finite.of_surjective f
  intro y
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
  let t : ℝ := |(a : ℝ)| ^ ((n : ℝ)⁻¹)
  have ht : 0 < t := Real.rpow_pos_of_pos (abs_pos.mpr a.ne_zero) _
  let b := Units.mk0 t ht.ne'
  have hb : (b : ℝ) ^ n = |(a : ℝ)| :=
    Real.rpow_inv_natCast_pow (abs_nonneg _) (NeZero.ne n)
  let s : Bool := decide ((a : ℝ) < 0)
  have ha : (if s then -1 else 1) * b ^ n = a := by
    by_cases h : (a : ℝ) < 0
    · have hs : s = true := decide_eq_true h
      simp only [hs, ite_true]
      apply Units.ext
      change (-1 : ℝ) * (b : ℝ) ^ n = (a : ℝ)
      rw [hb, abs_of_neg h, neg_one_mul, neg_neg]
    · have hs : s = false := decide_eq_false h
      simp only [hs, Bool.false_eq_true, ite_false, one_mul]
      apply Units.ext
      change (b : ℝ) ^ n = (a : ℝ)
      rw [hb, abs_of_nonneg (le_of_not_gt h)]
  exact ⟨s, (QuotientGroup.mk'_eq_mk' P).mpr ⟨b ^ n, ⟨b, rfl⟩, ha⟩⟩

omit [NeZero n] in
private theorem finite_quotient_unit_powers_of_equiv {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) [Finite (H ⧸ (powMonoidHom (α := H) n).range)] :
    Finite (G ⧸ (powMonoidHom (α := G) n).range) := by
  have he : (powMonoidHom (α := G) n).range.map e.toMonoidHom =
      (powMonoidHom (α := H) n).range := by
    ext y
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨e a, (map_pow e a n).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨(e.symm a) ^ n, ⟨e.symm a, rfl⟩, by
        change e ((e.symm a) ^ n) = a ^ n
        rw [map_pow, MulEquiv.apply_symm_apply]⟩
  exact Finite.of_equiv _ (QuotientGroup.congr _ _ e he).symm.toEquiv

private theorem kpUnitPowers_finite_quotient (v : V) :
    Finite ((E v)ˣ ⧸ (powMonoidHom (α := (E v)ˣ) n).range) := by
  obtain v | v := v
  · let Fv := (HeightOneSpectrum.adicAbv K v).Completion
    change Finite (Fvˣ ⧸ (powMonoidHom (α := Fvˣ) n).range)
    have := GaloisCohomology.Local.finiteIndex_range_powMonoidHom (K := Fv)
      (kpPlace_natCast_ne_zero (n := n) (.inl v))
    infer_instance
  · change Finite (v.Completionˣ ⧸ (powMonoidHom (α := v.Completionˣ) n).range)
    rcases v.isReal_or_isComplex with hv | hv
    · have := finite_quotient_real_unit_powers (n := n)
      exact finite_quotient_unit_powers_of_equiv
        (Units.mapEquiv (InfinitePlace.Completion.ringEquivRealOfIsReal hv).toMulEquiv)
    · have : Finite (ℂˣ ⧸ (powMonoidHom (α := ℂˣ) n).range) := by
        have h : (powMonoidHom (α := ℂˣ) n).range = ⊤ := by
          refine top_unique fun a _ => ?_
          obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (a : ℂ) (Nat.pos_of_ne_zero (NeZero.ne n))
          have hb0 : b ≠ 0 := by
            intro h0
            rw [h0, zero_pow (NeZero.ne n)] at hb
            exact a.ne_zero hb.symm
          exact ⟨Units.mk0 b hb0, Units.ext hb⟩
        rw [h]
        infer_instance
      exact finite_quotient_unit_powers_of_equiv
        (Units.mapEquiv (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).toMulEquiv)

omit [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
/-- The local power-center preimage has finite index in the covered torus. -/
theorem finiteIndex_kpLocalPowerCenterPreimage (c : ℤ) (v : V) :
    ((kpLocalPowerCenterPreimage D c v).subgroupOf (kpLocalTorusPreimage D v)).FiniteIndex := by
  let P := (powMonoidHom (α := (E v)ˣ) n).range
  let H (i : Fin r) : Subgroup (kpLocalTorusPreimage D v) := P.comap
    ((Pi.evalMonoidHom (fun _ : Fin r => (E v)ˣ) i).comp (kpLocalTorusCoordinates D v))
  have : P.FiniteIndex :=
    (Subgroup.finiteIndex_iff_finite_quotient).mpr (kpUnitPowers_finite_quotient v)
  have : (⨅ i, H i).FiniteIndex := Subgroup.finiteIndex_iInf fun i => by
    dsimp only [H]
    infer_instance
  have h : (⨅ i, H i) ≤ (kpLocalPowerCenterPreimage D c v).subgroupOf
      (kpLocalTorusPreimage D v) := by
    intro x hx
    exact coord_mem_kpLocalPowerCenterPreimage D c v x fun i => Subgroup.mem_iInf.mp hx i
  exact Subgroup.finiteIndex_of_le h

section CompactLevel

private theorem kpDiagonalTorus_isClosed (R : Type u) [CommRing R] [TopologicalSpace R]
    [T2Space R] (r : ℕ) :
    IsClosed ((diagonalMatrixUnits (n := Fin r) R).range : Set (GeneralLinear r R)) := by
  have h : ((diagonalMatrixUnits (n := Fin r) R).range : Set (GeneralLinear r R)) =
      ⋂ (i : Fin r) (j : Fin r) (_ : i ≠ j), {g : GeneralLinear r R | g.val i j = 0} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, rfl⟩ i j hij
      rw [diagonalMatrixUnits_val, Matrix.diagonal_apply_ne _ hij]
    · intro hg
      have hd : Matrix.diagonal (Matrix.diag g.val) = g.val :=
        Matrix.IsDiag.diagonal_diag hg
      have hu : IsUnit (Matrix.diagonal (Matrix.diag g.val)) := by
        rw [hd]
        exact g.isUnit
      obtain ⟨a, ha⟩ := Matrix.isUnit_diagonal.mp hu
      refine ⟨fun i => Units.map (Pi.evalMonoidHom (fun _ : Fin r => R) i) a, Units.ext ?_⟩
      change Matrix.diagonal a.val = g.val
      rw [ha, hd]
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const

private theorem isCompact_kpNumberFieldIntegralRings_finite (v : Langlands.Global.FinitePlace K) :
    IsCompact (O (.inl v) : Set (E (.inl v))) := by
  let e := finitePlaceCompletionContinuousMulEquiv v
  have h : (O (.inl v) : Set (E (.inl v))) =
      e.symm '' (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
    ext x
    change (x : (HeightOneSpectrum.adicAbv K v).Completion) ∈ O (.inl v) ↔
      x ∈ e.toEquiv.symm '' (v.adicCompletionIntegers K : Set (v.adicCompletion K))
    rw [e.toEquiv.image_symm_eq_preimage]
    exact ((finitePlaceCompletionRingEquiv_mem_integers_iff v x).trans
      ((finitePlaceCompletion_mem_integers_iff_norm_le_one (HeightOneSpectrum.adicAbv K v)
        (HeightOneSpectrum.isNonarchimedean_adicAbv K v) x).trans
          (mem_kpNumberFieldIntegralRings_iff_norm v x).symm)).symm
  rw [h]
  exact (Langlands.Global.isCompact_adicCompletionIntegers K v).image e.symm.continuous

omit [NeZero n] [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
/-- The diagonal part of the normalized lifted integral level at a tame place is compact. -/
theorem isCompact_kpLocalTameTorusLevel (v : Langlands.Global.FinitePlace K)
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (hπ : IsLocalHomeomorph (projection (D.localCocycle (.inl v))))
    (hOpen : IsOpen (D.liftedLevel (.inl v) : Set (D.localCocycle (.inl v)).Extension)) :
    IsCompact ((D.liftedLevel (.inl v) ⊓ kpLocalTorusPreimage D (.inl v) :
      Subgroup (D.localCocycle (.inl v)).Extension) : Set (D.localCocycle (.inl v)).Extension) := by
  let w : V := .inl v
  let L := D.liftedLevel w
  let T := kpLocalTorusPreimage D w
  let S : Set L := Subtype.val ⁻¹' (T : Set (D.localCocycle w).Extension)
  let p : L → GeneralLinear r (E w) := fun x => projection (D.localCocycle w) x.val
  let I := GeneralLinearGroup.integralSubgroup (Fin r) (O w)
  let H := (diagonalMatrixUnits (n := Fin r) (E w)).range
  have hlevel : adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) r w = I := by
    simp only [adelicTameLinearLevel, w, hv, ite_true, I]
  have hpinj : Function.Injective p := by
    intro a b hab
    apply Subtype.ext
    have ha := ((D.mem_liftedLevel_iff w a.val).mp a.property).1
    have hb := ((D.mem_liftedLevel_iff w b.val).mp b.property).1
    exact NormalizedTwoCocycle.Extension.ext (ha.trans hb.symm) hab
  have hpemb : IsOpenEmbedding p :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hπ.continuous.comp continuous_subtype_val) hpinj (hπ.isOpenMap.domRestrict hOpen)
  have hpS : p '' S = (I : Set (GeneralLinear r (E w))) ∩ H := by
    ext g
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨?_, ha⟩
      rw [← hlevel]
      exact ((D.mem_liftedLevel_iff w a.val).mp a.property).2
    · rintro ⟨hgI, hgH⟩
      have hg : g ∈ adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) r w := by
        rw [hlevel]
        exact hgI
      let a : L := ⟨D.levelLift w ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩⟩
      have ha : p a = g := rfl
      refine ⟨a, ?_, ha⟩
      change p a ∈ H
      rw [ha]
      exact hgH
  have : T2Space (E w) :=
    inferInstanceAs (T2Space (HeightOneSpectrum.adicAbv K v).Completion)
  have hI : IsCompact (I : Set (GeneralLinear r (E w))) :=
    GeneralLinearGroup.isCompact_integralSubgroup (Fin r) (O w)
      (isCompact_kpNumberFieldIntegralRings_finite v)
  have hS : IsCompact S := hpemb.isEmbedding.isCompact_iff.mpr (hpS.symm ▸
    hI.inter_right (kpDiagonalTorus_isClosed (E w) r))
  convert hS.image (continuous_subtype_val : Continuous (Subtype.val : L → _)) using 1
  ext x
  constructor
  · intro hx
    exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.property, ha⟩

end CompactLevel

end Langlands.KazhdanPatterson
