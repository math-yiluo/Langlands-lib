import Langlands.BaseChange.TwistedJacquetTraceCompression
import Langlands.LocalField.FiniteExtensionModuleTopology
import Langlands.BaseChange.TwistedJacquetTraceRealizationStatement
import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.AllField.Group.GL.BlockContractionProof
import Langlands.Group.GL.StrictPrincipalContraction
import Langlands.Group.GL.LeviCongruenceSubgroup
import Langlands.Group.GL.ParabolicQuotient
import Langlands.Representation.Conductor.SphericalCyclicity.Parahoric
import Langlands.Representation.Hecke.CommonInvarianceProof
import Langlands.LocalField.FiniteExtension
import Langlands.Analysis.Local.FiniteExtensionNormedField
import Langlands.GaloisCohomology.Local.Arithmetic.SeparableClosure
import Langlands.Group.GL.AlgebraicPointTopology
import Langlands.GroupScheme.Reductive.GeneralLinear
import Langlands.Representation.Exponents.UniformCompressionStabilizationStatement
import Langlands.Representation.Jacquet.CanonicalLiftGroupTransportProof
import Langlands.Representation.Plancherel.RationalTwistStabilizer

/-! # Compact twisted Jacquet trace comparisons for the matrix parabolic -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear HarmonicAnalysis MeasureTheory Hecke Jacquet Conductor
open _root_.Topology

universe u v z

section Principals

variable {F : Type u} [CommRing F]
  {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E]
  [ValuativeRel E] [IsNonarchimedeanLocalField E] {r : ℕ}

omit [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
private theorem entrywiseAut_principalLevel (σ : E ≃ₐ[F] E)
    (hσ : ∀ x, ValuativeRel.valuation E (σ x) = ValuativeRel.valuation E x)
    {π : Eˣ} (hπ : Iwasawa.IsUniformizingElement (ValuativeRel.valuation E) π)
    (d : ℕ) (g : GeneralLinear (r + 1) E) :
    entrywiseAut σ (r + 1) g ∈ principalLevelSubgroup E r d ↔
      g ∈ principalLevelSubgroup E r d := by
  rw [SphericalCyclicity.mem_principalLevelSubgroup_iff hπ,
    SphericalCyclicity.mem_principalLevelSubgroup_iff hπ, ← map_inv]
  have h (x : GeneralLinear (r + 1) E) (i j : Fin (r + 1)) :
      ValuativeRel.valuation E ((entrywiseAut σ (r + 1) x) i j -
        (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) E) i j) =
      ValuativeRel.valuation E (x i j - (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) E) i j) := by
    rw [entrywiseAut_apply_apply, ← hσ (x i j - _), map_sub σ]
    congr 2
    simp [Matrix.one_apply]
  simp only [h]

set_option maxHeartbeats 600000 in
/-- A positive principal level has the unnormalized Jacquet compression data, and
it is fixed by every entrywise automorphism preserving the valuation. -/
private theorem exists_stable_principal_contraction (σ : E ≃ₐ[F] E)
    (hσ : ∀ x, ValuativeRel.valuation E (σ x) = ValuativeRel.valuation E x)
    (B : BlockShape (r + 1)) {U : Set (GeneralLinear (r + 1) E)} (hU : U ∈ 𝓝 1) :
    ∃ (K : OpenSubgroup (GeneralLinear (r + 1) E)), IsCompact (K : Set (GeneralLinear (r + 1) E)) ∧
      (K : Set (GeneralLinear (r + 1) E)) ⊆ U ∧ (∀ x, entrywiseAut σ (r + 1) x ∈ K ↔ x ∈ K) ∧
      ∃ a : B.leviSubgroup E, (∀ m : B.leviSubgroup E, Commute a m) ∧
        IsIwahoriContraction K (B.unipotentSubgroup E) (B.leviSubgroup E)
          (B.oppositeUnipotentSubgroup E) a.val := by
  let M := B.leviSubgroup E
  let N := B.unipotentSubgroup E
  let O := B.oppositeUnipotentSubgroup E
  let T := LocalFieldData.ofInstances E
  have : T2Space E := LocalFieldTopology.t2Space E
  obtain ⟨d, hd, hKU⟩ := exists_pos_principalLevelOpenSubgroup_subset E r hU
  obtain ⟨π, hπ⟩ := Iwasawa.exists_isUniformizingElement E
  let K := principalLevelOpenSubgroup E r d
  have hK := isCompact_principalLevelOpenSubgroup E r d
  have hπpos : 0 < T.normalizedAbs (π : E) := T.normalizedAbs_pos π.ne_zero
  have hπlt : T.normalizedAbs (π : E) < 1 := by
    by_contra! h
    rw [← T.normalizedAbs_one] at h
    have he := (T.normalizedAbs_le_iff_of_ne_zero one_ne_zero π.ne_zero).mp h
    have hv : (1 : (ValuativeRel.ValueGroupWithZero E)) ≤ ValuativeRel.valuation E (π : E) := by
      apply (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt E).strictMono.le_iff_le.mp
      change (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt E)
        (ValuativeRel.valuation E 1) ≤ (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt E)
          (ValuativeRel.valuation E (π : E)) at he
      simpa only [map_one] using he
    exact hπ.1.not_ge hv
  obtain ⟨c, hc⟩ := AllField.GeneralLinear.BlockShape.deepChamberNonempty B T
    (T.normalizedAbs (π : E)) hπpos
  have hstrict : AllField.GeneralLinear.BlockShape.IsStrictlyContracting B T c :=
    fun i j hij => (hc i j hij).trans hπlt
  have hratio : ∀ i j, i < j → ValuativeRel.valuation E ((c i * (c j)⁻¹ : Eˣ) : E) ≤
      ValuativeRel.valuation E (π : E) := by
    intro i j hij
    apply (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt E).strictMono.le_iff_le.mp
    exact (T.normalizedAbs_le_iff_of_ne_zero (c i * (c j)⁻¹).ne_zero π.ne_zero).mp
      (hc i j hij).le
  let a : M := B.blockScalarInLevi E c
  have hcentral : ∀ m : M, Commute a m := by
    intro m
    obtain ⟨m', rfl⟩ := (B.leviEquiv E).surjective m
    exact (show Commute (B.blockScalarLevi E c) m' from B.blockScalarLevi_commute E c m').map
      (B.leviEquiv E).toMonoidHom
  refine ⟨K, hK, hKU, entrywiseAut_principalLevel σ hσ hπ d, a, hcentral,
    ⟨a.property, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun g hg => B.exists_principalLevel_factor E d hd hg
  · intro x hx
    exact ⟨principalLevelSubgroup_antitone E r d.le_succ
      (B.upper_conj_mem_principalLevel_succ hπ c hratio hx),
      B.blockScalar_conj_mem_unipotentSubgroup E c hx.2⟩
  · intro x hx
    have he : a.val⁻¹ * x = x * a.val⁻¹ :=
      congrArg Subtype.val (hcentral ⟨x, hx.2⟩).inv_left.eq
    rw [he, inv_mul_cancel_right]
    exact hx
  · intro x hx
    exact ⟨principalLevelSubgroup_antitone E r d.le_succ
      (B.lower_inv_conj_mem_principalLevel_succ hπ c hratio hx),
      B.blockScalar_inv_conj_mem_oppositeUnipotentSubgroup E c hx.2⟩
  · intro x hx
    obtain ⟨s, hs⟩ := AllField.GeneralLinear.BlockShape.strictPowers_eventually_mem_iwahori
      B T K c hstrict x 1 hx O.one_mem
    exact ⟨s, (hs s le_rfl).1.1⟩
  · intro L
    obtain ⟨d', _, hsub⟩ := exists_pos_principalLevelOpenSubgroup_subset E r L.mem_nhds_one
    have hpow : ∀ (s : ℕ) (l : GeneralLinear (r + 1) E), l ∈ K.toSubgroup ⊓ O →
        (a.val ^ s)⁻¹ * l * a.val ^ s ∈ principalLevelSubgroup E r (d + s) ⊓ O := by
      intro s l hl
      induction s with
      | zero =>
        simp only [pow_zero, inv_one, one_mul, mul_one, Nat.add_zero]
        exact hl
      | succ s ih =>
        have he : (a.val ^ (s + 1))⁻¹ * l * a.val ^ (s + 1) =
            a.val⁻¹ * ((a.val ^ s)⁻¹ * l * a.val ^ s) * a.val := by group
        rw [he]
        exact ⟨B.lower_inv_conj_mem_principalLevel_succ hπ c hratio ih,
          B.blockScalar_inv_conj_mem_oppositeUnipotentSubgroup E c ih.2⟩
    exact ⟨d', fun l hl => hsub (principalLevelSubgroup_antitone E r (Nat.le_add_left d' d)
      (hpow d' l hl).1)⟩

end Principals

section MatrixTrace

variable {F : Type u} [CommRing F] {E : Type v} [Field E] [Algebra F E]
  [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] {n : ℕ}
  [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
  [T2Space (GeneralLinear n E)] [LocallyCompactSpace (GeneralLinear n E)]
  [TotallyDisconnectedSpace (GeneralLinear n E)]
  (B : BlockShape n) [MeasurableSpace (B.Levi E)] [BorelSpace (B.Levi E)]
  [T2Space (B.Levi E)] [LocallyCompactSpace (B.Levi E)]
  [TotallyDisconnectedSpace (B.Levi E)]

local notation "G" => GeneralLinear n E
local notation "N" => B.unipotentSubgroup E
local notation "M" => B.leviSubgroup E
local notation "O" => B.oppositeUnipotentSubgroup E
local notation "hMN" => B.leviSubgroup_le_normalizer_unipotentSubgroup E

open Langlands.Shimura.LevelHecke

set_option maxHeartbeats 900000 in
/-- A cofinal system of stable levels with stationary permutation compressions
realizes every test on the actual product Levi. -/
private theorem exists_matrix_trace_realization_of_compression (σ : E ≃ₐ[F] E)
    (hbasis : ∀ U : Set G, U ∈ 𝓝 (1 : G) →
      ∃ (K : OpenSubgroup G) (hK : IsCompact (K : Set G)), (K : Set G) ⊆ U ∧
        (∀ x, entrywiseAut σ n x ∈ K ↔ x ∈ K) ∧
        ∃ a : M, IsIwahoriContraction K N M O a.val ∧
          Function.Surjective (stableImageJacquetMap (permRep ℂ K.toSubgroup)
            (isSmooth_levelPermutation K) K hK a.val N M hMN))
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure (B.Levi E)) [ν.IsHaarMeasure]
    (f : SchwartzBruhat (B.Levi E)) :
    ∃ φ : SchwartzBruhat G,
      ∀ (W : Type z) [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G W)
        (hρ : IsAdmissible ρ) (A : SigmaIntertwiner σ n ρ)
        (hJ : IsAdmissible (Parabolic.leviCoinvariants B (ρ.comp (B.parabolic E).subtype))),
        twistedDistribution μ ρ hρ A.toLinearMap φ =
          twistedDistribution ν _ hJ (jacquetSigmaIntertwiner σ B A).toLinearMap f := by
  classical
  let e := B.leviEquivContinuous E
  let : LocallyCompactSpace M := e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  let : MeasurableSpace M := borel _
  have : BorelSpace M := ⟨rfl⟩
  let νM := ν.map e
  let : νM.IsHaarMeasure := e.isHaarMeasure_map ν
  let fM := TestFunction.pullback e.symm.toHomeomorph f
  obtain ⟨J, _, _, hJf⟩ := TestFunction.commonCompactOpenBiInvariance M {fM} ⊤
  obtain ⟨U, hU, he⟩ := isOpen_induced_iff.mp J.isOpen
  have h1 : (1 : G) ∈ U := by
    have h := J.one_mem
    change (1 : M) ∈ (J : Set M) at h
    rw [← he] at h
    exact h
  obtain ⟨K, hK, hKU, hKσ, a, ha, hsurj⟩ := hbasis U (hU.mem_nhds h1)
  let L := leviCornerLevel K M
  have hL : IsCompact (L : Set M) :=
    (B.isClosed_leviSubgroup E).isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have hLJ : L.toSubgroup ≤ J.toSubgroup := by
    intro m hm
    change m ∈ (J : Set M)
    rw [← he]
    exact hKU hm
  let gM : HeckeAlgebra.Corner νM L hL :=
    ⟨fM, TestFunction.biInvariant_antitone hLJ hLJ (hJf _ (Finset.mem_singleton_self fM))⟩
  obtain ⟨g, htrace⟩ := exists_twistedDistribution_corner_of_levelPermutation.{v,z}
    μ νM hK hL ha hMN hsurj (entrywiseAut σ n) hKσ gM
  refine ⟨HeckeAlgebra.toTestFunction μ (HeckeAlgebra.Corner.toHeckeAlgebra μ K hK g), ?_⟩
  intro W _ _ ρ hρ A hJ
  let Jprod := Parabolic.leviCoinvariants B (ρ.comp (B.parabolic E).subtype)
  let Jmat := Jacquet.action ρ N M hMN
  let EJ : B.JacquetModule ρ ≃ₗ[ℂ] Jacquet.Coinvariants ρ N := B.jacquetModuleEquiv ρ
  have hE (m : B.Levi E) (v : B.JacquetModule ρ) :
      EJ (Jprod m v) = Jmat (e m) (EJ v) := by
    obtain ⟨w, rfl⟩ := B.jacquetMk_surjective ρ v
    rfl
  let eJ : Jprod.Equiv (Jmat.comp e.toMonoidHom) :=
    Representation.Equiv.mk EJ (fun m => LinearMap.ext (hE m))
  have hJpull : IsAdmissible (Jmat.comp e.toMonoidHom) := isAdmissible_of_equiv eJ hJ
  have hJmat : IsAdmissible Jmat := (isAdmissible_comp_continuousMulEquiv_iff Jmat e).mp hJpull
  let AJ := (jacquetSigmaIntertwiner σ B A).toLinearMap
  let AJ' := EJ.conj AJ
  have hdesc (v : W) : Jacquet.mk ρ N (A v) = AJ' (Jacquet.mk ρ N v) := by
    rw [← B.jacquetModuleEquiv_mk ρ v, ← B.jacquetModuleEquiv_mk ρ (A v)]
    change EJ (B.jacquetMk ρ (A v)) = EJ (AJ (EJ.symm (EJ (B.jacquetMk ρ v))))
    rw [EJ.symm_apply_apply]
    exact congrArg EJ (jacquetSigmaIntertwiner_mk σ B A v).symm
  have htw : ∀ x v, A (ρ x v) = ρ (entrywiseAut σ n x) (A v) :=
    Representation.IntertwiningMap.isIntertwining _ _ A.toIntertwiningMap
  have h := htrace W ρ hρ hJmat A.toLinearMap htw AJ' hdesc
  change twistedDistribution μ ρ hρ A.toLinearMap
    (HeckeAlgebra.toTestFunction μ (HeckeAlgebra.Corner.toHeckeAlgebra μ K hK g)) =
      twistedDistribution νM Jmat hJmat AJ' fM at h
  rw [h]
  rw [← twistedDistribution_comp_equiv e ν Jmat hJmat hJpull AJ' f]
  exact DFunLike.congr_fun (twistedDistribution_eq_of_equivalent ν hJ hJpull eJ AJ) f

end MatrixTrace

section Pullback

variable {H : Type u} {G : Type v} [Group H] [Group G]
  [TopologicalSpace H] [TopologicalSpace G]
  {K : OpenSubgroup G} {N M O : Subgroup G} {a : G}

private theorem comap_iwahoriContraction (e : H ≃ₜ* G)
    (h : IsIwahoriContraction K N M O a) :
    IsIwahoriContraction (K.comap e.toMonoidHom e.continuous)
      (N.comap e.toMonoidHom) (M.comap e.toMonoidHom) (O.comap e.toMonoidHom) (e.symm a) := by
  have hg : e (e.symm a) = a := e.apply_symm_apply a
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change e (e.symm a) ∈ M
    exact hg.symm ▸ h.mem_levi
  · intro x hx
    have hx' : e x ∈ K := hx
    obtain ⟨o, ho, m, hm, n, hn, he⟩ := h.factor (e x) hx'
    refine ⟨e.symm o, ?_, e.symm m, ?_, e.symm n, ?_, ?_⟩
    · change e (e.symm o) ∈ K.toSubgroup ⊓ O
      rwa [e.apply_symm_apply]
    · change e (e.symm m) ∈ K.toSubgroup ⊓ M
      rwa [e.apply_symm_apply]
    · change e (e.symm n) ∈ K.toSubgroup ⊓ N
      rwa [e.apply_symm_apply]
    · apply e.injective
      simpa only [map_mul, ContinuousMulEquiv.apply_symm_apply] using he
  · intro x hx
    change e (e.symm a * x * (e.symm a)⁻¹) ∈ K.toSubgroup ⊓ N
    simpa only [map_mul, map_inv, hg] using h.upper (e x) hx
  · intro x hx
    change e ((e.symm a)⁻¹ * x * e.symm a) ∈ K.toSubgroup ⊓ M
    simpa only [map_mul, map_inv, hg] using h.levi (e x) hx
  · intro x hx
    change e ((e.symm a)⁻¹ * x * e.symm a) ∈ K.toSubgroup ⊓ O
    simpa only [map_mul, map_inv, hg] using h.lower (e x) hx
  · intro x hx
    obtain ⟨r, hr⟩ := h.exhaust (e x) hx
    refine ⟨r, ?_⟩
    change e ((e.symm a) ^ r * x * ((e.symm a) ^ r)⁻¹) ∈ K
    simpa only [map_mul, map_inv, map_pow, hg] using hr
  · intro L
    let L' := L.comap e.symm.toMonoidHom e.symm.continuous
    obtain ⟨r, hr⟩ := h.contract L'
    refine ⟨r, fun l hl => ?_⟩
    have he := hr (e l) hl
    change e.symm ((a ^ r)⁻¹ * e l * a ^ r) ∈ L at he
    simpa only [map_mul, map_inv, map_pow, ContinuousMulEquiv.symm_apply_apply] using he

end Pullback

section MatrixPoints

open CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.AlgebraicGeometry.PointTopology
open Aubert.General.RationalPointFamily
open scoped CategoryTheory.MonObj

variable (k : Type v) [Field k] {n : ℕ}

set_option maxHeartbeats 500000 in
private theorem inverse_diagonal_cocharacter (b : Fin n → ℤ) :
    Dynamic.inverseCocharacter (GroupScheme.GeneralLinear.diagonalCocharacter
      (Fin n) (CommRingCat.of k) b) =
      GroupScheme.GeneralLinear.diagonalCocharacter (Fin n) (CommRingCat.of k) (-b) := by
  open GroupScheme.GeneralLinear in
  apply GroupScheme.hom_ext_points
  intro Q x
  rw [Dynamic.comp_inverseCocharacter]
  apply (pointsEquiv (Fin n) (CommRingCat.of k) Q).injective
  rw [map_inv, pointsEquiv_diagonalCocharacter, pointsEquiv_diagonalCocharacter, ← map_inv]
  apply Units.ext
  ext i j
  simp only [coe_diagonalUnits, Matrix.diagonal_apply, Pi.neg_apply, inv_zpow, zpow_neg]

private theorem negative_weight_unipotent (B : BlockShape n) :
    GroupScheme.GeneralLinear.blockUnipotentSubgroup k
      (-GroupScheme.GeneralLinear.blockShapeWeight B) = B.oppositeUnipotentSubgroup k := by
  open GroupScheme.GeneralLinear in
  ext g
  rw [mem_blockUnipotentSubgroup, B.mem_oppositeUnipotentSubgroup_iff, B.mem_oppositeParabolic_iff]
  have hne {i j : Fin B.length} (a : Fin (B.size i)) (b : Fin (B.size j)) (h : i ≠ j) :
      B.index i a ≠ B.index j b := fun he => h (congrArg Sigma.fst (B.indexEquiv.injective he))
  have hw (i j : Fin B.length) (a : Fin (B.size i)) (b : Fin (B.size j)) :
      (-blockShapeWeight B) (B.index i a) ≤ (-blockShapeWeight B) (B.index j b) ↔ i ≤ j := by
    simp only [Pi.neg_apply, blockShapeWeight_index, neg_neg, Fin.le_def]
    omega
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i j a b hij
      simpa only [Matrix.one_apply_ne (hne a b hij.ne)] using
        h _ _ ((hw i j a b).mpr hij.le)
    · intro i a b
      simpa only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq] using h (B.index i a) (B.index i b) ((hw i i a b).mpr le_rfl)
  · rintro ⟨hl, hd⟩ x y hxy
    obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
    obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective y
    change g (B.index i a) (B.index j b) = (1 : Matrix (Fin n) (Fin n) k)
      (B.index i a) (B.index j b)
    rcases ((hw i j a b).mp hxy).lt_or_eq with hij | rfl
    · rw [Matrix.one_apply_ne (hne a b hij.ne)]
      exact hl i j a b hij
    · simpa only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq] using hd i a b

set_option maxHeartbeats 500000 in
private theorem map_opposite_blockShapeCocharacter (B : BlockShape n) :
    ((Dynamic.unipotent (Dynamic.inverseCocharacter
      (GroupScheme.GeneralLinear.blockShapeCocharacter B (CommRingCat.of k)))).carrier
          (Over.mk (𝟙 _))).map
        (GroupScheme.GeneralLinear.rationalPointsEquiv n (CommRingCat.of k)).toMonoidHom =
      B.oppositeUnipotentSubgroup k := by
  open GroupScheme.GeneralLinear in
  rw [blockShapeCocharacter, inverse_diagonal_cocharacter, unipotent_diagonalCocharacter,
    ← negative_weight_unipotent]
  ext g
  rw [Subgroup.mem_map_equiv]
  let e := rationalPointsEquiv n (CommRingCat.of k)
  let x := e.symm g
  change x ∈ (blockUnipotent _ _ (-blockShapeWeight B)).carrier _ ↔
    g ∈ blockUnipotentSubgroup k (-blockShapeWeight B)
  rw [show g = e x from (e.apply_symm_apply g).symm]
  exact (glRingEquiv_mem_blockUnipotentSubgroup_iff (-blockShapeWeight B)
    (globalSectionsEquiv (CommRingCat.of k))).symm

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [T2Space k]

open Langlands.Shimura.LevelHecke

set_option maxHeartbeats 1400000 in
private theorem stableImageJacquetMap_matrix_of_uniformCompression
    (hUniform : UniformCompressionStabilizationStatement.{v, v}) (B : BlockShape n)
    (K : OpenSubgroup (GeneralLinear n k)) (hK : IsCompact (K : Set (GeneralLinear n k)))
    (a : B.leviSubgroup k) (hcentral : ∀ m : B.leviSubgroup k, Commute a m)
    (ha : IsIwahoriContraction K (B.unipotentSubgroup k) (B.leviSubgroup k)
      (B.oppositeUnipotentSubgroup k) a.val) :
    Function.Surjective (stableImageJacquetMap (permRep ℂ K.toSubgroup)
      (isSmooth_levelPermutation K) K hK a.val (B.unipotentSubgroup k) (B.leviSubgroup k)
      (B.leviSubgroup_le_normalizer_unipotentSubgroup k)) := by
  let G := GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of k)
  have hG := GroupScheme.isConnectedReductive_generalLinear k (Fin n)
  let : Smooth G.X.hom := hG.smooth
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := pointTopology
  let : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup k G
  let : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (rationalPoints G) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let e : rationalPoints G ≃ₜ* GeneralLinear n k :=
    GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n k
  let L := K.comap e.toMonoidHom e.continuous
  have hL : IsCompact (L : Set (rationalPoints G)) := e.toHomeomorph.isCompact_preimage.mpr hK
  have hLK : L.toSubgroup.map e.toMonoidHom = K.toSubgroup :=
    Subgroup.map_comap_eq_self_of_surjective e.surjective _
  let χ := GroupScheme.GeneralLinear.blockShapeCocharacter B (CommRingCat.of k)
  let Nd : Subgroup (rationalPoints G) := (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _))
  let Md : Subgroup (rationalPoints G) := (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _))
  let Od : Subgroup (rationalPoints G) :=
    (Dynamic.unipotent (Dynamic.inverseCocharacter χ)).carrier (Over.mk (𝟙 _))
  have hN : Nd.map e.toMonoidHom = B.unipotentSubgroup k :=
    GroupScheme.GeneralLinear.map_unipotent_blockShapeCocharacter B
  have hM : Md.map e.toMonoidHom = B.leviSubgroup k :=
    GroupScheme.GeneralLinear.map_centralizer_blockShapeCocharacter B
  have hO : Od.map e.toMonoidHom = B.oppositeUnipotentSubgroup k :=
    map_opposite_blockShapeCocharacter k B
  have hp (S : Subgroup (rationalPoints G)) :
      (S.map e.toMonoidHom).comap e.toMonoidHom = S :=
    Subgroup.comap_map_eq_self_of_injective e.injective S
  let a' := e.symm a.val
  have ha' : IsIwahoriContraction L Nd Md Od a' := by
    have hn' := (congrArg (Subgroup.comap e.toMonoidHom) hN).symm.trans (hp Nd)
    have hm' := (congrArg (Subgroup.comap e.toMonoidHom) hM).symm.trans (hp Md)
    have ho' := (congrArg (Subgroup.comap e.toMonoidHom) hO).symm.trans (hp Od)
    have h := comap_iwahoriContraction e ha
    rw [hn', hm', ho'] at h
    exact h
  have hc : ∀ m ∈ Md, m * a' = a' * m := by
    intro m hm
    have hm' : e m ∈ B.leviSubgroup k := hM ▸ ⟨m, hm, rfl⟩
    apply e.injective
    simpa only [a', map_mul, ContinuousMulEquiv.apply_symm_apply, Subgroup.coe_mul] using
      congrArg Subtype.val (hcentral ⟨e m, hm'⟩).eq.symm
  let P := permRep ℂ K.toSubgroup
  let hP := isSmooth_levelPermutation K
  let P' := P.comp e.toMonoidHom
  let hP' := isSmooth_comp e.toMonoidHom e.continuous hP
  obtain ⟨b, hb⟩ := hUniform k G hG χ L hL a' hc ha'
  obtain ⟨hrange, hsplit⟩ := hb _ P' hP'
  have hMN : Md ≤ Subgroup.normalizer Nd := Dynamic.centralizer_le_normalizer_unipotent _ _
  have hs := stableImageJacquetMap_bijective_of_stationaryRanges P' hP' hL ha' hMN
    ⟨b, fun r hr => (hrange r hr).1.symm.trans (hrange b le_rfl).1⟩ hsplit
  have ht := (stableImageJacquetMap_bijective_groupTransport e P hP L hL K hK hLK
    Nd Md _ _ hMN (B.leviSubgroup_le_normalizer_unipotentSubgroup k) hN hM a').mp hs
  rw [show e a' = a.val from e.apply_symm_apply a.val] at ht
  exact ht.2

end MatrixPoints

section FiniteExtension

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (E : Type v) [Field E] [Algebra F E] [Module.Finite F E]
  [TopologicalSpace E] [IsModuleTopology F E]

end FiniteExtension

section RankZero

open Langlands.Shimura.LevelHecke

variable {F : Type u} [CommRing F] {E : Type v} [Field E] [Algebra F E]
  [TopologicalSpace E] [IsTopologicalRing E]

private theorem rankZero_stable_basis (B : BlockShape 0) (σ : E ≃ₐ[F] E)
    (U : Set (GeneralLinear 0 E)) (hU : U ∈ 𝓝 (1 : GeneralLinear 0 E)) :
    ∃ (K : OpenSubgroup (GeneralLinear 0 E)) (hK : IsCompact (K : Set (GeneralLinear 0 E))),
      (K : Set (GeneralLinear 0 E)) ⊆ U ∧ (∀ x, entrywiseAut σ 0 x ∈ K ↔ x ∈ K) ∧
      ∃ a : B.leviSubgroup E,
        IsIwahoriContraction K (B.unipotentSubgroup E) (B.leviSubgroup E)
          (B.oppositeUnipotentSubgroup E) a.val ∧
        Function.Surjective (stableImageJacquetMap (permRep ℂ K.toSubgroup)
          (isSmooth_levelPermutation K) K hK a.val (B.unipotentSubgroup E) (B.leviSubgroup E)
          (B.leviSubgroup_le_normalizer_unipotentSubgroup E)) := by
  have : Subsingleton (GeneralLinear 0 E) := ⟨fun _ _ => Units.ext (Subsingleton.elim _ _)⟩
  let K : OpenSubgroup (GeneralLinear 0 E) := ⊤
  have hK : IsCompact (K : Set (GeneralLinear 0 E)) := (Set.toFinite _).isCompact
  have hsub : (K : Set (GeneralLinear 0 E)) ⊆ U :=
    fun x _ => Subsingleton.elim (1 : GeneralLinear 0 E) x ▸ mem_of_mem_nhds hU
  have hstable (x : GeneralLinear 0 E) : entrywiseAut σ 0 x ∈ K ↔ x ∈ K := Iff.intro
    (fun _ => OpenSubgroup.mem_top _) (fun _ => OpenSubgroup.mem_top _)
  have hcon : IsIwahoriContraction K (B.unipotentSubgroup E) (B.leviSubgroup E)
      (B.oppositeUnipotentSubgroup E) 1 := by
    refine ⟨one_mem _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x _
      exact ⟨1, one_mem _, 1, one_mem _, 1, one_mem _, Subsingleton.elim _ _⟩
    · intro u hu
      simpa only [inv_one, one_mul, mul_one] using hu
    · intro m hm
      simpa only [inv_one, one_mul, mul_one] using hm
    · intro l hl
      simpa only [inv_one, one_mul, mul_one] using hl
    · intro x _
      exact ⟨0, OpenSubgroup.mem_top _⟩
    · intro J
      refine ⟨0, fun l _ => ?_⟩
      have he : ((1 : GeneralLinear 0 E) ^ (0 : ℕ))⁻¹ * l * (1 : GeneralLinear 0 E) ^ (0 : ℕ) = 1 :=
        Subsingleton.elim _ _
      rw [he]
      exact J.one_mem
  refine ⟨K, hK, hsub, hstable, 1, hcon, ?_⟩
  apply stableImageJacquetMap_levelPermutation_surjective hK hcon
    (B.leviSubgroup_le_normalizer_unipotentSubgroup E)
  exact ⟨0, fun s _ => by simp [stableImage, powerKernelSup, compressedAction_one]⟩

end RankZero

open Aubert.General.RationalPointFamily

set_option maxHeartbeats 1400000 in
/-- Dynamic uniform compression supplies the stable lifts for the full matrix trace
realization. The compact permutation representation is the only specialization of
the uniform compression premise used in positive rank. -/
theorem twistedJacquetTraceRealization_of_uniformCompression
    (hUniform : UniformCompressionStabilizationStatement.{v, v}) :
    TwistedJacquetTraceRealizationStatement.{u, v, z} := by
  intro F _ _ _ _ _ E _ _ _ _ _ σ l n hE
  have : Module.Finite F E := hE.1
  have : T2Space E := finiteAlgebra_t2Space F E
  let : MeasurableSpace (GeneralLinear n E) := borel _
  have : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  have := generalLinear_t2Space_of_finite F E n
  have := generalLinear_locallyCompactSpace_of_finite F E n
  have := generalLinear_totallyDisconnectedSpace_of_finite F E n
  intro B
  let : MeasurableSpace (B.Levi E) := borel _
  have : BorelSpace (B.Levi E) := ⟨rfl⟩
  have : ∀ i, T2Space (GeneralLinear (B.size i) E) :=
    fun i => generalLinear_t2Space_of_finite F E (B.size i)
  have : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) E) :=
    fun i => generalLinear_locallyCompactSpace_of_finite F E (B.size i)
  have : ∀ i, TotallyDisconnectedSpace (GeneralLinear (B.size i) E) :=
    fun i => generalLinear_totallyDisconnectedSpace_of_finite F E (B.size i)
  let : ValuativeRel E := LocalField.FiniteExtension.valuativeRel F E
  let : IsNonarchimedeanLocalField E := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
  let : ValuativeExtension F E := GaloisCohomology.Local.spectral_valuativeExtension F E
  have hσ (x : E) : ValuativeRel.valuation E (σ x) = ValuativeRel.valuation E x :=
    GaloisCohomology.Local.valuation_algEquiv_apply_of_isAlgebraic σ x
  intro μ _ ν _ f
  obtain ⟨φ, hφ⟩ := exists_matrix_trace_realization_of_compression B σ (by
    intro U hU
    cases n with
    | zero => exact rankZero_stable_basis B σ U hU
    | succ r =>
      obtain ⟨K, hK, hKU, hKσ, a, hc, ha⟩ := exists_stable_principal_contraction σ hσ B hU
      exact ⟨K, hK, hKU, hKσ, a, ha,
        stableImageJacquetMap_matrix_of_uniformCompression E hUniform B K hK a hc ha⟩)
    μ ν f
  exact ⟨φ, fun W _ _ ρ hρ _ A hJ => hφ W ρ hρ A hJ⟩

end Langlands.BaseChange
