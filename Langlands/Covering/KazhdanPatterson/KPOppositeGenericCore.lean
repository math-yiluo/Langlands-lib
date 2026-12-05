import Langlands.Covering.KazhdanPatterson.KPLeviJacquetCentralPolynomials
import Langlands.Covering.KazhdanPatterson.KPTorusRealPowerCharacter
import Langlands.Covering.KazhdanPatterson.KPLeviGeometricLemmaProof
import Langlands.Covering.KazhdanPatterson.KPLeviReductionEndomorphism
import Langlands.Covering.KazhdanPatterson.KPCoverParabolicReversal
import Langlands.Covering.KazhdanPatterson.KPFullLeviShape
import Langlands.Representation.Classification.MaximalConeExponents
import Langlands.Covering.KazhdanPatterson.KPBalancedTwistGrowth

/-! # Generic nonvanishing of `Hom(r_J i_I (ʷ⁻¹τ_s), τ_s)` in an unramified family -/

noncomputable section

open CategoryTheory Polynomial

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant permutation)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Aubert.General (conjugationFunctor conjugationEquiv)

attribute [local instance] trivialCoefficientAction

universe u

section CompactCharacter

/-- A character with open kernel and positive real values is trivial on every compact
subgroup. -/
theorem units_eq_one_of_mem_compactSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (χ : G →* ℂˣ) (hχ : IsOpen (χ.ker : Set G))
    (hpos : ∀ g, ∃ t : ℝ, 0 < t ∧ ((χ g : ℂˣ) : ℂ) = t) (K : Subgroup G)
    (hK : IsCompact (K : Set G)) {g : G} (hg : g ∈ K) : χ g = 1 := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let H : Subgroup K := (χ.comp K.subtype).ker
  have hH : IsOpen (H : Set K) := hχ.preimage continuous_subtype_val
  have : Finite (K ⧸ H) := Subgroup.quotient_finite_of_isOpen H hH
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hm := Subgroup.pow_index_mem H (⟨g, hg⟩ : K)
  have h1 : χ g ^ H.index = 1 := by
    rw [← map_pow]
    exact hm
  obtain ⟨t, ht, hgt⟩ := hpos g
  have h2 : ((χ g : ℂˣ) : ℂ) ^ H.index = 1 := by
    rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
  rw [hgt] at h2
  have h3 : t ^ H.index = 1 := by exact_mod_cast h2
  have ht1 : t = 1 := (pow_eq_one_iff_of_nonneg ht.le Subgroup.FiniteIndex.index_ne_zero).mp h3
  ext
  rw [hgt, ht1, Units.val_one, Complex.ofReal_one]

end CompactCharacter

section Unipotent

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- A character of `M̃_I` with open kernel and positive real values is trivial on the elements
of `M̃_I` lying in the lifted unipotent radical of any standard parabolic. -/
theorem kpLevi_character_eq_one_of_mem_unipotent {I Iw : Finset (Fin (r - 1))}
    (χ : kpStandardLevi σ I →* ℂˣ)
    (hχ : letI : TopologicalSpace σ.Extension := D.topology
      IsOpen (χ.ker : Set (kpStandardLevi σ I)))
    (hpos : ∀ g, ∃ t : ℝ, 0 < t ∧ ((χ g : ℂˣ) : ℂ) = t) (x : kpStandardLevi σ I)
    (hx : (x : σ.Extension) ∈ kpStandardUnipotent σ D hn Iw) : χ x = 1 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨K', hK', hsub⟩ := kpStandardUnipotent_isLimitOfCompactSubgroups σ D hn Iw
    {⟨x, hx⟩} isCompact_singleton
  let K : Subgroup (kpStandardLevi σ I) :=
    (K'.map (kpStandardUnipotent σ D hn Iw).subtype).comap (kpStandardLevi σ I).subtype
  have hK : IsCompact (K : Set (kpStandardLevi σ I)) := by
    rw [Subgroup.coe_comap, Subgroup.coe_map]
    exact (kpStandardLevi_isClosed σ D hn I).isClosedEmbedding_subtypeVal.isCompact_preimage
      (hK'.image continuous_subtype_val)
  exact units_eq_one_of_mem_compactSubgroup χ hχ hpos K hK
    ⟨⟨x, hx⟩, hsub (Set.mem_singleton _), rfl⟩

end Unipotent

section Diagonal

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

/-- The block real-power character is positive real valued. -/
theorem coveredLeviBlockRealPowerCharacter_pos (α : Fin B.length → ℝ)
    (x : leviPreimage B σ) :
    ∃ t : ℝ, 0 < t ∧ ((coveredLeviBlockRealPowerCharacter B σ α x : ℂˣ) : ℂ) = t :=
  ⟨_, Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos
    ((LocalField.residueNormalizedAbsoluteValue F).pos (Units.ne_zero _)) _,
    coe_coveredLeviBlockRealPowerCharacter B σ α x⟩

/-- On a lift of a diagonal matrix with entries `ϖ^{e_k}`, the block real-power character with
exponents `s · aᵢ` is `|ϖ|^{s ∑ₖ eₖ a_{i(k)}}`. -/
theorem coe_coveredLeviBlockRealPowerCharacter_of_zpow_diagonal (a : Fin B.length → ℤ)
    (s : ℝ) (ϖ : Fˣ) (e : Fin r → ℤ) (x : leviPreimage B σ)
    (hx : ∀ k l, projection σ x.val k l = if k = l then ((ϖ ^ e k : Fˣ) : F) else 0) :
    (coveredLeviBlockRealPowerCharacter B σ (fun i => s * (a i : ℝ)) x : ℂ) =
      ((LocalField.residueNormalizedAbsoluteValue F (ϖ : F) ^
        (s * ∑ k, (e k : ℝ) * (a (Geometric.blockIndex B k) : ℝ)) : ℝ) : ℂ) := by
  rw [coe_coveredLeviBlockRealPowerCharacter_of_diagonal B σ _ x (fun k => ϖ ^ e k) hx]
  congr 1
  have hu : 0 < LocalField.residueNormalizedAbsoluteValue F (ϖ : F) :=
    (LocalField.residueNormalizedAbsoluteValue F).pos (Units.ne_zero _)
  rw [Finset.mul_sum, Real.rpow_sum_of_pos hu]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, ← Real.rpow_intCast, ← Real.rpow_mul hu.le]
  congr 1
  ring

end Diagonal

section OpenPiece

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

set_option maxHeartbeats 1000000 in
/-- The piece of the geometric lemma for `r_J (i_I (ʷ⁻¹A))` indexed by a lift `g` of the same
permutation as `w` is isomorphic to `A`. -/
theorem kpOppositeOpenPiece_nonempty_iso {I J : Finset (Fin (r - 1))} (w : σ.Extension)
    (hc : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ w⁻¹⁻¹ * x * w⁻¹ ∈ kpStandardLevi σ J)
    (A : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J))
    {Iw Jw : Finset (Fin (r - 1))} (hIw : Iw ⊆ I) (hJw : Jw ⊆ J) (g : σ.Extension)
    (hgw : projection σ g = projection σ w)
    (hIwc : ∀ x : σ.Extension, x ∈ kpStandardLevi σ Iw ↔
      x ∈ kpStandardLevi σ I ∧ g * x * g⁻¹ ∈ kpStandardLevi σ J)
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ Jw ↔ g⁻¹ * x * g ∈ kpStandardLevi σ Iw) :
    letI : TopologicalSpace σ.Extension := D.topology
    Nonempty ((kpLeviInduction.{u, u} σ D hn hJw).obj ((conjugationFunctor g hg).obj
      ((kpLeviJacquet.{u, u} σ D hn hIw).obj ((conjugationFunctor w⁻¹ hc).obj A))) ≅ A) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have hκ : w * g⁻¹ ∈ Subgroup.center σ.Extension := σ.ker_projection_le_center (by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hgw, mul_inv_cancel])
  have hconj : ∀ x, w * (g⁻¹ * x * g) * w⁻¹ = x := by
    intro x
    have h := Subgroup.mem_center_iff.mp hκ x
    calc w * (g⁻¹ * x * g) * w⁻¹ = (w * g⁻¹) * x * (w * g⁻¹)⁻¹ := by group
      _ = x := by rw [← h]; group
  have hmem : ∀ x, g * x * g⁻¹ ∈ kpStandardLevi σ J ↔ w⁻¹⁻¹ * x * w⁻¹ ∈ kpStandardLevi σ J := by
    intro x
    rw [mem_kpStandardLevi, mem_kpStandardLevi]
    simp only [map_mul, map_inv, inv_inv, hgw]
  have hIwI : Iw = I := by
    apply eq_of_kpLevi_eq (R := F)
    intro h
    obtain ⟨x, rfl⟩ := projection_surjective σ h
    change x ∈ kpStandardLevi σ Iw ↔ x ∈ kpStandardLevi σ I
    rw [hIwc, hmem, ← hc, and_self]
  subst Iw
  have hJwJ : Jw = J := by
    apply eq_of_kpLevi_eq (R := F)
    intro h
    obtain ⟨x, rfl⟩ := projection_surjective σ h
    change x ∈ kpStandardLevi σ Jw ↔ x ∈ kpStandardLevi σ J
    rw [hg, hc, show w⁻¹⁻¹ * (g⁻¹ * x * g) * w⁻¹ = x by rw [inv_inv]; exact hconj x]
  subst Jw
  exact ⟨kpLeviInductionSelfIso σ hn D hJw _ ≪≫
    (conjugationFunctor g hg).mapIso (kpLeviJacquetSelfIso σ hn D hIw _) ≪≫
    SmoothRep.mkIso (Representation.Equiv.mk (LinearEquiv.refl ℂ A) fun x => by
      have hx : conjugationEquiv w⁻¹ hc (conjugationEquiv g hg x) = x := by
        apply Subtype.ext
        simp only [Aubert.General.conjugationEquiv_apply, inv_inv]
        exact hconj x
      ext v
      change A.representation (conjugationEquiv w⁻¹ hc (conjugationEquiv g hg x)) v =
        A.representation x v
      rw [hx])⟩

end OpenPiece

section Entries

variable {F : Type u} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

/-- Conjugating a lifted diagonal element first by the inverse of a lift of `π` and then by a
lift of the block reversal `w_B` permutes its diagonal entries by `(w_B π⁻¹)⁻¹`. -/
theorem projection_reversal_conj_entry (B : BlockShape r) (w g z : σ.Extension)
    (π : Equiv.Perm (Fin r)) (hw : projection σ w = B.reverseMatrix F)
    (hg : projection σ g = permutation r F π) (d : Fin r → F)
    (hz : ∀ k l, projection σ z k l = if k = l then d k else 0) (k l : Fin r) :
    projection σ (w⁻¹⁻¹ * (g⁻¹ * z * g) * w⁻¹) k l =
      if k = l then d ((B.reversePermutation * π⁻¹)⁻¹ k) else 0 := by
  have hw' : projection σ w = permutation r F B.reversePermutation := hw
  have he : projection σ (w⁻¹⁻¹ * (g⁻¹ * z * g) * w⁻¹) =
      permutation r F (B.reversePermutation * π⁻¹) * projection σ z *
        (permutation r F (B.reversePermutation * π⁻¹))⁻¹ := by
    simp only [map_mul, map_inv, inv_inv, hw', hg]
    group
  rw [he, GeneralLinear.permutation_conjugate_entry, hz]
  simp only [(B.reversePermutation * π⁻¹)⁻¹.injective.eq_iff]

end Entries

section Exponent

/-- If a permutation `τ` does not preserve the blocks of `B` and the block exponents `a` are
distinct, then `∑ₖ n a_{i(k)}² ≠ ∑ₖ n a_{i(τ⁻¹ k)} a_{i(k)}`. -/
theorem blockExponent_sum_sub_ne_zero {r : ℕ} (B : BlockShape r) (a : Fin B.length → ℤ)
    (ha : Function.Injective a) (n : ℕ) (hn0 : n ≠ 0) (τ : Equiv.Perm (Fin r))
    (hτ : τ ∉ Geometric.blockWeyl B) :
    (∑ k, ((a (Geometric.blockIndex B k) * n : ℤ) : ℝ) * (a (Geometric.blockIndex B k) : ℝ)) -
      ∑ k, ((a (Geometric.blockIndex B (τ⁻¹ k)) * n : ℤ) : ℝ) *
        (a (Geometric.blockIndex B k) : ℝ) ≠ 0 := by
  let c : Fin r → ℝ := fun k => (a (Geometric.blockIndex B k) : ℝ)
  have hex : ∃ k, c k ≠ c (τ⁻¹ k) := by
    by_contra h
    push Not at h
    apply hτ
    have hinv : τ⁻¹ ∈ Geometric.blockWeyl B := fun k => (ha (by
      have hk := h k
      simp only [c] at hk
      exact_mod_cast hk)).symm
    simpa using (Geometric.blockWeyl B).inv_mem hinv
  have hlt := sum_mul_perm_lt_sum_sq c τ⁻¹ hex
  have e : (∑ k, ((a (Geometric.blockIndex B k) * n : ℤ) : ℝ) *
        (a (Geometric.blockIndex B k) : ℝ)) -
      ∑ k, ((a (Geometric.blockIndex B (τ⁻¹ k)) * n : ℤ) : ℝ) *
        (a (Geometric.blockIndex B k) : ℝ) =
      (n : ℝ) * (∑ k, c k ^ 2 - ∑ k, c k * c (τ⁻¹ k)) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> push_cast [c] <;> ring
  rw [e]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hn0) (sub_ne_zero.mpr hlt.ne')

end Exponent

section IsoHelpers

/-- The underlying map of an isomorphism of smooth representations is injective. -/
theorem _root_.Langlands.SmoothRep.hom_injective_of_iso {H : Type u} [Group H]
    [TopologicalSpace H] {A B : SmoothRep.{0, u, u} ℂ H} (φ : A ≅ B) :
    Function.Injective (SmoothRep.hom φ.hom) := fun a b hab => by
  have key : ∀ x : A, SmoothRep.hom φ.inv (SmoothRep.hom φ.hom x) = x := fun x => by
    change SmoothRep.hom (φ.hom ≫ φ.inv) x = x
    rw [φ.hom_inv_id]
    rfl
  rw [← key a, ← key b, hab]

/-- The underlying maps of an isomorphism of smooth representations are inverse. -/
theorem _root_.Langlands.SmoothRep.hom_inv_apply_of_iso {H : Type u} [Group H]
    [TopologicalSpace H] {A B : SmoothRep.{0, u, u} ℂ H} (φ : A ≅ B) (v : B) :
    SmoothRep.hom φ.hom (SmoothRep.hom φ.inv v) = v := by
  change SmoothRep.hom (φ.inv ≫ φ.hom) v = v
  rw [φ.inv_hom_id]
  rfl

/-- `(u^{sY})⁻¹ (u^{sX} w) = w u^{s(X - Y)}` for `u > 0`. -/
theorem rpow_ratio_eq (u : ℝ) (hu : 0 < u) (s X Y : ℝ) (w : ℂ) :
    ((u ^ (s * Y) : ℝ) : ℂ)⁻¹ * (((u ^ (s * X) : ℝ) : ℂ) * w) =
      w * ((u ^ (s * (X - Y)) : ℝ) : ℂ) := by
  rw [mul_sub, Real.rpow_sub hu, Complex.ofReal_div]
  have : ((u ^ (s * Y) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hu _).ne'
  field_simp

end IsoHelpers

section Core

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

set_option maxHeartbeats 4000000 in
/-- Let `I, J` be root subsets with reverse block shapes, `w` a lift of the block reversal of
the shape of `J`, `τ` an irreducible smooth representation of `M̃_J`, and `a` injective integer
block exponents. For all but finitely many real `s`, with `τ_s = τ ⊗ ∏ᵢ |det|^{s aᵢ}`, there is
a nonzero intertwiner `r^G_J (i^G_I (ʷ⁻¹τ_s)) → τ_s`. -/
theorem kpOppositeLevi_genericHom (I J : Finset (Fin (r - 1)))
    (hI : kpRootShape r I = (kpRootShape r J).reverse) (w : σ.Extension)
    (hw : projection σ w = (kpRootShape r J).reverseMatrix F)
    (hc : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ w⁻¹⁻¹ * x * w⁻¹ ∈ kpStandardLevi σ J)
    (τ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J))
    (hτ : letI : TopologicalSpace σ.Extension := D.topology
      τ.IsIrreducible)
    (a : Fin (kpRootShape r J).length → ℤ) (ha : Function.Injective a) :
    letI : TopologicalSpace σ.Extension := D.topology
    {s : ℝ |
      let τs := SmoothRep.twist (G := kpStandardLevi σ J)
        (coveredLeviBlockRealPowerCharacter (kpRootShape r J) σ (fun i => s * (a i : ℝ)))
        (isOpen_ker_coveredLeviBlockRealPowerCharacter (kpRootShape r J) σ D
          (fun i => s * (a i : ℝ))) τ
      let K := (kpLeviJacquet.{u, u} σ D hn (Finset.subset_univ J)).obj
        ((kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)).obj
          ((conjugationFunctor w⁻¹ hc).obj τs))
      ¬ ∃ (f : K.representation.IntertwiningMap τs.representation) (v : K), f v ≠ 0}.Finite := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : TotallyDisconnectedSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  let : T2Space σ.Extension := D.t2Space
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : TotallyDisconnectedSpace σ.Extension := D.totallyDisconnectedSpace
  let : SigmaCompactSpace σ.Extension := kpExtension_sigmaCompactSpace σ D hn
  have hn0 : n ≠ 0 := by rintro rfl; exact hn Nat.cast_zero
  -- the central character of `τ`
  let T := kpParabolicTriple σ D hn (kpRootShape r J)
  let : LocallyCompactSpace (leviPreimage (kpRootShape r J) σ) := T.closed_M.locallyCompactSpace
  let : SigmaCompactSpace (leviPreimage (kpRootShape r J) σ) := T.closed_M.sigmaCompactSpace
  obtain ⟨ω, hω⟩ := (Renard.Smooth.centralCharacter.{u, u, u}
    (leviPreimage (kpRootShape r J) σ) (Subgroup.center (leviPreimage (kpRootShape r J) σ))
    le_rfl).1 τ τ.representation τ.isSmooth hτ
  -- the central element `z`, a lift of `diag(ϖ^{n aᵢ})`
  let L := LocalFieldData.ofInstances F
  let ϖ : Fˣ := L.uniformizerUnit
  let cU : Fin (kpRootShape r J).length → Fˣ := fun i => ϖ ^ (a i)
  let q := coveredLeviBlockProjection (kpRootShape r J) σ
  obtain ⟨x, hx⟩ := coveredLeviBlockProjection_surjective σ (kpRootShape r J)
    ((kpRootShape r J).blockScalarLevi F cU)
  have hxc : q x ∈ Subgroup.center ((kpRootShape r J).Levi F) := by
    rw [show q x = _ from hx, Subgroup.center_pi, Subgroup.mem_pi]
    intro i _
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    exact ⟨cU i, rfl⟩
  let z : Subgroup.center (leviPreimage (kpRootShape r J) σ) :=
    ⟨x ^ n, pow_mem_center_of_coveredLeviBlockProjection_mem_center σ (kpRootShape r J) x hxc⟩
  have hzq : q z.val = (kpRootShape r J).blockScalarLevi F (cU ^ n) := by
    change q (x ^ n) = _
    rw [map_pow, show q x = _ from hx, map_pow]
  have hzp : projection σ z.val.val = (kpRootShape r J).blockScalar F (cU ^ n) := by
    rw [← leviEmbedding_coveredLeviBlockProjection (kpRootShape r J) σ z.val, hzq]
    rfl
  let z₀ : σ.Extension := z.val.val
  let bI := Geometric.blockIndex (kpRootShape r J)
  let ez : Fin r → ℤ := fun k => a (bI k) * n
  have hz₀ : ∀ k l, projection σ z₀ k l = if k = l then ((ϖ ^ ez k : Fˣ) : F) else 0 := by
    intro k l
    rw [hzp]
    change (kpRootShape r J).leviEmbedding F ((kpRootShape r J).blockScalarLevi F (cU ^ n)) k l = _
    rw [GeneralLinear.BlockShape.leviEmbedding_blockScalarLevi_apply]
    split_ifs
    · simp only [Pi.pow_apply, cU, ez, zpow_mul, zpow_natCast]
      rfl
    · rfl
  have hz₀e : z₀ ∈ kpStandardLevi σ ∅ := by
    rw [mem_kpStandardLevi, mem_kpLevi_iff]
    intro k l hkl
    rw [hz₀]
    split_ifs with h
    · exact absurd (by rw [h]) hkl
    · rfl
  have hzc : ∀ m ∈ kpStandardLevi σ J, Commute z₀ m := fun m hm =>
    (congrArg Subtype.val (Subgroup.mem_center_iff.mp z.2 ⟨m, hm⟩)).symm
  -- the absolute value of the uniformizer
  let uabs : ℝ := LocalField.residueNormalizedAbsoluteValue F (ϖ : F)
  have hu0 : 0 < uabs := (LocalField.residueNormalizedAbsoluteValue F).pos (Units.ne_zero _)
  have hu1 : uabs < 1 := by
    have hcard : (1 : ℝ) < (L.residueCardinality : ℝ) := by
      exact_mod_cast L.residueCardinality_gt_one
    have hπabs : L.normalizedAbs (L.uniformizerUnit : F) < 1 := by
      rw [L.uniformizerUnit_val, L.normalizedAbs_uniformizer, zpow_neg_one]
      exact (inv_lt_one_of_one_lt₀ hcard)
    have hπ : LocalField.residueNormalizedAbsoluteValue F (L.uniformizerUnit : F) =
        L.normalizedAbs (L.uniformizerUnit : F) := by
      have ho : FML.ord F (L.uniformizerUnit : F) =
          (L.ord (L.uniformizerUnit : F) : WithTop ℤ) :=
        FML.ord_of_ne_zero F L.uniformizerUnit.ne_zero
      rw [L.normalizedAbs_of_ne_zero L.uniformizerUnit.ne_zero]
      exact LocalField.residueNormalizedAbsoluteValue_of_ord_eq F ho
    change LocalField.residueNormalizedAbsoluteValue F (L.uniformizerUnit : F) < 1
    rw [hπ]
    exact hπabs
  -- the characters
  let χ : ℝ → (kpStandardLevi σ J →* ℂˣ) := fun s =>
    coveredLeviBlockRealPowerCharacter (kpRootShape r J) σ (fun i => s * (a i : ℝ))
  have hχ : ∀ s, IsOpen ((χ s).ker : Set (kpStandardLevi σ J)) := fun s =>
    isOpen_ker_coveredLeviBlockRealPowerCharacter (kpRootShape r J) σ D (fun i => s * (a i : ℝ))
  let cE := conjugationEquiv w⁻¹ hc
  let ψ : ℝ → (kpStandardLevi σ I →* ℂˣ) := fun s => (χ s).comp cE.toMonoidHom
  have hψ : ∀ s, IsOpen ((ψ s).ker : Set (kpStandardLevi σ I)) := fun s =>
    (hχ s).preimage cE.continuous
  have hψpos : ∀ s g, ∃ t : ℝ, 0 < t ∧ ((ψ s g : ℂˣ) : ℂ) = t := fun s g =>
    coveredLeviBlockRealPowerCharacter_pos (kpRootShape r J) σ _ (cE g)
  -- the untwisted conjugate and annihilating polynomials on its Jacquet modules
  let ρ₀ := (conjugationFunctor w⁻¹ hc).obj τ
  have hρ₀ : ρ₀.IsIrreducible := (isIrreducible_conjugationFunctor_obj_iff w⁻¹ hc τ).mpr hτ
  let yd : Equiv.Perm (Fin r) → σ.Extension := fun π =>
    (kpPermutationLift σ π)⁻¹ * z₀ * kpPermutationLift σ π
  have hydE : ∀ π, yd π ∈ kpStandardLevi σ ∅ := by
    intro π
    refine mem_kpStandardLevi_empty_of_conj (σ := σ) (g := (kpPermutationLift σ π)⁻¹)
      (w := π⁻¹) (by rw [map_inv, projection_kpPermutationLift, map_inv]) ?_
    have : ((kpPermutationLift σ π)⁻¹)⁻¹ * yd π * (kpPermutationLift σ π)⁻¹ = z₀ := by
      simp only [yd]
      group
    rw [this]
    exact hz₀e
  have hP : ∀ d : Finset (Fin (r - 1)) × Equiv.Perm (Fin r), ∃ P : ℂ[X], P.Monic ∧
      ∀ (hd : d.1 ⊆ I) (hy : yd d.2 ∈ kpStandardLevi σ ∅),
        (∀ m ∈ kpStandardLevi σ d.1, Commute (yd d.2) m) →
        aeval (((kpLeviJacquet.{u, u} σ D hn hd).obj ρ₀).representation
          ⟨yd d.2, kpStandardLevi_mono σ (Finset.empty_subset _) hy⟩) P = 0 := by
    intro d
    by_cases h : d.1 ⊆ I ∧ yd d.2 ∈ kpStandardLevi σ ∅ ∧
        ∀ m ∈ kpStandardLevi σ d.1, Commute (yd d.2) m
    · obtain ⟨hd, hy, hyc⟩ := h
      obtain ⟨P, hPm, hPk⟩ :=
        kpLeviJacquet_exists_monic_aeval_eq_zero σ D hn hd ρ₀ hρ₀ (yd d.2) hy hyc
      exact ⟨P, hPm, fun _ _ _ => hPk⟩
    · exact ⟨1, monic_one, fun hd hy hyc => absurd ⟨hd, hy, hyc⟩ h⟩
  choose P hPm hPk using hP
  -- the exponents
  let rev := (kpRootShape r J).reversePermutation
  let ey : Equiv.Perm (Fin r) → Fin r → ℤ := fun π k => ez ((rev * π⁻¹)⁻¹ k)
  let Md : Equiv.Perm (Fin r) → ℝ := fun π =>
    (∑ k, (ez k : ℝ) * (a (bI k) : ℝ)) - ∑ k, (ey π k : ℝ) * (a (bI k) : ℝ)
  -- the exceptional set
  let S : Set ℝ := ⋃ d : Finset (Fin (r - 1)) × Equiv.Perm (Fin r),
    {s | Md d.2 ≠ 0 ∧ (P d).eval ((ω z : ℂ) * ((uabs ^ (s * Md d.2) : ℝ) : ℂ)) = 0}
  have hS : S.Finite := by
    refine Set.finite_iUnion fun d => ?_
    by_cases hM : Md d.2 = 0
    · simp [hM]
    · refine (Set.Finite.preimage (f := fun s : ℝ =>
          (ω z : ℂ) * ((uabs ^ (s * Md d.2) : ℝ) : ℂ)) ?_
          (Polynomial.finite_setOfPred_isRoot (hPm d).ne_zero)).subset fun s hs => hs.2
      intro s _ t _ hst
      have h1 := mul_left_cancel₀ (Units.ne_zero (ω z)) hst
      have h2 : uabs ^ (s * Md d.2) = uabs ^ (t * Md d.2) := Complex.ofReal_injective h1
      have h3 := congrArg Real.log h2
      rw [Real.log_rpow hu0, Real.log_rpow hu0] at h3
      have hlog : Real.log uabs ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hu0 hu1.ne
      exact mul_right_cancel₀ hM (mul_right_cancel₀ hlog h3)
  refine hS.subset fun s hs => ?_
  by_contra hsS
  have hgood : ∀ d : Finset (Fin (r - 1)) × Equiv.Perm (Fin r), Md d.2 ≠ 0 →
      (P d).eval ((ω z : ℂ) * ((uabs ^ (s * Md d.2) : ℝ) : ℂ)) ≠ 0 :=
    fun d hM h0 => hsS (Set.mem_iUnion.mpr ⟨d, hM, h0⟩)
  apply hs
  -- the geometric lemma for `τ_s`
  let τs := τ.twist (χ s) (hχ s)
  let ρs := (conjugationFunctor w⁻¹ hc).obj τs
  obtain ⟨m, filt, e, hpieces⟩ := kpLeviGeometricLemma F r n σ D hn I J Finset.univ
    (Finset.subset_univ I) (Finset.subset_univ J) ρs
  choose Iw Jw hIw hJw g hgK hgproj hIwc hg hiso using hpieces
  -- the open piece
  have hrevmin : Geometric.IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) rev := by
    rw [hI]
    exact reversePermutation_isMinimalRepresentative_reverse (kpRootShape r J)
  have hrevK : rev ∈ Geometric.blockWeyl (kpRootShape r Finset.univ) := fun k => by
    have h1 := kpRootShape_univ_length (r := r) k.pos
    apply Fin.ext
    have h2 := (Geometric.blockIndex (kpRootShape r Finset.univ) (rev k)).isLt
    have h3 := (Geometric.blockIndex (kpRootShape r Finset.univ) k).isLt
    omega
  let R0 : KPLeviMinimalReps I J Finset.univ := ⟨rev, hrevmin, hrevK⟩
  let j₀ := e.symm R0
  have hej₀ : (e j₀).val = rev := by
    change (e (e.symm R0)).val = rev
    rw [Equiv.apply_symm_apply]
  have hgw₀ : projection σ (g j₀) = projection σ w := by
    rw [hgproj j₀, hej₀, hw]
    rfl
  obtain ⟨Θ₁⟩ := hiso j₀
  obtain ⟨Θ₂⟩ := kpOppositeOpenPiece_nonempty_iso σ D hn w hc τs (hIw j₀) (hJw j₀) (g j₀) hgw₀
    (hIwc j₀) (hg j₀)
  let Θ := Θ₁ ≪≫ Θ₂
  -- the scalar of `z` on `τ_s`
  let z' : kpStandardLevi σ J := z.val
  have hz' : ∀ g' : kpStandardLevi σ J, z' * g' = g' * z' := fun g' =>
    (Subgroup.mem_center_iff.mp z.2 g').symm
  let c : ℂ := ((χ s z' : ℂˣ) : ℂ) * (ω z : ℂ)
  have hzτ : ∀ v, τs.representation z' v = c • v := by
    intro v
    change ((χ s z' : ℂˣ) : ℂ) • τ.representation z' v = c • v
    rw [show τ.representation z' v = (ω z : ℂ) • v from hω z v, smul_smul]
  -- the polynomials on the other pieces
  have hyI : ∀ π, yd π ∈ kpStandardLevi σ I := fun π =>
    kpStandardLevi_mono σ (Finset.empty_subset I) (hydE π)
  let p : Fin m → ℂ[X] := fun j =>
    (P (Iw j, (e j).val)).comp (C ((ψ s ⟨yd (e j).val, hyI _⟩ : ℂˣ) : ℂ)⁻¹ * X)
  have hyd_eq : ∀ j, (g j)⁻¹ * z₀ * g j = yd (e j).val := by
    intro j
    have hκ : (kpPermutationLift σ (e j).val)⁻¹ * g j ∈ Subgroup.center σ.Extension :=
      σ.ker_projection_le_center (by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hgproj j, projection_kpPermutationLift,
          inv_mul_cancel])
    have h := Subgroup.mem_center_iff.mp hκ (yd (e j).val)
    calc (g j)⁻¹ * z₀ * g j = ((kpPermutationLift σ (e j).val)⁻¹ * g j)⁻¹ *
          (yd (e j).val * ((kpPermutationLift σ (e j).val)⁻¹ * g j)) := by
            simp only [yd]
            group
      _ = yd (e j).val := by
            rw [h]
            group
  have hcomm : ∀ j, ∀ m' ∈ kpStandardLevi σ (Iw j), Commute (yd (e j).val) m' := by
    intro j m' hm
    rw [← hyd_eq j]
    have hmJ := ((hIwc j m').mp hm).2
    have h := (hzc _ hmJ).eq
    show (g j)⁻¹ * z₀ * g j * m' = m' * ((g j)⁻¹ * z₀ * g j)
    calc (g j)⁻¹ * z₀ * g j * m' = (g j)⁻¹ * (z₀ * (g j * m' * (g j)⁻¹)) * g j := by group
      _ = (g j)⁻¹ * ((g j * m' * (g j)⁻¹) * z₀) * g j := by rw [h]
      _ = m' * ((g j)⁻¹ * z₀ * g j) := by group
  have hp : ∀ j, j ≠ j₀ → aeval ((filt.gradedRepresentation j).ρ z') (p j) = 0 := by
    intro j _
    obtain ⟨Θj⟩ := hiso j
    refine CentralEigenspaceSplitting.aeval_eq_zero_of_injective_linearMap
      (SmoothRep.hom Θj.hom).toLinearMap (SmoothRep.hom_injective_of_iso Θj) _ _
      (fun v => Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom Θj.hom) z' v)
      _ ?_
    have hz₀Jw : z₀ ∈ kpStandardLevi σ (Jw j) :=
      kpStandardLevi_mono σ (Finset.empty_subset _) hz₀e
    have hydIw : yd (e j).val ∈ kpStandardLevi σ (Iw j) :=
      kpStandardLevi_mono σ (Finset.empty_subset _) (hydE _)
    refine kpLeviInduction_aeval_eq_zero σ D hn (hJw j) _ z₀ hz₀Jw hzc (p j) ?_
    change aeval (((kpLeviJacquet.{u, u} σ D hn (hIw j)).obj ρs).representation
      (conjugationEquiv (g j) (hg j) ⟨z₀, hz₀Jw⟩)) (p j) = 0
    have hyeq : conjugationEquiv (g j) (hg j) ⟨z₀, hz₀Jw⟩ = ⟨yd (e j).val, hydIw⟩ :=
      Subtype.ext (by rw [Aubert.General.conjugationEquiv_apply]; exact hyd_eq j)
    rw [hyeq]
    exact kpLeviJacquet_twist_aeval_eq_zero σ D hn (hIw j) ρ₀ (ψ s) (hψ s)
      (fun x hx => kpLevi_character_eq_one_of_mem_unipotent σ D hn (ψ s) (hψ s) (hψpos s) x hx)
      ⟨yd (e j).val, hydIw⟩ (P (Iw j, (e j).val))
      (hPk (Iw j, (e j).val) (hIw j) (hydE _) (hcomm j))
  -- the values of the polynomials at the scalar of `z` on `τ_s`
  have hval : ∀ π (hy : yd π ∈ kpStandardLevi σ I),
      ((ψ s ⟨yd π, hy⟩ : ℂˣ) : ℂ)⁻¹ * c = (ω z : ℂ) * ((uabs ^ (s * Md π) : ℝ) : ℂ) := by
    intro π hy
    have h1 : ((ψ s ⟨yd π, hy⟩ : ℂˣ) : ℂ) =
        ((uabs ^ (s * ∑ k, (ey π k : ℝ) * (a (bI k) : ℝ)) : ℝ) : ℂ) :=
      coe_coveredLeviBlockRealPowerCharacter_of_zpow_diagonal (kpRootShape r J) σ a s ϖ (ey π)
        (cE ⟨yd π, hy⟩) (fun k l => projection_reversal_conj_entry σ (kpRootShape r J) w
          (kpPermutationLift σ π) z₀ π hw (projection_kpPermutationLift σ π) _ hz₀ k l)
    have h2 : ((χ s z' : ℂˣ) : ℂ) =
        ((uabs ^ (s * ∑ k, (ez k : ℝ) * (a (bI k) : ℝ)) : ℝ) : ℂ) :=
      coe_coveredLeviBlockRealPowerCharacter_of_zpow_diagonal (kpRootShape r J) σ a s ϖ ez
        z.val hz₀
    simp only [c]
    rw [h1, h2]
    exact rpow_ratio_eq uabs hu0 s _ _ _
  have hMne : ∀ j, j ≠ j₀ → Md (e j).val ≠ 0 := by
    intro j hj
    have hne : (e j).val ≠ rev := fun h => hj (e.injective (Subtype.ext (h.trans hej₀.symm)))
    refine blockExponent_sum_sub_ne_zero (kpRootShape r J) a ha n hn0 (rev * (e j).val⁻¹)
      fun hW => hne ?_
    refine eq_reversePermutation_of_mul_inv_mem_blockWeyl (kpRootShape r J) ?_ hW
    rw [← hI]
    exact (e j).property.1
  have hcne : ∀ j, j ≠ j₀ → (p j).eval c ≠ 0 := by
    intro j hj
    simp only [p, eval_comp, eval_mul, eval_C, eval_X]
    rw [hval]
    exact hgood (Iw j, (e j).val) (hMne j hj)
  have hQ : ∀ q', (filt.gradedRepresentation j₀).ρ z' q' = c • q' := fun q' =>
    SmoothRep.apply_eq_smul_of_iso Θ z' c hzτ q'
  let : τ.representation.IsIrreducible := hτ
  let : Nontrivial τ := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (kpStandardLevi σ J))
    τ.representation.asModule
  have hne : ∃ q' : filt.gradedRepresentation j₀, q' ≠ 0 := by
    obtain ⟨v0, hv0⟩ := exists_ne (0 : τ)
    refine ⟨SmoothRep.hom Θ.inv v0, fun h => hv0 ?_⟩
    have := congrArg (SmoothRep.hom Θ.hom) h
    rw [SmoothRep.hom_inv_apply_of_iso Θ] at this
    exact this.trans (map_zero _)
  obtain ⟨ψA, v, hv⟩ := CentralEigenspaceSplitting.exists_gradedMap_ne_zero filt z' hz' j₀ p c
    hp hcne hQ hne
  refine ⟨(SmoothRep.hom Θ.hom).comp ψA, v, fun h => hv ?_⟩
  apply SmoothRep.hom_injective_of_iso Θ
  exact h.trans (map_zero _).symm

end Core

end Langlands.KazhdanPatterson
