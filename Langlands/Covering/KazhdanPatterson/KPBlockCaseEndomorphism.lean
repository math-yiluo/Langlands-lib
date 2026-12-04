import Langlands.Covering.KazhdanPatterson.KPBlockKeyStep
import Langlands.Covering.KazhdanPatterson.CoverParabolicStagesProof
import Langlands.Covering.KazhdanPatterson.CoverLeviInductionHom
import Langlands.Representation.Filtration.CentralDifferenceChain
import Langlands.Representation.Filtration.CentralCharacterHom
import Langlands.Representation.Aubert.General.GeometricFullLeviTerm
import Langlands.Representation.Aubert.General.InductionCentralCharacter

/-! # Endomorphisms of block-case principal series of covered standard Levis

Let `M̃_L` be a covered standard Levi and `τ` a nonzero finite-dimensional genuine smooth
representation of the covered torus. Suppose its power-section character is invariant under the
Weyl group of `L` and trivial on the coroots of the roots in `L`, every Weyl conjugate of `τ` by
`W_L` is isomorphic to `τ`, and the endomorphisms of `τ` have rank at most one. Then the
endomorphisms of `i^L_∅ τ` have rank at most one. The proof removes the last root of `L` and
applies the chain bound of `CentralDifferenceChain` to `r^L_J i^L_∅ τ`, `J = L \ {t₀}`, with the
adjacent grades of `KPBlockKeyStep`. -/

open CategoryTheory

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

section Commutator

variable {G : Type*} [Group G]

/-- If `y x = a x y` with `a` central, then `y ^ k x = a ^ k x y ^ k`. -/
theorem pow_mul_eq_of_mul_eq {x y a : G} (ha : a ∈ Subgroup.center G)
    (hyx : y * x = a * x * y) (k : ℕ) : y ^ k * x = a ^ k * x * y ^ k := by
  have hac : ∀ g : G, g * a = a * g := fun g => Subgroup.mem_center_iff.mp ha g
  induction k with
  | zero => simp
  | succ k ih =>
    calc y ^ (k + 1) * x = y ^ k * (y * x) := by rw [pow_succ, mul_assoc]
      _ = y ^ k * a * (x * y) := by rw [hyx]; simp only [mul_assoc]
      _ = a * (y ^ k * x) * y := by rw [hac (y ^ k)]; simp only [mul_assoc]
      _ = a ^ (k + 1) * x * y ^ (k + 1) := by
        rw [ih, pow_succ' a k, pow_succ y k]; simp only [mul_assoc]

/-- If `y x = a x y` with `a` central and `a ^ k = 1`, then `y ^ k` commutes with `x`. -/
theorem commute_pow_of_mul_eq {x y a : G} (ha : a ∈ Subgroup.center G)
    (hyx : y * x = a * x * y) {k : ℕ} (hk : a ^ k = 1) : Commute (y ^ k) x := by
  have h := pow_mul_eq_of_mul_eq ha hyx k
  rw [hk, one_mul] at h
  exact h

end Commutator

section BlockScalar

open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GeneralLinear.Iwasawa (diagonalUnits)

variable {F : Type*} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

/-- A diagonal matrix constant on the blocks of `J` commutes with the standard Levi of `J`. -/
theorem diagonalUnits_commute_of_mem_kpLevi (J : Finset (Fin (r - 1))) (d : Fin r → Fˣ)
    (hd : ∀ a b, kpBlock J a = kpBlock J b → d a = d b) {g : GeneralLinear r F}
    (hg : g ∈ (kpRootShape r J).leviSubgroup F) : Commute (diagonalUnits d) g := by
  rw [mem_kpLevi_iff] at hg
  apply Units.ext
  ext a b
  simp only [Units.val_mul, GeneralLinear.Iwasawa.diagonalUnits_val, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  by_cases hab : kpBlock J a = kpBlock J b
  · rw [hd a b hab]; ring
  · rw [hg a b hab]; ring

/-- The power section `s(diag(d^n))` of a tuple `d` constant on the blocks of `J` commutes with the
covered standard Levi `M̃_J`. -/
theorem sectionMap_diagonalUnits_pow_commute (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (J : Finset (Fin (r - 1))) (d : Fin r → Fˣ)
    (hd : ∀ a b, kpBlock J a = kpBlock J b → d a = d b) {x : σ.Extension}
    (hx : x ∈ kpStandardLevi σ J) :
    Commute (sectionMap σ (diagonalUnits (d ^ n))) x := by
  set y := sectionMap σ (diagonalUnits d) with hy
  set a := y * x * y⁻¹ * x⁻¹ with ha_def
  have hker : a ∈ (projection σ).ker := by
    rw [MonoidHom.mem_ker]
    have hc := diagonalUnits_commute_of_mem_kpLevi J d hd hx
    simp only [a, y, map_mul, map_inv, NormalizedTwoCocycle.Extension.projection_sectionMap]
    rw [hc.eq]
    group
  have ha : a ∈ Subgroup.center σ.Extension := σ.ker_projection_le_center hker
  have han : a ^ n = 1 := σ.ker_projection_pow n hA a hker
  have hyx : y * x = a * x * y := by simp only [a]; group
  have hcomm := commute_pow_of_mul_eq ha hyx han
  have hpow : sectionMap σ (diagonalUnits (d ^ n)) =
      (inl σ (∏ j ∈ Finset.range n, σ (diagonalUnits d ^ j, diagonalUnits d)))⁻¹ * y ^ n := by
    rw [hy, sectionMap_pow σ (diagonalUnits d) n, map_pow]
    group
  rw [hpow]
  have hinl : Commute (inl σ (∏ j ∈ Finset.range n, σ (diagonalUnits d ^ j, diagonalUnits d))) x :=
    (Subgroup.mem_center_iff.mp (σ.inl_mem_center _) x).symm
  exact hinl.inv_left.mul_left hcomm

end BlockScalar

section LeviCentral

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {M Q L N : Subgroup G}

/-- An element of the inducing Levi that commutes with the ambient Levi `M` and acts on the
inducing representation by a scalar acts on its normalized induction by the same scalar. -/
theorem leviNormalizedInduction_apply_of_commute (hM : IsClosed (M : Set G)) (hLM : L ≤ M)
    (h : Aubert.General.IsSemidirectDecomposition (Q.subgroupOf M) (L.subgroupOf M)
      (N.subgroupOf M))
    (hN : IsClosed (N : Set G)) (A : SmoothRep.{0, uG, uV} ℂ L) (z : G) (hzL : z ∈ L)
    (hz : ∀ m ∈ M, Commute z m) (c : ℂ)
    (hA : ∀ v, A.representation ⟨z, hzL⟩ v = c • v)
    (f : (Aubert.General.leviNormalizedInductionFunctor hM hLM h hN).obj A) :
    ((Aubert.General.leviNormalizedInductionFunctor hM hLM h hN).obj A).representation
      ⟨z, hLM hzL⟩ f = c • f := by
  let := hM.locallyCompactSpace
  have hNM : IsClosed ((N.subgroupOf M : Subgroup M) : Set M) :=
    hN.preimage continuous_subtype_val
  let A' := (SmoothRep.pullbackFunctor (Aubert.General.subgroupOfContinuousEquiv hLM)).obj A
  let zM : M := ⟨z, hLM hzL⟩
  have hzc : zM ∈ Subgroup.center M :=
    Subgroup.mem_center_iff.mpr fun m => Subtype.ext (hz m m.2).eq.symm
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change Induction.eval (Q.subgroupOf M) (Aubert.General.inducingRepresentation h hNM A') f
      (x * zM) =
    c • Induction.eval (Q.subgroupOf M) (Aubert.General.inducingRepresentation h hNM A') f x
  rw [show x * zM = zM * x from Subgroup.mem_center_iff.mp hzc x]
  let mL : L.subgroupOf M := ⟨zM, hzL⟩
  let p : Q.subgroupOf M := ⟨zM, h.levi_le mL.2⟩
  change Induction.eval (Q.subgroupOf M) (Aubert.General.inducingRepresentation h hNM A') f
      ((p : M) * x) = _
  rw [Aubert.General.normalizedInductionFunctor_covariant h hNM A' f p x,
    Aubert.General.closedHalfCharacter_eq_one_of_mem_center (N.subgroupOf M) (Q.subgroupOf M)
      hNM h.le_normalizer p hzc, Units.val_one, one_smul]
  rw [show h.projection p = mL from h.projection_levi mL]
  exact hA _

end LeviCentral

section KPCentral

open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GeneralLinear.Iwasawa (diagonalUnits)

universe u uV

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (D : LocalSplitData (projection σ))

/-- An element of `M̃_I` commuting with `M̃_K` and acting by a scalar on `ρ` acts by the same
scalar on `i^K_I ρ`. -/
theorem kpLeviInduction_apply_of_commute {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K)
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, uV} ℂ (kpStandardLevi σ I))
    (z : σ.Extension) (hzI : z ∈ kpStandardLevi σ I)
    (hz : ∀ m ∈ kpStandardLevi σ K, Commute z m) (c : ℂ)
    (hρ : letI : TopologicalSpace σ.Extension := D.topology
      ∀ v, ρ.representation ⟨z, hzI⟩ v = c • v)
    (f : letI : TopologicalSpace σ.Extension := D.topology
      (kpLeviInduction.{u, uV} σ D hn hIK).obj ρ) :
    letI : TopologicalSpace σ.Extension := D.topology
    ((kpLeviInduction.{u, uV} σ D hn hIK).obj ρ).representation
      ⟨z, kpStandardLevi_mono σ hIK hzI⟩ f = c • f := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  exact leviNormalizedInduction_apply_of_commute (kpStandardLevi_isClosed σ D hn K)
    (kpStandardLevi_mono σ hIK) (kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK)
    (kpStandardUnipotent_isClosed σ D hn I) ρ z hzI hz c hρ f

/-- Induction of a conjugate of `τ` from `M̃_B` with `B = ∅` is isomorphic to the induction of
`τ` when the conjugate of `τ` on `M̃_∅` is isomorphic to `τ`. -/
theorem nonempty_kpLeviInduction_conj_iso {B J : Finset (Fin (r - 1))} (hB : B = ∅)
    (hBJ : B ⊆ J) (g : σ.Extension)
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ B ↔ g⁻¹ * x * g ∈ kpStandardLevi σ ∅)
    (τ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, uV} ℂ (kpStandardLevi σ ∅))
    (hτ : letI : TopologicalSpace σ.Extension := D.topology
      ∀ hg' : (∀ x : σ.Extension, x ∈ kpStandardLevi σ ∅ ↔ g⁻¹ * x * g ∈ kpStandardLevi σ ∅),
        Nonempty ((Aubert.General.conjugationFunctor g hg').obj τ ≅ τ)) :
    letI : TopologicalSpace σ.Extension := D.topology
    Nonempty ((kpLeviInduction.{u, uV} σ D hn hBJ).obj
        ((Aubert.General.conjugationFunctor g hg).obj τ) ≅
      (kpLeviInduction.{u, uV} σ D hn (Finset.empty_subset J)).obj τ) := by
  let : TopologicalSpace σ.Extension := D.topology
  subst hB
  obtain ⟨e⟩ := hτ hg
  exact ⟨(kpLeviInduction.{u, uV} σ D hn hBJ).mapIso e⟩

end KPCentral

section ScalarRank

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

/-- If the endomorphisms of a representation form a space of rank at most one, every
endomorphism is a scalar. -/
theorem exists_smul_of_rank_le_one (ρ : Representation k G V)
    (h : Module.rank k (ρ.IntertwiningMap ρ) ≤ 1) (f : ρ.IntertwiningMap ρ) :
    ∃ c : k, ∀ x, f x = c • x := by
  obtain ⟨v₀, hv₀⟩ := rank_le_one_iff.mp h
  obtain ⟨a, ha⟩ := hv₀ (Representation.IntertwiningMap.id ρ)
  obtain ⟨b, hb⟩ := hv₀ f
  have hx : ∀ x, a • v₀ x = x := fun x => congrArg (fun φ => φ x) ha
  have hf : ∀ x, b • v₀ x = f x := fun x => congrArg (fun φ => φ x) hb
  by_cases ha0 : a = 0
  · refine ⟨0, fun x => ?_⟩
    have hx0 : x = 0 := by rw [← hx x, ha0, zero_smul]
    rw [hx0, map_zero, smul_zero]
  · refine ⟨b / a, fun x => ?_⟩
    calc f x = b • v₀ x := (hf x).symm
      _ = (b / a) • (a • v₀ x) := by rw [smul_smul, div_mul_cancel₀ _ ha0]
      _ = (b / a) • x := by rw [hx x]

/-- Conversely, if every endomorphism is a scalar, the endomorphisms have rank at most one. -/
theorem rank_le_one_of_forall_smul (ρ : Representation k G V)
    (h : ∀ f : ρ.IntertwiningMap ρ, ∃ c : k, ∀ x, f x = c • x) :
    Module.rank k (ρ.IntertwiningMap ρ) ≤ 1 := by
  refine rank_le_one_iff.mpr ⟨Representation.IntertwiningMap.id ρ, fun f => ?_⟩
  obtain ⟨c, hc⟩ := h f
  exact ⟨c, Representation.IntertwiningMap.ext (LinearMap.ext fun x => (hc x).symm)⟩

/-- Postcomposition with an equivariant linear equivalence. -/
def intertwiningMapCongrRight {W W' : Type*} [AddCommGroup W] [Module k W] [AddCommGroup W']
    [Module k W'] (ρ : Representation k G V) {τ : Representation k G W}
    {τ' : Representation k G W'} (e : τ.Equiv τ') :
    ρ.IntertwiningMap τ ≃ₗ[k] ρ.IntertwiningMap τ' where
  toFun f := e.toIntertwiningMap.comp f
  invFun f := e.symm.toIntertwiningMap.comp f
  map_add' f g := by ext v; simp
  map_smul' a f := by ext v; simp
  left_inv f := by
    ext v
    change e.symm (e (f v)) = f v
    rw [Representation.Equiv.symm_apply_apply]
  right_inv f := by
    ext v
    change e (e.symm (f v)) = f v
    rw [Representation.Equiv.apply_symm_apply]

end ScalarRank

section BlockCase

open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GeneralLinear.Iwasawa (diagonalUnits)

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (D : LocalSplitData (projection σ))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)
  (ε : rootsOfUnity n F →* ℂˣ) (hε : Function.Injective ε)

/-- A nonarchimedean local field has a unit of normalized valuation `exp (-1)`. -/
theorem exists_uniformizer_unit :
    ∃ η : Fˣ, (LocalFieldData.ofInstances F).discreteValuation (η : F) = WithZero.exp (-1) := by
  have hu := (LocalFieldData.ofInstances F).discreteValuation_uniformizer
  have hne : (LocalFieldData.ofInstances F).uniformizer ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hu
    exact WithZero.zero_ne_coe hu
  exact ⟨Units.mk0 _ hne, hu⟩

set_option maxHeartbeats 4000000 in
include hA hσ hskew hrad hε in
/-- **Block-case step.** Let `t₀ ∈ L` be the last root of its `L`-block and `J = L \ {t₀}`. If the
endomorphisms of `i^J_∅ τ` are scalars, so are those of `i^L_∅ τ`. -/
theorem kpBlockCase_rank_le_one_of_erase (L : Finset (Fin (r - 1))) (t₀ : Fin (r - 1))
    (hlast : ∀ c : Fin (r - 1), c.val = t₀.val + 1 → c ∉ L) (ht₀ : t₀ ∈ L)
    (τ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ ∅)) [Module.Finite ℂ τ] [Nontrivial τ]
    (hgen : letI : TopologicalSpace σ.Extension := D.topology
      ∀ a, τ.representation ⟨inl σ a, inl_mem_kpStandardLevi σ ∅ a⟩ = (ε a : ℂ) • LinearMap.id)
    (χ : (Fin r → Fˣ) →* ℂˣ)
    (hχ : letI : TopologicalSpace σ.Extension := D.topology
      ∀ d : Fin r → Fˣ, τ.representation ⟨sectionMap σ (diagonalUnits (d ^ n)),
        sectionMap_diagonalUnits_mem_kpStandardLevi σ ∅ _⟩ = (χ d : ℂ) • LinearMap.id)
    (hχL : ∀ w ∈ Geometric.blockWeyl (kpRootShape r L), ∀ d : Fin r → Fˣ, χ (d ∘ w) = χ d)
    (hroot : ∀ η, χ (kpRootDiagonal (rootLow t₀) (rootHigh t₀) η) = 1)
    (hconj : letI : TopologicalSpace σ.Extension := D.topology
      ∀ w ∈ Geometric.blockWeyl (kpRootShape r L),
      ∀ hg : (∀ x : σ.Extension, x ∈ kpStandardLevi σ ∅ ↔
          (kpPermutationLift σ w)⁻¹ * x * kpPermutationLift σ w ∈ kpStandardLevi σ ∅),
        Nonempty ((Aubert.General.conjugationFunctor (kpPermutationLift σ w) hg).obj τ ≅ τ))
    (hJ : letI : TopologicalSpace σ.Extension := D.topology
      Module.rank ℂ (((kpLeviInduction.{u, u} σ D hn
          (Finset.empty_subset (L.erase t₀))).obj τ).representation.IntertwiningMap
        ((kpLeviInduction.{u, u} σ D hn
          (Finset.empty_subset (L.erase t₀))).obj τ).representation) ≤ 1) :
    letI : TopologicalSpace σ.Extension := D.topology
    Module.rank ℂ (((kpLeviInduction.{u, u} σ D hn (Finset.empty_subset L)).obj
        τ).representation.IntertwiningMap
      ((kpLeviInduction.{u, u} σ D hn (Finset.empty_subset L)).obj τ).representation) ≤ 1 := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have hJL : L.erase t₀ ⊆ L := Finset.erase_subset t₀ L
  let X := (kpLeviInduction.{u, u} σ D hn (Finset.empty_subset L)).obj τ
  let S := (kpLeviInduction.{u, u} σ D hn (Finset.empty_subset (L.erase t₀))).obj τ
  let A := (kpLeviJacquet.{u, u} σ D hn hJL).obj X
  -- Frobenius reciprocity and induction in stages
  obtain ⟨st⟩ := (kpLeviParabolicStages F r n σ D hn).2 ∅ (L.erase t₀) L
    (Finset.empty_subset _) hJL
  have hrankX : Module.rank ℂ (X.representation.IntertwiningMap X.representation) =
      Module.rank ℂ (A.representation.IntertwiningMap S.representation) := by
    rw [(intertwiningMapCongrRight X.representation
      (SmoothRep.equivOfIso (st.app τ).symm)).rank_eq]
    exact (kpLeviInductionHomEquiv σ D hn hJL X S).rank_eq
  change Module.rank ℂ (X.representation.IntertwiningMap X.representation) ≤ 1
  rw [hrankX]
  -- the adjacent grades
  obtain ⟨η, hη⟩ := exists_uniformizer_unit (F := F)
  let d : Fin r → Fˣ := fun a => if kpBlock (L.erase t₀) a = kpBlock (L.erase t₀) (rootLow t₀)
    then η else 1
  have hdJ : ∀ a b, kpBlock (L.erase t₀) a = kpBlock (L.erase t₀) b → d a = d b := by
    intro a b hab
    simp only [d, hab]
  have hhigh : kpBlock (L.erase t₀) (rootHigh t₀) ≠ kpBlock (L.erase t₀) (rootLow t₀) := by
    intro h
    have := (kpBlock_root_eq_iff (L.erase t₀) t₀).mp h.symm
    simp at this
  have hd : d (rootLow t₀) / d (rootHigh t₀) = η := by
    simp [d, hhigh]
  obtain ⟨m, s, hgr, hne⟩ := kpBlock_adjacent_grades σ hn D H c hA hσ hskew hrad ε hε L t₀ hlast
    ht₀ τ hgen χ hχ hχL hroot η hη d hd
  -- the central element `z = s(diag(d^n))` of `M̃_J`
  have hzJ : sectionMap σ (diagonalUnits (d ^ n)) ∈ kpStandardLevi σ (L.erase t₀) :=
    sectionMap_diagonalUnits_mem_kpStandardLevi σ _ _
  have hz0 : sectionMap σ (diagonalUnits (d ^ n)) ∈ kpStandardLevi σ ∅ :=
    sectionMap_diagonalUnits_mem_kpStandardLevi σ ∅ _
  have hzc : ∀ x ∈ kpStandardLevi σ (L.erase t₀),
      Commute (sectionMap σ (diagonalUnits (d ^ n))) x := fun x hx =>
    sectionMap_diagonalUnits_pow_commute σ hA _ d hdJ hx
  let zJ : kpStandardLevi σ (L.erase t₀) := ⟨sectionMap σ (diagonalUnits (d ^ n)), hzJ⟩
  let κ : ℂ := χ d
  have hzS : ∀ f : S, S.representation zJ f = κ • f := fun f =>
    kpLeviInduction_apply_of_commute σ hn D (Finset.empty_subset _) τ _ hz0 hzc κ
      (fun v => by simpa using LinearMap.congr_fun (hχ d) v) f
  -- the grades are isomorphic to `S`
  have hB : ∀ w : KPLeviMinimalReps (∅ : Finset (Fin (r - 1))) (L.erase t₀) L,
      conjugateRoots ∅ w.val = ∅ := by
    intro w
    apply Finset.eq_empty_of_forall_notMem
    intro c' hc'
    rw [mem_conjugateRoots] at hc'
    have h1 := w.val⁻¹.injective (kpBlock_empty_injective hc')
    have := congrArg Fin.val h1
    simp [rootLow, rootHigh] at this
  have hgrS : ∀ i : Fin m, Nonempty (s.smoothGradedObject i ≅ S) := by
    intro i
    obtain ⟨w, hs, ⟨φ⟩⟩ := hgr i
    obtain ⟨ψ⟩ := nonempty_kpLeviInduction_conj_iso σ hn D (hB w) (conjugateRoots_subset hs)
      (kpPermutationLift σ w.val) (kpLeviRepresentative_conjugation σ w hs) τ
      (fun hg' => hconj w.val w.2.2 hg')
    exact ⟨φ ≪≫ ψ⟩
  have hzgr : ∀ (i : Fin m) (y : s.smoothGradedObject i),
      (s.smoothGradedObject i).representation zJ y = κ • y := by
    intro i y
    obtain ⟨φ⟩ := hgrS i
    let e := SmoothRep.equivOfIso φ
    apply e.injective
    exact (e.toIntertwiningMap.isIntertwining (g := zJ) (v := y)).trans
      ((hzS _).trans (map_smul e κ y).symm)
  -- the central difference
  have hcomm : ∀ (g : kpStandardLevi σ (L.erase t₀)) (v : A),
      A.representation zJ (A.representation g v) = A.representation g (A.representation zJ v) := by
    intro g v
    rw [← Module.End.mul_apply, ← map_mul, show zJ * g = g * zJ from Subtype.ext (hzc g g.2).eq,
      map_mul, Module.End.mul_apply]
  let Nmap : A.representation.IntertwiningMap A.representation :=
    { toLinearMap := A.representation zJ - κ • LinearMap.id
      isIntertwining' := by
        intro g
        ext v
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.id_apply, map_sub, map_smul]
        rw [hcomm] }
  let N : A.obj ⟶ A.obj := Rep.ofHom Nmap
  have hNapply : ∀ x, N.hom x = A.representation zJ x - κ • x := fun x => rfl
  have hπ : ∀ f : A.obj.ρ.IntertwiningMap S.representation, ∀ x, f (N.hom x) = 0 := by
    intro f x
    rw [hNapply, map_sub, map_smul]
    change f (A.representation zJ x) - _ = 0
    rw [f.isIntertwining, hzS, sub_self]
  have hN : ∀ (j : Fin m), ∀ x ∈ (s.subrepresentation j.succ).toSubmodule,
      N.hom x ∈ (s.subrepresentation j.castSucc).toSubmodule := by
    intro j x hx
    have hNx : N.hom x ∈ (s.subrepresentation j.succ).toSubmodule := by
      rw [hNapply]
      exact sub_mem ((s.subrepresentation j.succ).apply_mem_toSubmodule zJ hx)
        (Submodule.smul_mem _ κ hx)
    refine (Langlands.CentralEigenspaceSplitting.gradedProjection_eq_zero_iff s j ⟨_, hNx⟩).mp ?_
    have heq : (⟨N.hom x, hNx⟩ : (s.subrepresentation j.succ).toSubmodule) =
        (s.subrepresentation j.succ).toRepresentation zJ ⟨x, hx⟩ - κ • ⟨x, hx⟩ := rfl
    rw [heq, map_sub, map_smul, (s.gradedProjection j).hom.isIntertwining]
    rw [show (s.gradedRepresentation j).ρ zJ ((s.gradedProjection j).hom ⟨x, hx⟩) =
      κ • (s.gradedProjection j).hom ⟨x, hx⟩ from hzgr j _, sub_self]
  rcases m with _ | m'
  · have hle := ObjectRepFiltration.rank_intertwiningMap_le_sum s S.representation
      (fun _ => 0) (fun i => i.elim0)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero] at hle
    exact hle.trans zero_le_one
  · have hS' : ∀ g : S.obj ⟶ S.obj, ∃ c : ℂ, ∀ x, g.hom x = c • x := fun g =>
      exists_smul_of_rank_le_one S.representation hJ g.hom
    have e' : ∀ j : Fin (m' + 1), Nonempty (s.gradedRepresentation j ≅ S.obj) := fun j =>
      let ⟨φ⟩ := hgrS j
      ⟨SmoothRep.toRep.mapIso φ⟩
    have hne' : ∀ (i : ℕ) (hi : i + 2 ≤ m' + 1),
        ∃ x ∈ (s.subrepresentation ⟨i + 2, by omega⟩).toSubmodule,
          N.hom x ∉ (s.subrepresentation ⟨i, by omega⟩).toSubmodule := by
      intro i hi
      obtain ⟨x, hx, hx'⟩ := hne κ i hi
      exact ⟨x, hx, hx'⟩
    have hC5 := Filtration.CentralDifferenceChain.rank_intertwiningMap_le_of_chain
      S.representation s N hπ hN hS' e' hne'
    obtain ⟨φ⟩ := hgrS (Fin.last m')
    refine hC5.trans ?_
    change Module.rank ℂ ((s.smoothGradedObject (Fin.last m')).representation.IntertwiningMap
      S.representation) ≤ 1
    rw [(CentralCharacterSplitting.intertwiningMapCongrLeft (π := S.representation)
      (SmoothRep.equivOfIso φ)).rank_eq]
    exact hJ

/-- The base case: `i^∅_∅ τ` is `τ`. -/
theorem kpBlockCase_rank_le_one_empty
    (τ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ ∅))
    (hτ : letI : TopologicalSpace σ.Extension := D.topology
      Module.rank ℂ (τ.representation.IntertwiningMap τ.representation) ≤ 1) :
    letI : TopologicalSpace σ.Extension := D.topology
    Module.rank ℂ (((kpLeviInduction.{u, u} σ D hn (Finset.empty_subset ∅)).obj
        τ).representation.IntertwiningMap
      ((kpLeviInduction.{u, u} σ D hn (Finset.empty_subset ∅)).obj τ).representation) ≤ 1 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let e : (kpLeviInduction.{u, u} σ D hn (Finset.empty_subset ∅)).obj τ ≅ τ :=
    Aubert.General.leviFullInductionIso (kpStandardLevi_isClosed σ D hn ∅)
      (kpStandardLevi_mono σ (Finset.empty_subset ∅))
      (kpStandard_isSemidirectDecomposition_of_subset σ D hn (Finset.empty_subset ∅))
      (kpStandardUnipotent_isClosed σ D hn ∅) rfl τ ≪≫
    Aubert.General.conjugationFunctorOneIso _ τ
  rw [(CentralCharacterSplitting.intertwiningMapCongrLeft (SmoothRep.equivOfIso e)).rank_eq,
    (intertwiningMapCongrRight _ (SmoothRep.equivOfIso e)).rank_eq]
  exact hτ

include hA hσ hskew hrad hε in
/-- **Block case.** Let `τ` be a genuine finite-dimensional representation of the covered torus
whose endomorphisms are scalars, on which `s(diag(d^n))` acts by `χ(d)`. Suppose `χ` is invariant
under `W_L`, trivial on the coroots of the roots in `L`, and every conjugate of `τ` by a lift of an
element of `W_L` is isomorphic to `τ`. Then the endomorphisms of `i^L_∅ τ` are scalars. -/
theorem kpBlockCase_rank_le_one (L : Finset (Fin (r - 1)))
    (τ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ ∅)) [Module.Finite ℂ τ] [Nontrivial τ]
    (hgen : letI : TopologicalSpace σ.Extension := D.topology
      ∀ a, τ.representation ⟨inl σ a, inl_mem_kpStandardLevi σ ∅ a⟩ = (ε a : ℂ) • LinearMap.id)
    (χ : (Fin r → Fˣ) →* ℂˣ)
    (hχ : letI : TopologicalSpace σ.Extension := D.topology
      ∀ d : Fin r → Fˣ, τ.representation ⟨sectionMap σ (diagonalUnits (d ^ n)),
        sectionMap_diagonalUnits_mem_kpStandardLevi σ ∅ _⟩ = (χ d : ℂ) • LinearMap.id)
    (hχL : ∀ w ∈ Geometric.blockWeyl (kpRootShape r L), ∀ d : Fin r → Fˣ, χ (d ∘ w) = χ d)
    (hroot : ∀ t ∈ L, ∀ η, χ (kpRootDiagonal (rootLow t) (rootHigh t) η) = 1)
    (hconj : letI : TopologicalSpace σ.Extension := D.topology
      ∀ w ∈ Geometric.blockWeyl (kpRootShape r L),
      ∀ hg : (∀ x : σ.Extension, x ∈ kpStandardLevi σ ∅ ↔
          (kpPermutationLift σ w)⁻¹ * x * kpPermutationLift σ w ∈ kpStandardLevi σ ∅),
        Nonempty ((Aubert.General.conjugationFunctor (kpPermutationLift σ w) hg).obj τ ≅ τ))
    (hτ : letI : TopologicalSpace σ.Extension := D.topology
      Module.rank ℂ (τ.representation.IntertwiningMap τ.representation) ≤ 1) :
    letI : TopologicalSpace σ.Extension := D.topology
    Module.rank ℂ (((kpLeviInduction.{u, u} σ D hn (Finset.empty_subset L)).obj
        τ).representation.IntertwiningMap
      ((kpLeviInduction.{u, u} σ D hn (Finset.empty_subset L)).obj τ).representation) ≤ 1 := by
  classical
  induction L using Finset.induction_on_max with
  | empty => exact kpBlockCase_rank_le_one_empty σ hn D τ hτ
  | insert a s hlt ih =>
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hsub : s ⊆ insert a s := Finset.subset_insert a s
    have hmono : ∀ w ∈ Geometric.blockWeyl (kpRootShape r s),
        w ∈ Geometric.blockWeyl (kpRootShape r (insert a s)) := fun w hw x =>
      kpBlock_eq_of_subset hsub (hw x)
    have ih' := ih (fun w hw => hχL w (hmono w hw))
      (fun t ht => hroot t (Finset.mem_insert_of_mem ht)) (fun w hw => hconj w (hmono w hw))
    have hJ : (insert a s).erase a = s := Finset.erase_insert has
    refine kpBlockCase_rank_le_one_of_erase σ hn D H c hA hσ hskew hrad ε hε (insert a s) a
      ?_ (Finset.mem_insert_self a s) τ hgen χ hχ hχL (hroot a (Finset.mem_insert_self a s))
      hconj ?_
    · intro c' hc' hmem
      rcases Finset.mem_insert.mp hmem with h | h
      · subst h
        omega
      · have h1 : c'.val < a.val := hlt c' h
        omega
    · rw [hJ]
      exact ih'

end BlockCase

end Langlands.KazhdanPatterson
