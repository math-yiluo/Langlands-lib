import Langlands.Endoscopy.LieKernel.CartanProper
import Langlands.Endoscopy.LieKernel.CartanToral
import Langlands.Endoscopy.LieKernel.CartanExponentialProof
import Langlands.Endoscopy.Weighted.AdjointSliceNearOne
import Langlands.BaseChange.WeylDiscriminantTopology

/-! # Harish-Chandra's compactness lemma on regular Cartan subalgebras -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry MulAction Topology Filter
open Langlands.GroupScheme Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
  Langlands.Endoscopy.Weighted.RationalLie Langlands.Endoscopy.LieKernel.Instances

universe u

namespace Langlands.Endoscopy.LieKernel.CartanCompact

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

section Fitting

variable (K : Type*) {L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- The Fitting null component of `ad z`: its generalized kernel, the Engel subalgebra
of `z`. -/
abbrev fittingZero (z : L) : Submodule K L := (LieAlgebra.ad K L z).maxGenEigenspace 0

/-- The Fitting one component of `ad z`: the intersection of the ranges of its powers. -/
abbrev fittingOne (z : L) : Submodule K L :=
  ⨅ n : ℕ, LinearMap.range ((LieAlgebra.ad K L z) ^ n)

theorem mem_fittingZero_iff {z y : L} :
    y ∈ fittingZero K z ↔ ∃ n : ℕ, ((LieAlgebra.ad K L z) ^ n) y = 0 :=
  LieSubalgebra.mem_engel_iff K z y

theorem self_mem_fittingZero (z : L) : z ∈ fittingZero K z :=
  LieSubalgebra.self_mem_engel K z

/-- The Fitting null component is closed under the bracket. -/
theorem lie_mem_fittingZero {z a b : L} (ha : a ∈ fittingZero K z) (hb : b ∈ fittingZero K z) :
    ⁅a, b⁆ ∈ fittingZero K z :=
  (LieSubalgebra.engel K z).lie_mem ha hb

/-- The Fitting one component is stable under `ad z`. -/
theorem lie_mem_fittingOne {z w : L} (hw : w ∈ fittingOne K z) : ⁅z, w⁆ ∈ fittingOne K z := by
  simp only [fittingOne, Submodule.mem_iInf, LinearMap.mem_range] at hw ⊢
  intro n
  obtain ⟨y, hy⟩ := hw n
  refine ⟨LieAlgebra.ad K L z y, ?_⟩
  rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hy]
  rfl

theorem fittingOne_le_range (z : L) :
    fittingOne K z ≤ LinearMap.range (LieAlgebra.ad K L z) :=
  (iInf_le _ 1).trans (by rw [pow_one])

variable [FiniteDimensional K L]

/-- Fitting decomposition of `ad z`. -/
theorem isCompl_fitting (z : L) : IsCompl (fittingZero K z) (fittingOne K z) := by
  have hV : fittingZero K z = ⨆ n : ℕ, LinearMap.ker ((LieAlgebra.ad K L z) ^ n) := by
    simp [fittingZero, ← Module.End.iSup_genEigenspace_eq, Module.End.genEigenspace_nat]
  rw [hV]
  exact LinearMap.isCompl_iSup_ker_pow_iInf_range_pow _

/-- The Engel subalgebra of `z` is transversal to the range of `ad z`. -/
theorem sup_range_eq_top (z : L) :
    fittingZero K z ⊔ LinearMap.range (LieAlgebra.ad K L z) = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← (isCompl_fitting K z).sup_eq_top]
  exact sup_le_sup_left (fittingOne_le_range K z) _

theorem finrank_fittingZero (z : L) :
    Module.finrank K (fittingZero K z) = (LieAlgebra.ad K L z).charpoly.natTrailingDegree :=
  LinearMap.finrank_maxGenEigenspace_zero_eq _

/-- The projection onto the Fitting one component of `ad z` along its null component. -/
abbrev fittingProj (z : L) : L →ₗ[K] fittingOne K z :=
  Submodule.projectionOnto _ _ (isCompl_fitting K z).symm

/-- The determinant of `ad s` compressed to the Fitting one component of `ad z`. -/
def fittingDet (z s : L) : K :=
  LinearMap.det (fittingProj K z ∘ₗ LieAlgebra.ad K L s ∘ₗ (fittingOne K z).subtype)

/-- The compression of `ad z` to its own Fitting one component is invertible. -/
theorem fittingDet_self_ne_zero (z : L) : fittingDet K z z ≠ 0 := by
  refine ((LinearMap.not_hasEigenvalue_zero_tfae _).out 4 6).2 ?_
  rintro ⟨w, hw⟩ h
  have hzw := lie_mem_fittingOne K hw
  have h' : ⁅z, w⁆ = 0 := by
    have h1 := Submodule.projectionOnto_apply_left (isCompl_fitting K z).symm ⟨⁅z, w⁆, hzw⟩
    have h0 : (⟨⁅z, w⁆, hzw⟩ : fittingOne K z) = 0 := h1.symm.trans h
    exact congrArg Subtype.val h0
  have hmem : w ∈ fittingZero K z :=
    (mem_fittingZero_iff K).2 ⟨1, by rw [pow_one]; exact h'⟩
  have hw' : w ∈ fittingZero K z ⊓ fittingOne K z := ⟨hmem, hw⟩
  rw [(isCompl_fitting K z).inf_eq_bot, Submodule.mem_bot] at hw'
  exact Subtype.ext hw'

/-- If `s` lies in the Engel subalgebra of `z` and the compression of `ad s` to the Fitting
one component of `ad z` is invertible, then the centralizer of `s` lies in that Engel
subalgebra. -/
theorem mem_fittingZero_of_lie_eq_zero {z s u : L} (hs : s ∈ fittingZero K z)
    (hd : fittingDet K z s ≠ 0) (hu : ⁅s, u⁆ = 0) : u ∈ fittingZero K z := by
  have hinj := ((LinearMap.not_hasEigenvalue_zero_tfae
    (fittingProj K z ∘ₗ LieAlgebra.ad K L s ∘ₗ (fittingOne K z).subtype)).out 4 6).1 hd
  have hu' : u ∈ fittingZero K z ⊔ fittingOne K z := by
    rw [(isCompl_fitting K z).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.1 hu'
  have h1 : ⁅s, w⁆ ∈ fittingZero K z := by
    rw [lie_add] at hu
    rw [eq_neg_of_add_eq_zero_right hu]
    exact Submodule.neg_mem _ (lie_mem_fittingZero K hs ha)
  have h3 : (fittingProj K z ∘ₗ LieAlgebra.ad K L s ∘ₗ (fittingOne K z).subtype) ⟨w, hw⟩ = 0 := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply, LieAlgebra.ad_apply]
    exact Submodule.projectionOnto_apply_of_mem_right _ h1
  have h2 : (⟨w, hw⟩ : fittingOne K z) = 0 := hinj ⟨w, hw⟩ h3
  have hw0 : w = 0 := congrArg Subtype.val h2
  rw [hw0, add_zero]
  exact ha

/-- The characteristic polynomial of `ad` is invariant under Lie algebra automorphisms. -/
theorem charpoly_ad_lieEquiv (e : L ≃ₗ⁅K⁆ L) (w : L) :
    (LieAlgebra.ad K L (e w)).charpoly = (LieAlgebra.ad K L w).charpoly := by
  have h : LieAlgebra.ad K L (e w) = e.toLinearEquiv.conj (LieAlgebra.ad K L w) := by
    refine LinearMap.ext fun y => ?_
    change ⁅e w, y⁆ = e ⁅w, e.symm y⁆
    rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply]
  rw [h, LinearEquiv.charpoly_conj]

/-- If a linear automorphism carries a subspace `T` into a subspace `V` of the same dimension,
its inverse carries `V` into `T`. -/
theorem symm_mem_of_mapsTo {T V : Submodule K L} (f : L ≃ₗ[K] L) (hf : ∀ u ∈ T, f u ∈ V)
    (hr : Module.finrank K T = Module.finrank K V) {s : L} (hs : s ∈ V) : f.symm s ∈ T := by
  have hinj : Function.Injective (f.toLinearMap.restrict hf) := fun a b hab =>
    Subtype.ext (f.injective (congrArg Subtype.val hab))
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).1 hinj ⟨s, hs⟩
  have hus : f u = s := congrArg Subtype.val hu
  rw [← hus, LinearEquiv.symm_apply_apply]
  exact u.2

variable [TopologicalSpace K] [IsTopologicalRing K]
  [TopologicalSpace L] [IsModuleTopology K L]

/-- The compressed determinant depends continuously on `s`. -/
theorem continuous_fittingDet (z : L) : Continuous (fittingDet K z) := by
  let b := Module.finBasis K (fittingOne K z)
  have h : fittingDet K z = fun s => (LinearMap.toMatrix b b
      (fittingProj K z ∘ₗ LieAlgebra.ad K L s ∘ₗ (fittingOne K z).subtype)).det := by
    funext s
    exact (LinearMap.det_toMatrix b _).symm
  rw [h]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  refine (IsModuleTopology.continuous_of_linearMap
    ((b.coord i) ∘ₗ fittingProj K z ∘ₗ (-(LieAlgebra.ad K L (b j : L))))).congr fun s => ?_
  simp only [LinearMap.toMatrix_apply, LinearMap.coe_comp, Function.comp_apply,
    Submodule.coe_subtype, LinearMap.neg_apply, LieAlgebra.ad_apply, lie_skew,
    Module.Basis.coord_apply]

/-- The coefficients of the characteristic polynomial of `ad w` depend continuously
on `w`. -/
theorem continuous_charpoly_coeff (i : ℕ) :
    Continuous fun w : L => (LieAlgebra.ad K L w).charpoly.coeff i := by
  let b := Module.finBasis K L
  have h : (fun w : L => (LieAlgebra.ad K L w).charpoly.coeff i) =
      fun w => (LinearMap.toMatrix b b (LieAlgebra.ad K L w)).charpoly.coeff i := by
    funext w
    rw [LinearMap.charpoly_toMatrix]
  rw [h]
  refine (BaseChange.continuous_matrix_charpoly_coeff i).comp (continuous_matrix fun r c => ?_)
  refine (IsModuleTopology.continuous_of_linearMap
    ((b.coord r) ∘ₗ (-(LieAlgebra.ad K L (b c))))).congr fun w => ?_
  simp only [LinearMap.toMatrix_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.neg_apply, LieAlgebra.ad_apply, lie_skew, Module.Basis.coord_apply]

end Fitting

section Group

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- The characteristic polynomial of `ad w` is invariant under rational points. -/
theorem charpoly_ad_smul (g : rationalPoints G) (w : Space G) :
    (LieAlgebra.ad F (Space G) (g • w)).charpoly = (LieAlgebra.ad F (Space G) w).charpoly :=
  charpoly_ad_lieEquiv F (conjugation G g) w

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- For a regular point the generalized kernel of `ad x` is its kernel. -/
theorem fittingZero_eq_cartan {x : Space G} (hx : Regular G x) :
    fittingZero F x = Cartan G x := by
  refine le_antisymm (fun y hy => ?_) fun y hy =>
    (mem_fittingZero_iff F).2 ⟨1, by rw [pow_one]; exact LinearMap.mem_ker.1 hy⟩
  obtain ⟨n, hn⟩ := (mem_fittingZero_iff F).1 hy
  have key : ∀ n : ℕ, ∀ y : Space G, ((LieAlgebra.ad F (Space G) x) ^ (n + 1)) y = 0 →
      LieAlgebra.ad F (Space G) x y = 0 := by
    intro n
    induction n with
    | zero =>
      intro y hy
      rwa [zero_add, pow_one] at hy
    | succ n ih =>
      intro y hy
      have h1 : LieAlgebra.ad F (Space G) x (LieAlgebra.ad F (Space G) x y) = 0 := by
        apply ih
        rw [← Module.End.mul_apply, ← pow_succ]
        exact hy
      exact (Submodule.disjoint_def.1 (OrbitMeasuresProof.cartan_disjoint_range hx)) _
        (LinearMap.mem_ker.2 h1) ⟨y, rfl⟩
  cases n with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at hn
    rw [hn]
    exact Submodule.zero_mem _
  | succ n => exact LinearMap.mem_ker.2 (key n y hn)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- At a regular point the coefficient of `X ^ r` in the characteristic polynomial of `ad x`
is nonzero, where `r` is the dimension of the Cartan subalgebra. -/
theorem coeff_ne_zero {x : Space G} (hx : Regular G x) :
    (LieAlgebra.ad F (Space G) x).charpoly.coeff (Module.finrank F (Cartan G x)) ≠ 0 := by
  rw [← fittingZero_eq_cartan hx, finrank_fittingZero]
  exact fun h => (LinearMap.charpoly_monic _).ne_zero (Polynomial.trailingCoeff_eq_zero.1 h)

/-- A point `v` of the Cartan subalgebra of a regular point whose characteristic polynomial
has nonzero coefficient of `X ^ r` has trailing degree exactly `r`. -/
theorem natTrailingDegree_eq {x : Space G} (hx : Regular G x) {v : Space G}
    (hv : v ∈ Cartan G x)
    (hc : (LieAlgebra.ad F (Space G) v).charpoly.coeff (Module.finrank F (Cartan G x)) ≠ 0) :
    (LieAlgebra.ad F (Space G) v).charpoly.natTrailingDegree =
      Module.finrank F (Cartan G x) := by
  refine le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hc) ?_
  rw [← finrank_fittingZero]
  refine Submodule.finrank_mono fun u hu => ?_
  exact (mem_fittingZero_iff F).2 ⟨1, by rw [pow_one]; exact CartanToral.lie_eq_zero hx hv hu⟩

omit [CharZero F] in
/-- The coefficients of the characteristic polynomial of `ad w` are continuous functions on
the rational Lie algebra. -/
theorem continuous_coeff (i : ℕ) :
    Continuous fun w : Space G => (LieAlgebra.ad F (Space G) w).charpoly.coeff i := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  obtain ⟨_, -, _⟩ := CartanExponentialProof.lie_top (G := G)
  exact continuous_charpoly_coeff F i

omit [CharZero F] in
/-- The compressed determinant `fittingDet z` is continuous on the rational Lie algebra. -/
theorem continuous_fittingDet' (z : Space G) : Continuous (fittingDet F z) := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  obtain ⟨_, -, _⟩ := CartanExponentialProof.lie_top (G := G)
  exact continuous_fittingDet F z

/-- If a rational point `k` carries a point `v` of the Cartan subalgebra of a regular point `x`
to a point `s` of the Engel subalgebra of `z` at which `fittingDet z` does not vanish, then `k`
carries the whole Cartan subalgebra of `x` into that Engel subalgebra. -/
theorem smul_mem_fittingZero {x z v s : Space G} (hx : Regular G x) (hv : v ∈ Cartan G x)
    (hs : s ∈ fittingZero F z) (hd : fittingDet F z s ≠ 0) {k : rationalPoints G}
    (hk : k • v = s) {u : Space G} (hu : u ∈ Cartan G x) : k • u ∈ fittingZero F z := by
  refine mem_fittingZero_of_lie_eq_zero F hs hd ?_
  rw [← hk]
  have h1 := (conjugation G k).map_lie v u
  change k • ⁅v, u⁆ = ⁅k • v, k • u⁆ at h1
  have h0 : k • (0 : Space G) = 0 := (conjugation G k).map_zero
  rw [← h1, CartanToral.lie_eq_zero hx hv hu, h0]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- Two rational points carrying the Cartan subalgebra of a regular point `x` into a subspace
`V` of the same dimension differ by an element of the normalizer of the torus of `x`. -/
theorem inv_mul_mem_normalizer {x : Space G} (hx : Regular G x) {V : Submodule F (Space G)}
    (hrV : Module.finrank F (Cartan G x) = Module.finrank F V) {k₀ k : rationalPoints G}
    (hk₀ : ∀ u ∈ Cartan G x, k₀ • u ∈ V) (hk : ∀ u ∈ Cartan G x, k • u ∈ V) :
    k₀⁻¹ * k ∈ Subgroup.normalizer (torus G x : Set (rationalPoints G)) := by
  have hxt : x ∈ Cartan G x := LinearMap.mem_ker.2 (lie_self x)
  have h1 : (k₀⁻¹ * k) • x ∈ Cartan G x := by
    rw [mul_smul]
    exact symm_mem_of_mapsTo F (conjugation G k₀).toLinearEquiv hk₀ hrV (hk x hxt)
  have h2 : (k₀⁻¹ * k)⁻¹ • x ∈ Cartan G x := by
    rw [mul_inv_rev, inv_inv, mul_smul]
    exact symm_mem_of_mapsTo F (conjugation G k).toLinearEquiv hk hrV (hk₀ x hxt)
  exact CartanToral.mem_normalizer hx h1 h2

set_option maxHeartbeats 400000 in
/-- Local form of the compactness lemma: let `Ω` be a compact subset of the Cartan subalgebra
of a regular point `x` on which the coefficient of `X ^ r` of the characteristic polynomial
of `ad` does not vanish. Every point `z` has a neighbourhood `N` and a compact set `C` of
rational points such that a rational point carrying a point of `Ω` into `N` lies in `C`
modulo the torus of `x`. -/
theorem exists_local (hG : IsConnectedReductive G) {x : Space G} (hx : Regular G x)
    {Ω : Set (Space G)} (hΩ : IsCompact Ω) (hΩt : Ω ⊆ Cartan G x)
    (hΩc : ∀ v ∈ Ω,
      (LieAlgebra.ad F (Space G) v).charpoly.coeff (Module.finrank F (Cartan G x)) ≠ 0)
    (z : Space G) :
    ∃ N ∈ 𝓝 z, ∃ C : Set (rationalPoints G), IsCompact C ∧
      ∀ v ∈ Ω, ∀ g : rationalPoints G, g • v ∈ N → ∃ c ∈ C, ∃ t ∈ torus G x, g = c * t := by
  obtain ⟨r, hr⟩ : ∃ r, Module.finrank F (Cartan G x) = r := ⟨_, rfl⟩
  have hΩr : ∀ v ∈ Ω, (LieAlgebra.ad F (Space G) v).charpoly.coeff r ≠ 0 := by
    rw [← hr]
    exact hΩc
  let Φ : Space G → (Fin (r + 1) → F) := fun w i =>
    (LieAlgebra.ad F (Space G) w).charpoly.coeff i.val
  have hΦc : Continuous Φ := continuous_pi fun i => continuous_coeff (G := G) i.val
  have hΦg : ∀ (g : rationalPoints G) (w : Space G), Φ (g • w) = Φ w := fun g w => by
    simp only [Φ, charpoly_ad_smul]
  have hcl : IsClosed (Φ '' Ω) := by
    have : T2Space F := Langlands.BruhatTits.localField_t2Space F
    exact (hΩ.image hΦc).isClosed
  by_cases hz : Φ z ∈ Φ '' Ω
  swap
  · refine ⟨Φ ⁻¹' (Φ '' Ω)ᶜ, (hcl.isOpen_compl.preimage hΦc).mem_nhds hz, ∅, isCompact_empty, ?_⟩
    intro v hv g hg
    exact ((Set.mem_compl_iff _ _).1 (Set.mem_preimage.1 hg) ⟨v, hv, (hΦg g v).symm⟩).elim
  obtain ⟨v₀, hv₀, hΦv₀⟩ := hz
  have htr₀ : (LieAlgebra.ad F (Space G) v₀).charpoly.natTrailingDegree = r :=
    (natTrailingDegree_eq hx (hΩt hv₀) (hΩc v₀ hv₀)).trans hr
  have hcoef : ∀ i ≤ r, (LieAlgebra.ad F (Space G) z).charpoly.coeff i =
      (LieAlgebra.ad F (Space G) v₀).charpoly.coeff i := fun i hi =>
    (congrFun hΦv₀ ⟨i, Nat.lt_succ_of_le hi⟩).symm
  have htrz : (LieAlgebra.ad F (Space G) z).charpoly.natTrailingDegree = r := by
    refine le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero ?_)
      (Polynomial.le_natTrailingDegree (LinearMap.charpoly_monic _).ne_zero fun m hm => ?_)
    · rw [hcoef r le_rfl]
      exact hΩr v₀ hv₀
    · rw [hcoef m hm.le]
      exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_eq hm htr₀.symm)
  let V := fittingZero F z
  have hrV : Module.finrank F (Cartan G x) = Module.finrank F V :=
    hr.trans ((finrank_fittingZero F z).trans htrz).symm
  let M : Set (Space G) := {s | fittingDet F z s ≠ 0}
  have hM : M ∈ 𝓝 z := (isOpen_ne_fun (continuous_fittingDet' z) continuous_const).mem_nhds
    (fittingDet_self_ne_zero F z)
  obtain ⟨P, hPc, hP⟩ : ∃ P : Set (rationalPoints G), IsCompact P ∧ P ∈ 𝓝 1 := by
    have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
    exact exists_compact_mem_nhds 1
  have hV : V ⊔ LinearMap.range (LieAlgebra.ad F (Space G) z) = ⊤ := sup_range_eq_top F z
  have hN := by
    have : Smooth G.X.hom := hG.smooth
    exact adjointSlice_nhds_one G z V (self_mem_fittingZero F z) hV hM hP
  have hkey : ∀ v ∈ Ω, ∀ g h : rationalPoints G, ∀ s ∈ V, s ∈ M → h • s = g • v →
      ∀ u ∈ Cartan G x, (h⁻¹ * g) • u ∈ V := fun v hv g h s hsV hsM hhs u hu =>
    smul_mem_fittingZero hx (hΩt hv) hsV hsM (by rw [mul_smul, ← hhs, inv_smul_smul]) hu
  by_cases hk : ∃ k₀ : rationalPoints G, ∀ u ∈ Cartan G x, k₀ • u ∈ V
  swap
  · refine ⟨_, hN, ∅, isCompact_empty, ?_⟩
    rintro v hv g ⟨h, -, s, hsV, hsM, hhs⟩
    exact absurd ⟨h⁻¹ * g, hkey v hv g h s hsV hsM hhs⟩ hk
  obtain ⟨k₀, hk₀⟩ := hk
  obtain ⟨E, hE⟩ := CartanToral.exists_finset hG hx
  refine ⟨_, hN, ⋃ e ∈ E, (fun p => p * k₀ * e) '' P, ?_, ?_⟩
  · have : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    exact E.isCompact_biUnion fun e _ =>
      hPc.image ((continuous_mul_const e).comp (continuous_mul_const k₀))
  · rintro v hv g ⟨h, hhP, s, hsV, hsM, hhs⟩
    obtain ⟨e, heE, het⟩ :=
      hE _ (inv_mul_mem_normalizer hx hrV hk₀ (hkey v hv g h s hsV hsM hhs))
    refine ⟨h * k₀ * e, Set.mem_iUnion₂.2 ⟨e, heE, h, hhP, rfl⟩, e⁻¹ * (k₀⁻¹ * (h⁻¹ * g)),
      het, ?_⟩
    group

end Group

/-- Harish-Chandra's compactness lemma at a regular point of its Cartan subalgebra. -/
theorem compactnessLemma : CompactnessLemmaStatement.{u} := by
  intro F _ _ _ _ _ G _ _ hG x hx
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  obtain ⟨_, -, _⟩ := CartanExponentialProof.lie_top (G := G)
  let O : Set (Space G) :=
    {w | (LieAlgebra.ad F (Space G) w).charpoly.coeff (Module.finrank F (Cartan G x)) ≠ 0}
  have hO : O ∈ 𝓝 x :=
    (isOpen_ne_fun (continuous_coeff (G := G) _) continuous_const).mem_nhds (coeff_ne_zero hx)
  obtain ⟨U, hU, hUO, hUc⟩ := local_compact_nhds hO
  refine ⟨U, hU, fun K hK => ?_⟩
  have hΩ : IsCompact (U ∩ (Cartan G x : Set (Space G))) :=
    hUc.inter_right (CartanExponentialProof.cartan_closed x)
  choose N hN C hC hNC using
    exists_local hG hx hΩ Set.inter_subset_right (fun v hv => hUO hv.1)
  obtain ⟨t, -, hKt⟩ := hK.elim_nhds_subcover N fun z _ => hN z
  refine ⟨⋃ z ∈ t, C z, t.isCompact_biUnion fun z _ => hC z, ?_⟩
  intro v g hvU hgK
  obtain ⟨z, hzt, hgz⟩ := Set.mem_iUnion₂.1 (hKt hgK)
  obtain ⟨c, hc, t', ht', hg⟩ := hNC z v.val ⟨hvU, v.2⟩ g hgz
  exact ⟨c, Set.mem_iUnion₂.2 ⟨z, hzt, hc⟩, t', ht', hg⟩

/-- Harish-Chandra's compactness lemma and properness of rational orbits on a regular
Cartan subalgebra. -/
theorem cartanCompactness : CartanCompactnessStatement.{u} :=
  ⟨compactnessLemma, CartanProper.cartanProperness⟩

end Langlands.Endoscopy.LieKernel.CartanCompact
