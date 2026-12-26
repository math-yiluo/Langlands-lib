import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviFactors
import Langlands.Representation.RealReductive.TensorTempered
import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.ZeroGroupHaar
import Langlands.Representation.RealReductive.Instances.GeneralLinearStructureProof

/-!
# Tempered factors of archimedean Levi subgroups

A representation of a Levi subgroup `M ≅ ∏_k GL_{n_k}(E) × G₀` that is tempered (in the sense of
`Langlands.RealReductive.IsTempered`) and is the completed tensor product of representations
`τ_k` of the blocks and `σ` of the residual group has tempered factors: every `τ_k` and `σ` is
tempered for every Haar measure on its zero group. The general statement is
`isTempered_factor_of_tensorRealization`; `bcReal_isTempered_factors` and
`bcComplex_isTempered_factors` apply it to the standard Levi subgroups of the real and complex
groups `Sp_{2n}` and `SO_{2n+1}` (Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3,
§1.7 and §2.5).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Archimedean MeasureTheory
open scoped _root_.InnerProductSpace ENNReal

universe u x uM w v

section General

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {𝔹 : Type*} [Ring 𝔹] [Algebra ℝ 𝔹] [FiniteDimensional ℝ 𝔹]
  [TopologicalSpace 𝔹] [IsModuleTopology ℝ 𝔹]

/-- Continuous homomorphisms map zero groups into zero groups: a continuous character of the
target composed with the homomorphism is a continuous character of the source. -/
theorem map_mem_zeroGroup {G G' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] (R : RealReductiveGroup 𝔸 G)
    (R' : RealReductiveGroup 𝔹 G') (f : G →* G') (hf : Continuous f) {g : G}
    (hg : g ∈ R.zeroGroup) : f g ∈ R'.zeroGroup :=
  fun χ hχ => hg (χ.comp f) (hχ.comp hf)

omit [Ring 𝔹] [Algebra ℝ 𝔹] [FiniteDimensional ℝ 𝔹] [TopologicalSpace 𝔹] [IsModuleTopology ℝ 𝔹] in
/-- A nonzero Hilbert representation has a nonzero `K`-finite vector, `K` the maximal compact
subgroup: the `K`-finite vectors are dense. -/
theorem exists_ne_zero_mem_kFiniteVectors {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v, w} G)
    [Nontrivial π.Space] :
    ∃ y ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact, y ≠ 0 := by
  have : Nontrivial π.toFrechet.Space := ‹Nontrivial π.Space›
  have hd := topologicalClosure_inf_kFiniteVectors R π.toFrechet ⊤ isClosed_univ
    (fun _ _ _ => Submodule.mem_top)
  rw [top_inf_eq] at hd
  have hne : kFiniteVectors π.toFrechet.linearRepresentation R.maximalCompact ≠ ⊥ := by
    intro hbot
    have hc : IsClosed ((⊥ : Submodule ℂ π.toFrechet.Space) : Set π.toFrechet.Space) := by
      simpa only [Submodule.bot_coe] using isClosed_singleton (X := π.toFrechet.Space) (x := 0)
    rw [hbot, hc.submodule_topologicalClosure_eq] at hd
    exact bot_ne_top hd
  exact Submodule.exists_mem_ne_zero_of_ne_bot hne

/-- `K`-finite vectors for `K` are `K'`-finite for every subgroup `K' ≤ K`. -/
theorem mem_kFiniteVectors_of_le {G : Type*} [Group G] {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ G W} {K K' : Subgroup G} (h : K' ≤ K) {y : W}
    (hy : y ∈ kFiniteVectors ρ K) : y ∈ kFiniteVectors ρ K' := by
  rw [mem_kFiniteVectors_iff] at hy ⊢
  have hle : Submodule.span ℂ (Set.range fun k : K' => ρ (k : G) y) ≤
      Submodule.span ℂ (Set.range fun k : K => ρ (k : G) y) := by
    refine Submodule.span_mono ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨⟨k, h k.2⟩, rfl⟩
  exact Submodule.finiteDimensional_of_le hle

/-- `K`-finiteness for the restriction along `f : G' → G` and the subgroup `f⁻¹(K)` gives
`K`-finiteness for `π`, when `f` has a right inverse. -/
theorem mem_kFiniteVectors_of_restrictHom {G G' : Type*} [Group G] [TopologicalSpace G]
    [Group G'] [TopologicalSpace G'] (π : HilbertRepresentation.{_, w} G) (f : G' →* G)
    (hf : Continuous f) {g : G → G'} (hfg : ∀ m, f (g m) = m) (K : Subgroup G) {y : π.Space}
    (hy : y ∈ kFiniteVectors (linearRepresentation (π.restrictHom f hf).action) (K.comap f)) :
    y ∈ kFiniteVectors (linearRepresentation π.action) K := by
  have hy' : FiniteDimensional ℂ
      (Submodule.span ℂ (Set.range fun k : K.comap f => π.action (f k) y)) := hy
  rw [mem_kFiniteVectors_iff]
  have hle : Submodule.span ℂ (Set.range fun k : K => linearRepresentation π.action (k : G) y) ≤
      Submodule.span ℂ (Set.range fun k : K.comap f => π.action (f k) y) := by
    refine Submodule.span_mono ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨⟨g k, by rw [Subgroup.mem_comap, hfg]; exact k.2⟩, ?_⟩
    change π.action (f (g k)) y = π.action k y
    rw [hfg]
  exact Submodule.finiteDimensional_of_le hle

end General

section Tensor

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {𝔹 : Type*} [Ring 𝔹] [Algebra ℝ 𝔹] [FiniteDimensional ℝ 𝔹]
  [TopologicalSpace 𝔹] [IsModuleTopology ℝ 𝔹]
  {ι : Type x} [Fintype ι] [DecidableEq ι] {G : ι → Type u} [∀ j, Group (G j)]
  [∀ j, TopologicalSpace (G j)] [∀ j, IsTopologicalGroup (G j)]
  {M : Type uM} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]

/-- **Tempered tensor factors.** Let `f : ∏ j, G j ≅ M` be an isomorphism of topological
groups (given with its inverse `g`), `π` a nonzero representation of `M` tempered for a Haar
measure on `⁰M`, and `π ∘ f` the completed tensor product of representations `τ j` of the
factors. Suppose that the maximal compact subgroup of `M` projects into subgroups `K_j` of the
factors, that `K_i` lies in the maximal compact subgroup of a real reductive structure on
`G i`, and that each `τ j`, `j ≠ i`, has a nonzero `K_j`-finite vector. Then `τ i` is tempered
for every Haar measure on `⁰G_i`. -/
theorem isTempered_factor_of_tensorRealization (RM : RealReductiveGroup 𝔸 M) (i : ι)
    (Ri : RealReductiveGroup 𝔹 (G i)) (f : (∀ j, G j) →* M) (hf : Continuous f)
    (g : M →* ∀ j, G j) (hg : Continuous g) (hfg : ∀ m, f (g m) = m) (hgf : ∀ y, g (f y) = y)
    {π : HilbertRepresentation.{uM, w} M} [Nontrivial π.Space]
    {τ : ∀ j, HilbertRepresentation.{u, v} (G j)}
    (R : HilbertRepresentation.TensorRealization (π.restrictHom f hf) τ)
    (Kf : ∀ j, Subgroup (G j)) (hK : ∀ m ∈ RM.maximalCompact, ∀ j, g m j ∈ Kf j)
    (hKi : Kf i ≤ Ri.maximalCompact)
    (hy : ∀ j, j ≠ i → ∃ y ∈ kFiniteVectors (linearRepresentation (τ j).action) (Kf j), y ≠ 0)
    [MeasurableSpace RM.zeroGroup] [BorelSpace RM.zeroGroup] (μ : Measure RM.zeroGroup)
    [μ.IsHaarMeasure] (hπ : IsTempered RM π μ)
    [MeasurableSpace Ri.zeroGroup] [BorelSpace Ri.zeroGroup] (ν : Measure Ri.zeroGroup)
    [ν.IsHaarMeasure] : IsTempered Ri (τ i) ν := by
  have : T2Space (G i) := Ri.t2Space
  have := Ri.locallyCompactSpace_zeroGroup
  have := Ri.secondCountableTopology_zeroGroup
  have := RM.locallyCompactSpace_zeroGroup
  have : Nontrivial (π.restrictHom f hf).Space := ‹Nontrivial π.Space›
  let pr : M →* G i := (Pi.evalMonoidHom G i).comp g
  have hpr : Continuous pr := (continuous_apply i).comp hg
  let inj : G i →* M := f.comp (MonoidHom.mulSingle G i)
  have hinj : Continuous inj := hf.comp (continuous_mulSingle i)
  let p : RM.zeroGroup →* Ri.zeroGroup := (pr.comp RM.zeroGroup.subtype).codRestrict
    Ri.zeroGroup fun z => map_mem_zeroGroup RM Ri pr hpr z.2
  let s : Ri.zeroGroup →* RM.zeroGroup := (inj.comp Ri.zeroGroup.subtype).codRestrict
    RM.zeroGroup fun z => map_mem_zeroGroup Ri RM inj hinj z.2
  have hp : Continuous p := (hpr.comp continuous_subtype_val).subtype_mk _
  have hs : Continuous s := (hinj.comp continuous_subtype_val).subtype_mk _
  have hgs : ∀ z : Ri.zeroGroup, g (s z : M) = Pi.mulSingle i (z : G i) := fun z => hgf _
  refine ⟨fun z a b => R.inner_action_factor i (z : G i) (fun a b => hπ.1 (s z) a b) a b,
    fun q hq v hv w hw => ?_⟩
  have hy' : ∀ j, ∃ y ∈ kFiniteVectors (linearRepresentation (τ j).action) (Kf j),
      j ≠ i → y ≠ 0 := by
    intro j
    by_cases hj : j = i
    · exact ⟨0, zero_mem _, fun h => (h hj).elim⟩
    · obtain ⟨y, hyK, hy0⟩ := hy j hj
      exact ⟨y, hyK, fun _ => hy0⟩
  choose y hyK hy0 using hy'
  have hfin : ∀ u ∈ kFiniteVectors (linearRepresentation (τ i).action) Ri.maximalCompact,
      R.map (Function.update y i u) ∈
        kFiniteVectors (linearRepresentation π.action) RM.maximalCompact := by
    intro u hu
    refine mem_kFiniteVectors_of_restrictHom π f hf hfg RM.maximalCompact
      (R.map_mem_kFiniteVectors (RM.maximalCompact.comap f) Kf
        (fun k hk j => by simpa only [hgf] using hK (f k) hk j) fun j => ?_)
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact mem_kFiniteVectors_of_le hKi hu
    · rw [Function.update_of_ne hj]
      exact hyK j
  have hmem := hπ.2 q hq _ (hfin v hv) _ (hfin w hw)
  refine R.memLp_coefficient_factor i (φ := g.comp RM.zeroGroup.subtype)
    (hg.comp continuous_subtype_val) hp hs (fun z => Subtype.ext ?_) Ri.zeroGroup.subtype
    (fun z => rfl) (fun z j hj => ?_) hy0 v w μ ν ?_
  · change g (s z : M) i = (z : G i)
    rw [hgs, Pi.mulSingle_eq_same]
  · change g (s z : M) j = 1
    rw [hgs, Pi.mulSingle_eq_of_ne hj]
  · have heq : (fun z : RM.zeroGroup => ⟪R.map (Function.update y i v),
        (π.restrictHom f hf).action ((g.comp RM.zeroGroup.subtype) z)
          (R.map (Function.update y i w))⟫_ℂ) = fun z : RM.zeroGroup =>
        ⟪R.map (Function.update y i v), π.action (z : M) (R.map (Function.update y i w))⟫_ℂ :=
      funext fun z => by
        change ⟪_, π.action (f (g z)) _⟫_ℂ = _
        rw [hfg]
        rfl
    rw [heq]
    exact hmem

end Tensor

section Blocks

variable {ι : Type x} {A : ι → Type u} {H : Type u}
  [∀ k, Group (A k)] [Group H] [∀ k, TopologicalSpace (A k)] [TopologicalSpace H]
  {M : Type uM} [Group M] [TopologicalSpace M]
  {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {𝔹 : Type*} [Ring 𝔹] [Algebra ℝ 𝔹] [FiniteDimensional ℝ 𝔹]
  [TopologicalSpace 𝔹] [IsModuleTopology ℝ 𝔹]

/-- The subgroups of the factors indexed by `Option ι`. -/
def leviSubgroups (Kf : ∀ k, Subgroup (A k)) (KH : Subgroup H) :
    ∀ o, Subgroup (LeviFactor A H o)
  | none => KH
  | some k => Kf k

/-- The inverse of the identification `∏_o LeviFactor A H o ≅ M`. -/
def leviCoordinates (e : ((∀ k, A k) × H) ≃ₜ* M) : M →* ∀ o, LeviFactor A H o :=
  (LeviFactor.optionEquiv A H).symm.toMulEquiv.toMonoidHom.comp e.symm.toMulEquiv.toMonoidHom

/-- The identification `∏_o LeviFactor A H o ≅ M` used by `leviPullback`. -/
def leviProduct (e : ((∀ k, A k) × H) ≃ₜ* M) : (∀ o, LeviFactor A H o) →* M :=
  (e.toMulEquiv.toMonoidHom).comp (LeviFactor.optionEquiv A H).toMulEquiv.toMonoidHom

/-- `leviProduct e` is continuous. -/
theorem continuous_leviProduct (e : ((∀ k, A k) × H) ≃ₜ* M) : Continuous (leviProduct e) :=
  e.continuous.comp (LeviFactor.optionEquiv A H).continuous

/-- `leviCoordinates e` is continuous. -/
theorem continuous_leviCoordinates (e : ((∀ k, A k) × H) ≃ₜ* M) :
    Continuous (leviCoordinates e) :=
  (LeviFactor.optionEquiv A H).symm.continuous.comp e.symm.continuous

/-- `leviCoordinates e` is a right inverse of `leviProduct e`. -/
theorem leviProduct_leviCoordinates (e : ((∀ k, A k) × H) ≃ₜ* M) (m : M) :
    leviProduct e (leviCoordinates e m) = m := by
  change e ((LeviFactor.optionEquiv A H) ((LeviFactor.optionEquiv A H).symm (e.symm m))) = m
  rw [ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]

/-- `leviCoordinates e` is a left inverse of `leviProduct e`. -/
theorem leviCoordinates_leviProduct (e : ((∀ k, A k) × H) ≃ₜ* M) (y : ∀ o, LeviFactor A H o) :
    leviCoordinates e (leviProduct e y) = y := by
  change (LeviFactor.optionEquiv A H).symm (e.symm (e ((LeviFactor.optionEquiv A H) y))) = y
  rw [ContinuousMulEquiv.symm_apply_apply, ContinuousMulEquiv.symm_apply_apply]

variable {e : ((∀ k, A k) × H) ≃ₜ* M} {π : HilbertRepresentation.{uM, w} M}
  {τ : ∀ k, HilbertRepresentation.{u, v} (A k)} {σ : HilbertRepresentation.{u, v} H}

/-- **Tempered factors of a block model.** Let `π` be a nonzero representation of `M`, tempered
for a Haar measure on `⁰M`, with a block model `τ, σ` along `e : ∏_k A k × H ≅ M`. Suppose the
coordinates of the maximal compact subgroup of `M` lie in subgroups `Kf k` and `KH`, that the
subgroup of the factor `o` lies in the maximal compact subgroup of a real reductive structure
`Ro` on that factor, and that every `τ k` and `σ` has a nonzero vector finite under its subgroup.
Then the factor `o` (that is `τ k` for `o = some k`, `σ` for `o = none`) is tempered for every
Haar measure on `⁰Ro`. -/
theorem IsHilbertBlockModel.isTempered_factor [Fintype ι] [DecidableEq ι]
    [∀ k, IsTopologicalGroup (A k)] [IsTopologicalGroup H] [IsTopologicalGroup M]
    [Nontrivial π.Space]
    (hB : IsHilbertBlockModel A H e π τ σ) (RM : RealReductiveGroup 𝔸 M) (o : Option ι)
    (Ro : RealReductiveGroup 𝔹 (LeviFactor A H o)) (Kf : ∀ k, Subgroup (A k))
    (KH : Subgroup H)
    (hK : ∀ m ∈ RM.maximalCompact, (∀ k, (e.symm m).1 k ∈ Kf k) ∧ (e.symm m).2 ∈ KH)
    (hKo : leviSubgroups Kf KH o ≤ Ro.maximalCompact)
    (hyA : ∀ k, ∃ y ∈ kFiniteVectors (linearRepresentation (τ k).action) (Kf k), y ≠ 0)
    (hyH : ∃ y ∈ kFiniteVectors (linearRepresentation σ.action) KH, y ≠ 0)
    [MeasurableSpace RM.zeroGroup] [BorelSpace RM.zeroGroup] (μ : Measure RM.zeroGroup)
    [μ.IsHaarMeasure] (hπ : IsTempered RM π μ)
    [mo : MeasurableSpace Ro.zeroGroup] [bo : BorelSpace Ro.zeroGroup] (ν : Measure Ro.zeroGroup)
    [hν : ν.IsHaarMeasure] : IsTempered Ro (LeviFactor.rep A H τ σ o) ν := by
  obtain ⟨R⟩ := hB
  refine isTempered_factor_of_tensorRealization RM o Ro (leviProduct e)
    (continuous_leviProduct e) (leviCoordinates e) (continuous_leviCoordinates e)
    (leviProduct_leviCoordinates e) (leviCoordinates_leviProduct e) R (leviSubgroups Kf KH)
    (fun m hm o' => ?_) hKo (fun o' _ => ?_) μ hπ ν
  · cases o' with
    | none => exact (hK m hm).2
    | some k => exact (hK m hm).1 k
  · cases o' with
    | none => exact hyH
    | some k => exact hyA k

end Blocks

section BC

open Langlands.Shimura Langlands.Shimura.KottwitzDual SplitBC SplitBC.LeviBlocks

variable (b : Family) {n : ℕ} (c : EvenOrthogonal.Cuts n)

/-- If the Levi matrix of `(a, h)` is unitary, `M* M = 1`, then so are the blocks `a k` and the
residual matrix `h`: the matrix is block diagonal with diagonal blocks `a k`, `h` and the
inverse transposes of the `a k`. -/
theorem leviHom_star_mul_self {K : Type*} [RCLike K] (a : c.Blocks K)
    (h : GeneralLinear (size b (n - c.last)) K)
    (H : star (leviHom b c K (a, h) : Matrix (Index b n) (Index b n) K) *
      (leviHom b c K (a, h) : Matrix (Index b n) (Index b n) K) = 1) :
    (∀ k, star (a k : Matrix (Fin (c.width k)) (Fin (c.width k)) K) *
      (a k : Matrix (Fin (c.width k)) (Fin (c.width k)) K) = 1) ∧
    star (h : Matrix (Index b (n - c.last)) (Index b (n - c.last)) K) *
      (h : Matrix (Index b (n - c.last)) (Index b (n - c.last)) K) = 1 := by
  rw [coe_leviHom, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex,
    Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv] at H
  have H' := congrArg (fun X => X.submatrix (cellEquiv c) (cellEquiv c)) H
  simp only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id,
    Matrix.submatrix_one_equiv] at H'
  simp only [coordMatrix, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at H'
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_inj, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_inj] at H'
  obtain ⟨h1, _, _, h2, _, _, _⟩ := H'
  refine ⟨fun k => ?_, h2⟩
  rw [cellMatrix, Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul,
    ← Matrix.blockDiagonal'_one, Matrix.blockDiagonal'_inj] at h1
  exact congrFun h1 k

variable {K : Type*} [RCLike K] [IsModuleTopology ℝ (Mat b n K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (Mat b n K)).IsPositive)
  [IsModuleTopology ℝ (Mat b (n - c.last) K)]
  (hp' : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (Mat b (n - c.last) K)).IsPositive)

/-- The coordinates of an element of the maximal compact subgroup of a standard Levi subgroup
of `Sp_{2n}` or `SO_{2n+1}` are unitary: the blocks satisfy `g_k* g_k = 1` and the residual
coordinate lies in the maximal compact subgroup of the residual group. -/
theorem bcLeviEquiv_symm_mem_maximalCompact (m : (bcStandard b n K hp c).pair.leviSubgroup)
    (hm : m ∈ (bcStandard b n K hp c).pair.leviGroup.maximalCompact) :
    (∀ k, star (((bcLeviEquiv b n K hp c).symm m).1 k :
        Matrix (Fin (c.width k)) (Fin (c.width k)) K) *
      (((bcLeviEquiv b n K hp c).symm m).1 k : Matrix (Fin (c.width k)) (Fin (c.width k)) K) =
        1) ∧
    ((bcLeviEquiv b n K hp c).symm m).2 ∈ (bcGroup b (n - c.last) K hp').maximalCompact := by
  obtain ⟨⟨a, h⟩, rfl⟩ := (bcLeviEquiv b n K hp c).surjective m
  rw [ContinuousMulEquiv.symm_apply_apply]
  rw [ParabolicPair.leviGroup_maximalCompact, Subgroup.mem_subgroupOf,
    RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self] at hm
  have H := leviHom_star_mul_self b c a (h : GeneralLinear (size b (n - c.last)) K) hm
  refine ⟨H.1, ?_⟩
  rw [RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self]
  exact H.2

end BC

section BCModels

open Langlands.Shimura Langlands.Shimura.KottwitzDual SplitBC

variable (b : Family) {n : ℕ} (c : EvenOrthogonal.Cuts n)

/-- **Tempered factors of real Levi subgroups of `Sp_{2n}` and `SO_{2n+1}`.** Let `π` be a
nonzero representation of the standard Levi subgroup `∏_k GL_{width k}(ℝ) × G_{n - c.last}`,
tempered for a Haar measure on its zero group, and the completed tensor product of
representations `τ k` of the blocks and `σ` of the residual group. Then every `τ k` is tempered
for every Haar measure on `{g | |det g| = 1}`, and `σ` is tempered for every Haar measure on the
zero group of the residual group. -/
theorem bcReal_isTempered_factors
    {π : HilbertRepresentation.{0, w}
      (bcStandard b n ℝ (isPositive_ofStar_realMatrix _) c).pair.leviSubgroup}
    [Nontrivial π.Space]
    {τ : ∀ k : c.ends, HilbertRepresentation.{0, v}
      (Matrix.GeneralLinearGroup (Fin (c.width k)) ℝ)}
    {σ : HilbertRepresentation.{0, v} (points b (n - c.last) ℝ)}
    (hB : IsHilbertBlockModel _ _ (bcLeviEquiv b n ℝ (isPositive_ofStar_realMatrix _) c) π τ σ)
    [MeasurableSpace (bcStandard b n ℝ (isPositive_ofStar_realMatrix _) c).pair.leviGroup.zeroGroup]
    [BorelSpace (bcStandard b n ℝ (isPositive_ofStar_realMatrix _) c).pair.leviGroup.zeroGroup]
    (μ : Measure (bcStandard b n ℝ (isPositive_ofStar_realMatrix _) c).pair.leviGroup.zeroGroup)
    [μ.IsHaarMeasure]
    (hπ : IsTempered (bcStandard b n ℝ (isPositive_ofStar_realMatrix _) c).pair.leviGroup π μ) :
    (∀ (k : c.ends) [MeasurableSpace (glReal (c.width k)).zeroGroup]
      [BorelSpace (glReal (c.width k)).zeroGroup] (ν : Measure (glReal (c.width k)).zeroGroup),
        ν.IsHaarMeasure → IsTempered (glReal (c.width k)) (τ k) ν) ∧
    ∀ [MeasurableSpace (bcReal b (n - c.last)).zeroGroup]
      [BorelSpace (bcReal b (n - c.last)).zeroGroup]
      (ν : Measure (bcReal b (n - c.last)).zeroGroup), ν.IsHaarMeasure →
        IsTempered (bcReal b (n - c.last)) σ ν := by
  obtain ⟨R⟩ := id hB
  have : Nontrivial (leviPullback _ _ (bcLeviEquiv b n ℝ (isPositive_ofStar_realMatrix _) c)
    π).Space := ‹Nontrivial π.Space›
  have hyA (k : c.ends) : ∃ y ∈ kFiniteVectors (linearRepresentation (τ k).action)
      (glReal (c.width k)).maximalCompact, y ≠ 0 := by
    have : Nontrivial (τ k).Space := R.nontrivial_factor (some k)
    exact exists_ne_zero_mem_kFiniteVectors (glReal (c.width k)) (τ k)
  have hyH : ∃ y ∈ kFiniteVectors (linearRepresentation σ.action)
      (bcReal b (n - c.last)).maximalCompact, y ≠ 0 := by
    have : Nontrivial σ.Space := R.nontrivial_factor none
    exact exists_ne_zero_mem_kFiniteVectors (bcReal b (n - c.last)) σ
  have hK : ∀ m ∈ (bcStandard b n ℝ (isPositive_ofStar_realMatrix _) c).pair.leviGroup.maximalCompact,
      (∀ k, ((bcLeviEquiv b n ℝ (isPositive_ofStar_realMatrix _) c).symm m).1 k ∈
        (glReal (c.width k)).maximalCompact) ∧
      ((bcLeviEquiv b n ℝ (isPositive_ofStar_realMatrix _) c).symm m).2 ∈
        (bcReal b (n - c.last)).maximalCompact := by
    intro m hm
    obtain ⟨h1, h2⟩ := bcLeviEquiv_symm_mem_maximalCompact b c (isPositive_ofStar_realMatrix _)
      (isPositive_ofStar_realMatrix _) m hm
    refine ⟨fun k => ((generalLinearStructure (c.width k)).1.1 _).2 ?_, h2⟩
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact h1 k
  refine ⟨fun k => ?_, ?_⟩
  · intro m₀ b₀ ν hν
    exact hB.isTempered_factor _ (some k) (glReal (c.width k)) _ _ hK le_rfl hyA hyH μ hπ (mo := m₀) (bo := b₀) ν
      (hν := hν)
  · intro m₀ b₀ ν hν
    exact hB.isTempered_factor _ none (bcReal b (n - c.last)) _ _ hK le_rfl hyA hyH μ hπ (mo := m₀) (bo := b₀) ν
      (hν := hν)

/-- **Tempered factors of complex Levi subgroups of `Sp_{2n}` and `SO_{2n+1}`.** The complex
counterpart of `bcReal_isTempered_factors`: the blocks `τ k` of `GL_{width k}(ℂ)` are tempered
for every Haar measure on `{g | |det g| = 1}`, and `σ` for every Haar measure on the zero group of
the residual group. -/
theorem bcComplex_isTempered_factors
    {π : HilbertRepresentation.{0, w}
      (bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c).pair.leviSubgroup}
    [Nontrivial π.Space]
    {τ : ∀ k : c.ends, HilbertRepresentation.{0, v}
      (Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ)}
    {σ : HilbertRepresentation.{0, v} (points b (n - c.last) ℂ)}
    (hB : IsHilbertBlockModel _ _ (bcLeviEquiv b n ℂ (isPositive_ofStar_complexMatrix _) c) π τ σ)
    [MeasurableSpace
      (bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c).pair.leviGroup.zeroGroup]
    [BorelSpace (bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c).pair.leviGroup.zeroGroup]
    (μ : Measure
      (bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c).pair.leviGroup.zeroGroup)
    [μ.IsHaarMeasure]
    (hπ : IsTempered (bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c).pair.leviGroup π
      μ) :
    (∀ (k : c.ends) [MeasurableSpace (glComplex (c.width k)).zeroGroup]
      [BorelSpace (glComplex (c.width k)).zeroGroup]
      (ν : Measure (glComplex (c.width k)).zeroGroup),
        ν.IsHaarMeasure → IsTempered (glComplex (c.width k)) (τ k) ν) ∧
    ∀ [MeasurableSpace (bcComplex b (n - c.last)).zeroGroup]
      [BorelSpace (bcComplex b (n - c.last)).zeroGroup]
      (ν : Measure (bcComplex b (n - c.last)).zeroGroup), ν.IsHaarMeasure →
        IsTempered (bcComplex b (n - c.last)) σ ν := by
  obtain ⟨R⟩ := id hB
  have : Nontrivial (leviPullback _ _ (bcLeviEquiv b n ℂ (isPositive_ofStar_complexMatrix _) c)
    π).Space := ‹Nontrivial π.Space›
  have hyA (k : c.ends) : ∃ y ∈ kFiniteVectors (linearRepresentation (τ k).action)
      (glComplex (c.width k)).maximalCompact, y ≠ 0 := by
    have : Nontrivial (τ k).Space := R.nontrivial_factor (some k)
    exact exists_ne_zero_mem_kFiniteVectors (glComplex (c.width k)) (τ k)
  have hyH : ∃ y ∈ kFiniteVectors (linearRepresentation σ.action)
      (bcComplex b (n - c.last)).maximalCompact, y ≠ 0 := by
    have : Nontrivial σ.Space := R.nontrivial_factor none
    exact exists_ne_zero_mem_kFiniteVectors (bcComplex b (n - c.last)) σ
  have hK : ∀ m ∈
      (bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c).pair.leviGroup.maximalCompact,
      (∀ k, ((bcLeviEquiv b n ℂ (isPositive_ofStar_complexMatrix _) c).symm m).1 k ∈
        (glComplex (c.width k)).maximalCompact) ∧
      ((bcLeviEquiv b n ℂ (isPositive_ofStar_complexMatrix _) c).symm m).2 ∈
        (bcComplex b (n - c.last)).maximalCompact := by
    intro m hm
    obtain ⟨h1, h2⟩ := bcLeviEquiv_symm_mem_maximalCompact b c
      (isPositive_ofStar_complexMatrix _) (isPositive_ofStar_complexMatrix _) m hm
    exact ⟨fun k => ((generalLinearStructure (c.width k)).2.1.1 _).2 (h1 k), h2⟩
  refine ⟨fun k => ?_, ?_⟩
  · intro m₀ b₀ ν hν
    exact hB.isTempered_factor _ (some k) (glComplex (c.width k)) _ _ hK le_rfl hyA hyH μ hπ (mo := m₀) (bo := b₀) ν
      (hν := hν)
  · intro m₀ b₀ ν hν
    exact hB.isTempered_factor _ none (bcComplex b (n - c.last)) _ _ hK le_rfl hyA hyH μ hπ (mo := m₀) (bo := b₀) ν
      (hν := hν)

end BCModels

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
