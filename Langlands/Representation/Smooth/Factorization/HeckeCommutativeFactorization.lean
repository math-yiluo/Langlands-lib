import Langlands.Shimura.LevelHeckeAlgebra
import Langlands.Representation.Compact.CharZeroAverage
import Langlands.Representation.CommutingFamilyUniqueness
import Langlands.Representation.Category.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Factorization of a representation of a product through a commutative Hecke algebra

Let `ρ` be an admissible representation of `G₁ × G₂` over a field `K`, where `G₁` is a
topological group and `G₂` a group with a topology. Suppose `ρ` is irreducible after
extension to an algebraically closed field `k` of characteristic zero. If a compact open
subgroup `L` of `G₁` has nonzero fixed vectors in the restriction of `ρ` to `G₁ × 1` and a
commutative Hecke algebra `LevelHecke.LevelHeckeAlgebra k L.subgroup`, then `ρ` is a tensor
product `π₁ ⊠ π₂` over `K`, with `π₁` smooth (`exists_equiv_tprod`).
See `HeckeCommutativeFactorization.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.HeckeFactorization

open Langlands.Shimura Langlands.Shimura.LevelHecke Langlands.Compact.CharZero

/-! ## Generalities -/

section General

/-- On a representation of a product, the action of `(g₁, g₂)` is the action of `(g₁, 1)`
after that of `(1, g₂)`. -/
theorem apply_pair {R G₁ G₂ V : Type*} [CommRing R] [Group G₁] [Group G₂] [AddCommGroup V]
    [Module R V] (ρ : Representation R (G₁ × G₂) V) (g : G₁ × G₂) (v : V) :
    ρ g v = ρ (g.1, 1) (ρ (1, g.2) v) := by
  rw [← Module.End.mul_apply, ← map_mul]
  congr 2
  ext <;> simp

/-- The actions of the two factors commute. -/
theorem apply_comm {R G₁ G₂ V : Type*} [CommRing R] [Group G₁] [Group G₂] [AddCommGroup V]
    [Module R V] (ρ : Representation R (G₁ × G₂) V) (g₁ : G₁) (g₂ : G₂) (v : V) :
    ρ (g₁, 1) (ρ (1, g₂) v) = ρ (1, g₂) (ρ (g₁, 1) v) := by
  rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
  congr 2
  ext <;> simp

/-- Composition with a continuous homomorphism preserves smoothness. -/
theorem isSmooth_comp {R G H V : Type*} [CommRing R] [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] [AddCommGroup V] [Module R V] {ρ : Representation R G V}
    (hρ : IsSmooth ρ) (f : H →* G) (hf : Continuous f) : IsSmooth (ρ.comp f) := by
  intro v
  obtain ⟨O, hO⟩ := hρ v
  exact ⟨O.comap f hf, fun h => hO ⟨f h, OpenSubgroup.mem_comap.mp h.2⟩⟩

/-- An endomorphism of a nonzero finite-dimensional stable subspace over an algebraically
closed field has an eigenvector there. -/
theorem exists_eigenvector_of_mapsTo {k X : Type*} [Field k] [IsAlgClosed k] [AddCommGroup X]
    [Module k X] (T : X →ₗ[k] X) (F : Submodule k X) [FiniteDimensional k F] (hF : F ≠ ⊥)
    (hT : ∀ x ∈ F, T x ∈ F) : ∃ c : k, ∃ x ∈ F, x ≠ 0 ∧ T x = c • x := by
  have : Nontrivial F := Submodule.nontrivial_iff_ne_bot.mpr hF
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (T.restrict hT)
  obtain ⟨y, hy⟩ := hc.exists_hasEigenvector
  refine ⟨c, y, y.2, fun h => hy.2 (Subtype.ext h), ?_⟩
  exact congrArg Subtype.val hy.apply_eq_smul

end General

/-! ## Extension of scalars -/

section BaseChange

variable {K k V : Type*} [Field K] [Field k] [Algebra K k] [AddCommGroup V] [Module K V]

/-- The extension of scalars `k ⊗[K] ρ` of a representation `ρ` over `K`. -/
abbrev extendScalars {G : Type*} [Group G] (ρ : Representation K G V) :
    Representation k G (k ⊗[K] V) :=
  (Module.End.baseChangeHom K k V).toMonoidHom.comp ρ

theorem extendScalars_apply {G : Type*} [Group G] (ρ : Representation K G V) (g : G)
    (t : k ⊗[K] V) : extendScalars (k := k) ρ g t = (ρ g).baseChange k t := rfl

/-- The fixed vectors of an extension of scalars are the extension of scalars of the fixed
vectors: in a basis of `k` over `K`, the coefficients of a fixed tensor are fixed. -/
theorem fixedVectors_extendScalars {G : Type*} [Group G] (ρ : Representation K G V)
    (H : Subgroup G) :
    fixedVectors (extendScalars (k := k) ρ) H = (fixedVectors ρ H).baseChange k := by
  classical
  apply le_antisymm
  · intro t ht
    have ht' : ∀ h : H, (ρ (h : G)).baseChange k t = t := fun h => ht h
    let b := Module.Free.chooseBasis K k
    let e := TensorProduct.equivFinsuppOfBasisLeft (N := V) b
    have hcoeff : ∀ (g : G) (s : k ⊗[K] V) (i : Module.Free.ChooseBasisIndex K k),
        e (((ρ g).baseChange k) s) i = ρ g (e s i) := by
      intro g s i
      induction s using TensorProduct.inductionOn with
      | tmul m x =>
        rw [LinearMap.baseChange_tmul, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
          TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul]
      | add s s' hs hs' => simp only [map_add, Finsupp.add_apply, hs, hs']
    have hfix : ∀ i, e t i ∈ fixedVectors ρ H := by
      intro i h
      change ρ (h : G) (e t i) = e t i
      rw [← hcoeff]
      exact congrArg (fun s => e s i) (ht' h)
    have hsum : (e t).sum (fun i x => b i ⊗ₜ[K] x) = t := by
      rw [← TensorProduct.equivFinsuppOfBasisLeft_symm_apply, LinearEquiv.symm_apply_apply]
    rw [← hsum]
    exact Submodule.finsuppSum_mem _ _ _ _ fun i _ =>
      Submodule.tmul_mem_baseChange_of_mem _ (hfix i)
  · rintro _ ⟨u, rfl⟩ h
    induction u using TensorProduct.inductionOn with
    | tmul a v =>
      change (ρ (h : G)).baseChange k ((fixedVectors ρ H).subtype.baseChange k (a ⊗ₜ v)) =
        (fixedVectors ρ H).subtype.baseChange k (a ⊗ₜ v)
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, Submodule.subtype_apply]
      exact congrArg (fun w : V => a ⊗ₜ[K] w) (v.property h)
    | add s t hs ht =>
      change (ρ (h : G)).baseChange k ((fixedVectors ρ H).subtype.baseChange k (s + t)) =
        (fixedVectors ρ H).subtype.baseChange k (s + t)
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hs ht

/-- The extension of scalars of a smooth representation is smooth. -/
theorem isSmooth_extendScalars {G : Type*} [Group G] [TopologicalSpace G]
    {ρ : Representation K G V} (hρ : IsSmooth ρ) : IsSmooth (extendScalars (k := k) ρ) := by
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul a v =>
    obtain ⟨O, hO⟩ := hρ v
    refine ⟨O, fun h => ?_⟩
    change (ρ (h : G)).baseChange k (a ⊗ₜ v) = a ⊗ₜ v
    rw [LinearMap.baseChange_tmul]
    exact congrArg (fun w : V => a ⊗ₜ[K] w) (hO h)
  | add s t hs ht =>
    obtain ⟨O, hO⟩ := hs
    obtain ⟨O', hO'⟩ := ht
    refine ⟨O ⊓ O', fun h => ?_⟩
    have h₁ : (h : G) ∈ O := (Subgroup.mem_inf.mp h.2).1
    have h₂ : (h : G) ∈ O' := (Subgroup.mem_inf.mp h.2).2
    change extendScalars (k := k) ρ (h : G) (s + t) = s + t
    rw [map_add]
    exact congrArg₂ (· + ·) (hO ⟨h, h₁⟩) (hO' ⟨h, h₂⟩)

/-- The extension of scalars of an admissible representation is admissible. -/
theorem isAdmissible_extendScalars {G : Type*} [Group G] [TopologicalSpace G]
    {ρ : Representation K G V} (hρ : IsAdmissible ρ) :
    IsAdmissible (extendScalars (k := k) ρ) := by
  refine ⟨isSmooth_extendScalars hρ.1, fun O => ?_⟩
  have := hρ.2 O
  rw [fixedVectors_extendScalars]
  exact Module.Finite.range _

/-- A `K`-linear retraction `l : k → K` of the inclusion, `l 1 = 1`. -/
theorem exists_retraction : ∃ l : k →ₗ[K] K, l 1 = 1 := by
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K k)
    (LinearMap.ker_eq_bot.mpr (algebraMap K k).injective)
  refine ⟨l, ?_⟩
  have := LinearMap.congr_fun hl 1
  simpa using this

/-- The descent map `k ⊗[K] V → V`, `a ⊗ v ↦ l(a) v`, for a retraction `l`. -/
def descent (l : k →ₗ[K] K) : k ⊗[K] V →ₗ[K] V :=
  (TensorProduct.lid K V).toLinearMap ∘ₗ TensorProduct.map l LinearMap.id

theorem descent_tmul (l : k →ₗ[K] K) (a : k) (v : V) : descent l (a ⊗ₜ[K] v) = l a • v := by
  simp [descent]

theorem descent_one_tmul {l : k →ₗ[K] K} (hl : l 1 = 1) (v : V) :
    descent l ((1 : k) ⊗ₜ[K] v) = v := by
  rw [descent_tmul, hl, one_smul]

/-- The descent map sends the extension of scalars of a subspace into the subspace. -/
theorem descent_mem (l : k →ₗ[K] K) (S : Submodule K V) {t : k ⊗[K] V}
    (ht : t ∈ S.baseChange k) : descent l t ∈ S := by
  obtain ⟨u, rfl⟩ := ht
  induction u using TensorProduct.inductionOn with
  | tmul a s =>
    rw [LinearMap.baseChange_tmul, Submodule.subtype_apply, descent_tmul]
    exact S.smul_mem _ s.2
  | add s t hs ht =>
    rw [map_add, map_add]
    exact S.add_mem hs ht

/-- The extension of scalars of a subspace stable under `f` is stable under `1 ⊗ f`. -/
theorem baseChange_stable {S : Submodule K V} {f : V →ₗ[K] V} (hf : ∀ v ∈ S, f v ∈ S)
    {t : k ⊗[K] V} (ht : t ∈ S.baseChange k) : f.baseChange k t ∈ S.baseChange k := by
  obtain ⟨u, rfl⟩ := ht
  induction u using TensorProduct.inductionOn with
  | tmul a s =>
    rw [LinearMap.baseChange_tmul, Submodule.subtype_apply, LinearMap.baseChange_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem _ (hf _ s.2)
  | add s t hs ht =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hs ht

theorem baseChange_ne_bot {S : Submodule K V} (hS : S ≠ ⊥) : S.baseChange k ≠ ⊥ := by
  obtain ⟨l, hl⟩ := exists_retraction (K := K) (k := k)
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  intro h
  have hmem : (1 : k) ⊗ₜ[K] s ∈ S.baseChange k := Submodule.tmul_mem_baseChange_of_mem _ hs
  rw [h, Submodule.mem_bot] at hmem
  apply hs0
  rw [← descent_one_tmul hl s, hmem, map_zero]

/-- Absolute irreducibility gives irreducibility: a nonzero stable subspace over `K` extends
to a nonzero stable subspace over `k`. -/
theorem eq_top_of_extendScalars {G : Type*} [Group G] (ρ : Representation K G V)
    (hirr : ∀ S : Submodule k (k ⊗[K] V), S ≠ ⊥ →
      (∀ g, ∀ t ∈ S, extendScalars (k := k) ρ g t ∈ S) → S = ⊤)
    (S : Submodule K V) (hS : S ≠ ⊥) (hst : ∀ g, ∀ v ∈ S, ρ g v ∈ S) : S = ⊤ := by
  obtain ⟨l, hl⟩ := exists_retraction (K := K) (k := k)
  have htop := hirr (S.baseChange k) (baseChange_ne_bot hS) fun g t ht =>
    baseChange_stable (hst g) ht
  refine eq_top_iff.mpr fun v _ => ?_
  rw [← descent_one_tmul hl v]
  exact descent_mem l S (htop ▸ Submodule.mem_top)

end BaseChange

/-! ## The fixed vectors of the first factor over an algebraically closed field -/

section Closed

variable {k : Type} [Field k]
variable {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
variable {V : Type} [AddCommGroup V] [Module k V]
variable (σ : Representation k (G₁ × G₂) V) (L : CompactOpenLevel G₁)

/-- The vectors fixed by `L × 1`. -/
abbrev firstFixed : Submodule k V := fixedVectors (σ.comp (MonoidHom.inl G₁ G₂)) L.subgroup

variable (k) in
/-- The Hecke algebra `k[G₁/L]^L` of the level. -/
abbrev Hecke := LevelHeckeAlgebra k L.subgroup

variable {σ L}

omit [TopologicalSpace G₂] in
theorem mem_firstFixed {v : V} : v ∈ firstFixed σ L ↔ ∀ l ∈ L.subgroup, σ (l, 1) v = v :=
  ⟨fun h l hl => h ⟨l, hl⟩, fun h l => h l l.2⟩

omit [TopologicalSpace G₂] in
/-- The second factor preserves the vectors fixed by `L × 1`. -/
theorem second_mem_firstFixed {v : V} (hv : v ∈ firstFixed σ L) (g : G₂) :
    σ (1, g) v ∈ firstFixed σ L := by
  rw [mem_firstFixed] at hv ⊢
  intro l hl
  rw [apply_comm, hv l hl]

omit [TopologicalSpace G₂] in
theorem heckeAct_second (a : HeckeSpace k L.subgroup L.subgroup) {v : V}
    (hv : v ∈ firstFixed σ L) (g : G₂) :
    (heckeAct (σ.comp (MonoidHom.inl G₁ G₂)) L.subgroup L.subgroup a
        ⟨σ (1, g) v, second_mem_firstFixed hv g⟩ : V) =
      σ (1, g) (heckeAct (σ.comp (MonoidHom.inl G₁ G₂)) L.subgroup L.subgroup a ⟨v, hv⟩) := by
  rw [heckeAct_apply, heckeAct_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun q _ => ?_
  rw [map_smul]
  congr 1
  exact apply_comm σ _ g v

omit [TopologicalSpace G₂] in
/-- The Hecke operators commute with the second factor. -/
theorem second_heckeSmul (h : Hecke k L) {v : V} (hv : v ∈ firstFixed σ L) (g : G₂) :
    ((h • (⟨σ (1, g) v, second_mem_firstFixed hv g⟩ : firstFixed σ L) : firstFixed σ L) : V) =
      σ (1, g) ((h • (⟨v, hv⟩ : firstFixed σ L) : firstFixed σ L) : V) :=
  heckeAct_second h hv g

variable (hσ : IsSmooth σ)

include hσ in
theorem isSmooth_first : IsSmooth (σ.comp (MonoidHom.inl G₁ G₂)) :=
  isSmooth_comp hσ _ (continuous_id.prodMk continuous_const)

variable [CharZero k] [IsTopologicalGroup G₁]

variable (L) in
/-- The averaging projection onto the vectors fixed by `L × 1`. -/
def average : V →ₗ[k] V :=
  averageMap (σ.comp (MonoidHom.inl G₁ G₂)) (isSmooth_first hσ) L.openSubgroup L.isCompact

theorem average_mem (v : V) : average L hσ v ∈ firstFixed σ L :=
  averageMap_mem_fixedVectors _ _ _ _ v

theorem average_eq {v : V} (hv : v ∈ firstFixed σ L) : average L hσ v = v :=
  averageMap_id _ _ _ _ v hv

/-- The extension `v ↦ h • average v` of a Hecke operator to all vectors. -/
def heckeExt (h : Hecke k L) : V →ₗ[k] V :=
  (firstFixed σ L).subtype ∘ₗ heckeAct (σ.comp (MonoidHom.inl G₁ G₂)) L.subgroup L.subgroup h ∘ₗ
    (average L hσ).codRestrict (firstFixed σ L) (average_mem hσ)

theorem heckeExt_coe (h : Hecke k L) (x : firstFixed σ L) :
    heckeExt hσ h (x : V) = ((h • x : firstFixed σ L) : V) := by
  have e : (⟨average L hσ x, average_mem hσ x⟩ : firstFixed σ L) = x :=
    Subtype.ext (average_eq hσ x.2)
  change ((heckeAct (σ.comp (MonoidHom.inl G₁ G₂)) L.subgroup L.subgroup h
    ⟨average L hσ x, average_mem hσ x⟩ : firstFixed σ L) : V) = _
  rw [e]
  rfl

theorem heckeExt_apply {h : Hecke k L} {v : V} (hv : v ∈ firstFixed σ L) :
    heckeExt hσ h v = ((h • (⟨v, hv⟩ : firstFixed σ L) : firstFixed σ L) : V) :=
  heckeExt_coe hσ h ⟨v, hv⟩

theorem heckeExt_mem (h : Hecke k L) (v : V) : heckeExt hσ h v ∈ firstFixed σ L :=
  Subtype.property _

theorem heckeExt_mul {h h' : Hecke k L} {v : V} (hv : v ∈ firstFixed σ L) :
    heckeExt hσ h (heckeExt hσ h' v) = heckeExt hσ (h * h') v := by
  rw [heckeExt_apply hσ hv (h := h'), heckeExt_coe, heckeExt_apply hσ hv, mul_smul]

theorem heckeExt_second (h : Hecke k L) {v : V} (hv : v ∈ firstFixed σ L) (g : G₂) :
    heckeExt hσ h (σ (1, g) v) = σ (1, g) (heckeExt hσ h v) := by
  rw [heckeExt_apply hσ (second_mem_firstFixed hv g), heckeExt_apply hσ hv,
    second_heckeSmul]

/-- The averaging lemma: `average(σ(g, 1) v)` is the double coset operator `[L g L] v` divided
by the number of cosets in `L g L / L`. -/
theorem average_first (g : G₁) {v : V} (hv : v ∈ firstFixed σ L) :
    average L hσ (σ (g, 1) v) =
      heckeExt hσ ((Fintype.card (HeckeCosets L L g) : k)⁻¹ • doubleCoset L g) v := by
  rw [heckeExt_apply hσ hv]
  have hsum : (((doubleCoset L g : Hecke k L) • (⟨v, hv⟩ : firstFixed σ L) :
      firstFixed σ L) : V) =
      ∑ q : HeckeCosets L L g, σ ((q.out : G₁) * g, 1) v := by
    rw [doubleCoset_smul, heckeOperator_apply_out]
    rfl
  have havg : average L hσ (((doubleCoset L g : Hecke k L) • (⟨v, hv⟩ : firstFixed σ L) :
      firstFixed σ L) : V) =
      (Fintype.card (HeckeCosets L L g) : k) • average L hσ (σ (g, 1) v) := by
    rw [hsum, map_sum, Nat.cast_smul_eq_nsmul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun q _ => ?_
    have e : σ ((q.out : G₁) * g, 1) v = σ.comp (MonoidHom.inl G₁ G₂) (q.out : G₁)
        (σ (g, 1) v) := by
      rw [MonoidHom.comp_apply, MonoidHom.inl_apply, ← Module.End.mul_apply, ← map_mul]
      congr 2
      ext <;> simp
    rw [e]
    exact averageMap_apply_rho _ _ L.openSubgroup L.isCompact ⟨(q.out : G₁), q.out.2⟩ _
  rw [average_eq hσ (Subtype.property _)] at havg
  have hcard : (Fintype.card (HeckeCosets L L g) : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [smul_assoc, Submodule.coe_smul, havg, smul_smul, inv_mul_cancel₀ hcard, one_smul]

variable (hirr : ∀ S : Submodule k V, S ≠ ⊥ → (∀ g, ∀ v ∈ S, σ g v ∈ S) → S = ⊤)

include hirr in
/-- The vectors fixed by `L × 1` form a simple module under the Hecke algebra and the second
factor. -/
theorem firstFixed_le_of_stable (S : Submodule k V) (hSW : S ≤ firstFixed σ L) (hS0 : S ≠ ⊥)
    (hS₂ : ∀ g : G₂, ∀ v ∈ S, σ (1, g) v ∈ S)
    (hSH : ∀ h : Hecke k L, ∀ v ∈ S, heckeExt hσ h v ∈ S) : firstFixed σ L ≤ S := by
  let T : Submodule k V :=
    { carrier := {v | ∀ g, average L hσ (σ g v) ∈ S}
      add_mem' := fun ha hb g => by rw [map_add, map_add]; exact S.add_mem (ha g) (hb g)
      zero_mem' := fun g => by rw [map_zero, map_zero]; exact S.zero_mem
      smul_mem' := fun c v hv g => by rw [map_smul, map_smul]; exact S.smul_mem c (hv g) }
  have hT : T = ⊤ := by
    refine hirr T ?_ fun g v hv g' => ?_
    · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS0
      refine fun h => hx0 ?_
      have hxT : x ∈ T := fun g => by
        rw [apply_pair σ g x, average_first hσ g.1 (hSW (hS₂ g.2 x hx))]
        exact hSH _ _ (hS₂ g.2 x hx)
      rw [h] at hxT
      exact (Submodule.mem_bot k).mp hxT
    · rw [← Module.End.mul_apply (σ g') (σ g) v, ← map_mul]
      exact hv _
  intro v hv
  have hvT : v ∈ T := hT ▸ Submodule.mem_top
  have := hvT 1
  rwa [map_one, Module.End.one_apply, average_eq hσ hv] at this

variable {O₂ : OpenSubgroup G₂} {x₀ : V} (hx₀ : x₀ ∈ firstFixed σ L) (hx₀0 : x₀ ≠ 0)
  (hx₀O : ∀ g ∈ O₂, σ (1, g) x₀ = x₀)

omit [CharZero k] [IsTopologicalGroup G₁] in
/-- A vector fixed by `L × O₂` is fixed by `L × 1` and by `1 × O₂`. -/
theorem mem_prodFixed_iff {v : V} : v ∈ fixedVectors σ (L.openSubgroup.prod O₂).toSubgroup ↔
    v ∈ firstFixed σ L ∧ ∀ g ∈ O₂, σ (1, g) v = v := by
  constructor
  · intro h
    refine ⟨fun l => h ⟨((l : G₁), 1), ?_⟩, fun g hg => h ⟨(1, g), ?_⟩⟩
    · rw [OpenSubgroup.toSubgroup_prod]; exact ⟨l.2, one_mem _⟩
    · rw [OpenSubgroup.toSubgroup_prod]; exact ⟨one_mem _, hg⟩
  · rintro ⟨h₁, h₂⟩ ⟨g, hg⟩
    rw [OpenSubgroup.toSubgroup_prod] at hg
    change σ g v = v
    rw [apply_pair, h₂ g.2 hg.2]
    exact h₁ ⟨g.1, hg.1⟩

omit [CharZero k] [IsTopologicalGroup G₁] in
include hx₀ hx₀0 hx₀O in
theorem prodFixed_ne_bot : fixedVectors σ (L.openSubgroup.prod O₂).toSubgroup ≠ ⊥ := by
  intro h
  have : x₀ ∈ fixedVectors σ (L.openSubgroup.prod O₂).toSubgroup :=
    mem_prodFixed_iff.mpr ⟨hx₀, hx₀O⟩
  rw [h] at this
  exact hx₀0 ((Submodule.mem_bot k).mp this)

omit [CharZero k] [IsTopologicalGroup G₁] in
include hσ in
/-- A nonzero vector fixed by `L × 1` is fixed by `1 × O₂` for some open subgroup `O₂`. -/
theorem exists_secondFixed (hW : firstFixed σ L ≠ ⊥) :
    ∃ (O₂ : OpenSubgroup G₂) (x₀ : V), x₀ ∈ firstFixed σ L ∧ x₀ ≠ 0 ∧
      ∀ g ∈ O₂, σ (1, g) x₀ = x₀ := by
  obtain ⟨x₀, hx₀, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨O, hO⟩ := hσ x₀
  exact ⟨O.comap (MonoidHom.inr G₁ G₂) (continuous_const.prodMk continuous_id), x₀, hx₀, hx₀0,
    fun g hg => hO ⟨_, OpenSubgroup.mem_comap.mp hg⟩⟩

variable [FiniteDimensional k (fixedVectors σ (L.openSubgroup.prod O₂).toSubgroup)]
variable [IsAlgClosed k]
variable (hcomm : ∀ a b : Hecke k L, a * b = b * a)

include hirr hx₀ hx₀0 hx₀O hcomm in
/-- Every element of the commutative Hecke algebra acts on the vectors fixed by `L × 1` by a
scalar. -/
theorem exists_heckeExt_eq_smul (h : Hecke k L) :
    ∃ c : k, ∀ v ∈ firstFixed σ L, heckeExt hσ h v = c • v := by
  obtain ⟨c, x₁, hx₁, hx₁0, hc⟩ := exists_eigenvector_of_mapsTo (heckeExt hσ h)
    (fixedVectors σ (L.openSubgroup.prod O₂).toSubgroup) (prodFixed_ne_bot hx₀ hx₀0 hx₀O)
    (fun v hv => by
      obtain ⟨hv₁, hv₂⟩ := mem_prodFixed_iff.mp hv
      refine mem_prodFixed_iff.mpr ⟨heckeExt_mem hσ h v, fun g hg => ?_⟩
      rw [← heckeExt_second hσ h hv₁, hv₂ g hg])
  refine ⟨c, ?_⟩
  let S : Submodule k V := firstFixed σ L ⊓ LinearMap.ker (heckeExt hσ h - c • LinearMap.id)
  have hmem : ∀ v, v ∈ S ↔ v ∈ firstFixed σ L ∧ heckeExt hσ h v = c • v := fun v => by
    simp [S, sub_eq_zero]
  have hle := firstFixed_le_of_stable hσ hirr S (fun v hv => ((hmem v).mp hv).1)
    (fun h0 => hx₁0 (by
      have : x₁ ∈ S := (hmem x₁).mpr ⟨(mem_prodFixed_iff.mp hx₁).1, hc⟩
      rw [h0] at this
      exact (Submodule.mem_bot k).mp this))
    (fun g v hv => by
      obtain ⟨hv₁, hv₂⟩ := (hmem v).mp hv
      refine (hmem _).mpr ⟨second_mem_firstFixed hv₁ g, ?_⟩
      rw [heckeExt_second hσ h hv₁, hv₂, map_smul])
    (fun h' v hv => by
      obtain ⟨hv₁, hv₂⟩ := (hmem v).mp hv
      refine (hmem _).mpr ⟨heckeExt_mem hσ h' v, ?_⟩
      rw [heckeExt_mul hσ hv₁, hcomm, ← heckeExt_mul hσ hv₁, hv₂, map_smul])
  exact fun v hv => ((hmem v).mp (hle hv)).2

include hσ hirr hx₀ hx₀0 hx₀O hcomm in
/-- The vectors fixed by `L × 1` are irreducible under the second factor. -/
theorem firstFixed_le_of_second_stable (S : Submodule k V) (hSW : S ≤ firstFixed σ L)
    (hS0 : S ≠ ⊥) (hS₂ : ∀ g : G₂, ∀ v ∈ S, σ (1, g) v ∈ S) : firstFixed σ L ≤ S :=
  firstFixed_le_of_stable hσ hirr S hSW hS0 hS₂ fun h v hv => by
    obtain ⟨c, hc⟩ := exists_heckeExt_eq_smul hσ hirr hx₀ hx₀0 hx₀O hcomm h
    rw [hc v (hSW hv)]
    exact S.smul_mem c hv

include hσ hirr hx₀ hx₀0 hx₀O hcomm in
/-- A linear map preserving the vectors fixed by `L × 1` and commuting there with the second
factor is a scalar on them. -/
theorem exists_eq_smul_of_commute (Φ : V →ₗ[k] V) (hΦW : ∀ v ∈ firstFixed σ L, Φ v ∈ firstFixed σ L)
    (hΦ₂ : ∀ g : G₂, ∀ v ∈ firstFixed σ L, Φ (σ (1, g) v) = σ (1, g) (Φ v)) :
    ∃ c : k, ∀ v ∈ firstFixed σ L, Φ v = c • v := by
  obtain ⟨c, x₁, hx₁, hx₁0, hc⟩ := exists_eigenvector_of_mapsTo Φ
    (fixedVectors σ (L.openSubgroup.prod O₂).toSubgroup) (prodFixed_ne_bot hx₀ hx₀0 hx₀O)
    (fun v hv => by
      obtain ⟨hv₁, hv₂⟩ := mem_prodFixed_iff.mp hv
      refine mem_prodFixed_iff.mpr ⟨hΦW v hv₁, fun g hg => ?_⟩
      rw [← hΦ₂ g v hv₁, hv₂ g hg])
  refine ⟨c, ?_⟩
  let S : Submodule k V := firstFixed σ L ⊓ LinearMap.ker (Φ - c • LinearMap.id)
  have hmem : ∀ v, v ∈ S ↔ v ∈ firstFixed σ L ∧ Φ v = c • v := fun v => by
    simp [S, sub_eq_zero]
  have hle := firstFixed_le_of_second_stable hσ hirr hx₀ hx₀0 hx₀O hcomm S
    (fun v hv => ((hmem v).mp hv).1)
    (fun h0 => hx₁0 (by
      have : x₁ ∈ S := (hmem x₁).mpr ⟨(mem_prodFixed_iff.mp hx₁).1, hc⟩
      rw [h0] at this
      exact (Submodule.mem_bot k).mp this))
    (fun g v hv => by
      obtain ⟨hv₁, hv₂⟩ := (hmem v).mp hv
      refine (hmem _).mpr ⟨second_mem_firstFixed hv₁ g, ?_⟩
      rw [hΦ₂ g v hv₁, hv₂, map_smul])
  exact fun v hv => ((hmem v).mp (hle hv)).2

end Closed

/-! ## The two factors over the base field -/

section Factors

variable {K : Type} [Field K]
variable {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
variable {V : Type} [AddCommGroup V] [Module K V]
variable (ρ : Representation K (G₁ × G₂) V) (L : CompactOpenLevel G₁)

/-- Irreducibility in the sense of Mathlib gives the absence of proper nonzero stable
subspaces. -/
theorem eq_top_of_isIrreducible {k G X : Type*} [Field k] [Monoid G] [AddCommGroup X]
    [Module k X] (σ : Representation k G X) [σ.IsIrreducible] (S : Submodule k X) (hS : S ≠ ⊥)
    (hst : ∀ g, ∀ v ∈ S, σ g v ∈ S) : S = ⊤ := by
  rcases eq_bot_or_eq_top (⟨S, fun g _ hv => hst g _ hv⟩ : Subrepresentation σ) with h | h
  · exact absurd (congrArg Subrepresentation.toSubmodule h) hS
  · exact congrArg Subrepresentation.toSubmodule h

/-- The representation `τ` of the second factor on the vectors fixed by `L × 1`. -/
def secondRep : Representation K G₂ (firstFixed ρ L) :=
  Subrepresentation.toRepresentation
    (⟨firstFixed ρ L, fun g _ hv => second_mem_firstFixed hv g⟩ :
      Subrepresentation (ρ.comp (MonoidHom.inr G₁ G₂)))

omit [TopologicalSpace G₂] in
@[simp] theorem secondRep_apply (g : G₂) (w : firstFixed ρ L) :
    (secondRep ρ L g w : V) = ρ (1, g) w := rfl

/-- `ρ(g, 1)` as an endomorphism of the restriction of `ρ` to the second factor. -/
def firstEnd (g : G₁) :
    Representation.IntertwiningMap (ρ.comp (MonoidHom.inr G₁ G₂)) (ρ.comp (MonoidHom.inr G₁ G₂)) :=
  (ρ (g, 1)).intertwiningMap_of_isIntertwiningMap _ _ fun g₂ v => apply_comm ρ g g₂ v

/-- The representation `π₁` of the first factor on `Hom_{G₂}(τ, ρ)`, by composition with
`ρ(g, 1)`. -/
def firstRep :
    Representation K G₁ (Representation.IntertwiningMap (secondRep ρ L) (ρ.comp (MonoidHom.inr G₁ G₂))) where
  toFun g :=
    { toFun := fun f => (firstEnd ρ g).comp f
      map_add' := fun f f' => Representation.IntertwiningMap.ext
        (LinearMap.ext fun w => map_add (ρ (g, 1)) (f w) (f' w))
      map_smul' := fun c f => Representation.IntertwiningMap.ext
        (LinearMap.ext fun w => map_smul (ρ (g, 1)) c (f w)) }
  map_one' := LinearMap.ext fun f => Representation.IntertwiningMap.ext (LinearMap.ext fun w => by
    change ρ (1, 1) (f w) = f w
    rw [show ((1 : G₁), (1 : G₂)) = 1 from rfl, map_one, Module.End.one_apply])
  map_mul' g h := LinearMap.ext fun f =>
    Representation.IntertwiningMap.ext (LinearMap.ext fun w => by
      change ρ (g * h, 1) (f w) = ρ (g, 1) (ρ (h, 1) (f w))
      rw [← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, one_mul])

omit [TopologicalSpace G₂] in
theorem firstRep_apply (g : G₁) (f : Representation.IntertwiningMap (secondRep ρ L) (ρ.comp (MonoidHom.inr G₁ G₂)))
    (w : firstFixed ρ L) : firstRep ρ L g f w = ρ (g, 1) (f w) := rfl

/-- The inclusion `τ → ρ` of the vectors fixed by `L × 1`. -/
def inclusion : Representation.IntertwiningMap (secondRep ρ L) (ρ.comp (MonoidHom.inr G₁ G₂)) :=
  (firstFixed ρ L).subtype.intertwiningMap_of_isIntertwiningMap _ _ fun _ _ => rfl

omit [TopologicalSpace G₂] in
open Langlands.CommutingFamily in
/-- The evaluation map `Hom_{G₂}(τ, ρ) ⊗ τ → ρ` intertwines `π₁ ⊠ τ` with `ρ`. -/
theorem evalHom_tprod (g : G₁ × G₂)
    (t : Representation.IntertwiningMap (secondRep ρ L) (ρ.comp (MonoidHom.inr G₁ G₂)) ⊗[K] firstFixed ρ L) :
    evalHom (secondRep ρ L) (ρ.comp (MonoidHom.inr G₁ G₂))
        (Representation.tprod ((firstRep ρ L).comp (MonoidHom.fst G₁ G₂))
          ((secondRep ρ L).comp (MonoidHom.snd G₁ G₂)) g t) =
      ρ g (evalHom (secondRep ρ L) (ρ.comp (MonoidHom.inr G₁ G₂)) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul f w =>
    rw [Representation.tprod_apply, TensorProduct.map_tmul, evalHom_tmul, evalHom_tmul]
    change ρ (g.1, 1) (f (secondRep ρ L g.2 w)) = _
    rw [Representation.IntertwiningMap.isIntertwining _ _ f, apply_pair ρ g]
    rfl
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]

variable {ρ L}

/-- If `τ` is irreducible, `π₁` is smooth: an element of `Hom_{G₂}(τ, ρ)` is determined by its
value at one nonzero vector. -/
theorem isSmooth_firstRep [(secondRep ρ L).IsIrreducible] (hρ : IsSmooth ρ) :
    IsSmooth (firstRep ρ L) := by
  intro f
  obtain ⟨w, hw⟩ := Langlands.CommutingFamily.exists_ne_zero_of_irreducible (secondRep ρ L)
  obtain ⟨O, hO⟩ := hρ (f w)
  refine ⟨O.comap (MonoidHom.inl G₁ G₂) (continuous_id.prodMk continuous_const), fun g => ?_⟩
  have hg : ρ ((g : G₁), 1) (f w) = f w := hO ⟨_, OpenSubgroup.mem_comap.mp g.2⟩
  have hz : (firstRep ρ L g f - f) w = 0 := by
    change ρ ((g : G₁), 1) (f w) - f w = 0
    rw [hg, sub_self]
  rcases Representation.IsIrreducible.injective_or_eq_zero (firstRep ρ L g f - f) with h | h
  · exact absurd (h (hz.trans (map_zero _).symm)) hw
  · exact sub_eq_zero.mp h

omit [TopologicalSpace G₂] in
/-- `τ` is irreducible if every nonzero `G₂`-stable subspace of the `L × 1`-fixed vectors is
all of them. -/
theorem isIrreducible_secondRep (hW : firstFixed ρ L ≠ ⊥)
    (hle : ∀ S : Submodule K V, S ≤ firstFixed ρ L → S ≠ ⊥ →
      (∀ g : G₂, ∀ v ∈ S, ρ (1, g) v ∈ S) → firstFixed ρ L ≤ S) :
    (secondRep ρ L).IsIrreducible := by
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => hW ?_⟩, eq_bot_or_eq_top := fun S' => ?_ }
  · have htop : (⊥ : Submodule K (firstFixed ρ L)) = ⊤ := congrArg Subrepresentation.toSubmodule h
    refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
    have hmem : (⟨v, hv⟩ : firstFixed ρ L) ∈ (⊥ : Submodule K (firstFixed ρ L)) :=
      htop ▸ Submodule.mem_top
    exact congrArg Subtype.val ((Submodule.mem_bot K).mp hmem)
  · by_cases h : S'.toSubmodule = ⊥
    · exact Or.inl (Subrepresentation.ext h)
    · refine Or.inr (Subrepresentation.ext (eq_top_iff.mpr fun w _ => ?_))
      let S := S'.toSubmodule.map (firstFixed ρ L).subtype
      have hS0 : S ≠ ⊥ := by
        obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
        intro hS
        have hxS : (x : V) ∈ S := ⟨x, hx, rfl⟩
        rw [hS] at hxS
        exact hx0 (Subtype.ext ((Submodule.mem_bot K).mp hxS))
      have hS₂ : ∀ g : G₂, ∀ v ∈ S, ρ (1, g) v ∈ S := by
        rintro g _ ⟨x, hx, rfl⟩
        exact ⟨secondRep ρ L g x, S'.apply_mem_toSubmodule g hx, rfl⟩
      obtain ⟨x, hx, hxw⟩ := hle S (Submodule.map_subtype_le _ _) hS0 hS₂ w.2
      rwa [show x = w from Subtype.ext hxw] at hx

omit [TopologicalSpace G₂] in
/-- If every endomorphism of `τ` over `K` commuting with `G₂` is a scalar on the vectors fixed by
`L × 1`, the intertwining endomorphisms of `τ` are scalars. -/
theorem intertwiningMap_eq_smul
    (hF : ∀ φ : firstFixed ρ L →ₗ[K] firstFixed ρ L,
      (∀ (g : G₂) (w : firstFixed ρ L), φ (secondRep ρ L g w) = secondRep ρ L g (φ w)) →
        ∃ c : K, ∀ w, φ w = c • w)
    (φ : (secondRep ρ L).IntertwiningMap (secondRep ρ L)) :
    ∃ c : K, φ = c • Representation.IntertwiningMap.id (secondRep ρ L) := by
  obtain ⟨c, hc⟩ := hF φ.toLinearMap fun g w => Representation.IntertwiningMap.isIntertwining _ _ φ g w
  exact ⟨c, Representation.IntertwiningMap.ext (LinearMap.ext hc)⟩

omit [TopologicalSpace G₂] in
open Langlands.CommutingFamily in
/-- With `τ` irreducible with scalar endomorphisms and `ρ` irreducible, evaluation is an
isomorphism `Hom_{G₂}(τ, ρ) ⊗ τ ≅ ρ` of representations of `G₁ × G₂`. -/
theorem nonempty_equiv_tprod [(secondRep ρ L).IsIrreducible]
    (hS : ∀ φ : (secondRep ρ L).IntertwiningMap (secondRep ρ L),
      ∃ c : K, φ = c • Representation.IntertwiningMap.id (secondRep ρ L))
    (hirr : ∀ S : Submodule K V, S ≠ ⊥ → (∀ g, ∀ v ∈ S, ρ g v ∈ S) → S = ⊤) :
    Nonempty (ρ.Equiv (Representation.tprod ((firstRep ρ L).comp (MonoidHom.fst G₁ G₂))
      ((secondRep ρ L).comp (MonoidHom.snd G₁ G₂)))) := by
  have hinj := evalHom_injective (secondRep ρ L) (ρ.comp (MonoidHom.inr G₁ G₂)) hS
  have hsurj : Function.Surjective (evalHom (secondRep ρ L) (ρ.comp (MonoidHom.inr G₁ G₂))) := by
    rw [← LinearMap.range_eq_top]
    refine hirr _ ?_ ?_
    · obtain ⟨w, hw⟩ := exists_ne_zero_of_irreducible (secondRep ρ L)
      intro h
      have hmem := LinearMap.mem_range_self
        (evalHom (secondRep ρ L) (ρ.comp (MonoidHom.inr G₁ G₂))) (inclusion ρ L ⊗ₜ w)
      rw [h, Submodule.mem_bot, evalHom_tmul] at hmem
      exact hw (Subtype.ext hmem)
    · rintro g _ ⟨t, rfl⟩
      exact ⟨_, evalHom_tprod ρ L g t⟩
  exact ⟨(Representation.Equiv.mk (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩)
    fun g => LinearMap.ext fun t => evalHom_tprod ρ L g t).symm⟩

end Factors

/-! ## Descent from the algebraically closed field -/

section Descent

variable {K k : Type} [Field K] [Field k] [Algebra K k] [CharZero k] [IsAlgClosed k]
variable {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
  [Group G₂] [TopologicalSpace G₂]
variable {V : Type} [AddCommGroup V] [Module K V]
variable {ρ : Representation K (G₁ × G₂) V} {L : CompactOpenLevel G₁}

omit [CharZero k] [IsAlgClosed k] [IsTopologicalGroup G₁] [TopologicalSpace G₂] in
theorem firstFixed_extendScalars :
    firstFixed (extendScalars (k := k) ρ) L = (firstFixed ρ L).baseChange k :=
  fixedVectors_extendScalars (ρ.comp (MonoidHom.inl G₁ G₂)) L.subgroup

variable (hρ : IsAdmissible ρ)
  (hirr : ∀ S : Submodule k (k ⊗[K] V), S ≠ ⊥ →
    (∀ g, ∀ t ∈ S, extendScalars (k := k) ρ g t ∈ S) → S = ⊤)
  (hcomm : ∀ a b : Hecke k L, a * b = b * a)

include hρ hirr hcomm in
/-- Over `K`, a nonzero `G₂`-stable subspace of the vectors fixed by `L × 1` is all of them. -/
theorem firstFixed_le_descent (S : Submodule K V) (hSW : S ≤ firstFixed ρ L) (hS0 : S ≠ ⊥)
    (hS₂ : ∀ g : G₂, ∀ v ∈ S, ρ (1, g) v ∈ S) : firstFixed ρ L ≤ S := by
  have hWk := firstFixed_extendScalars (k := k) (ρ := ρ) (L := L)
  have hσ := isSmooth_extendScalars (k := k) hρ.1
  have hW0 : firstFixed (extendScalars (k := k) ρ) L ≠ ⊥ := by
    rw [hWk]
    exact baseChange_ne_bot fun h => hS0 (eq_bot_iff.mpr (hSW.trans h.le))
  obtain ⟨O₂, x₀, hx₀, hx₀0, hx₀O⟩ := exists_secondFixed hσ hW0
  have : FiniteDimensional k
      (fixedVectors (extendScalars (k := k) ρ) (L.openSubgroup.prod O₂).toSubgroup) :=
    (isAdmissible_extendScalars hρ).2 _
  have hle := firstFixed_le_of_second_stable hσ hirr hx₀ hx₀0 hx₀O hcomm (S.baseChange k)
    (by rw [hWk]; exact Submodule.baseChange_mono k hSW) (baseChange_ne_bot hS0)
    (fun g t ht => baseChange_stable (hS₂ g) ht)
  obtain ⟨l, hl⟩ := exists_retraction (K := K) (k := k)
  intro w hw
  rw [← descent_one_tmul hl w]
  exact descent_mem l S (hle (by rw [hWk]; exact Submodule.tmul_mem_baseChange_of_mem _ hw))

include hρ hirr hcomm in
/-- Over `K`, an endomorphism of the vectors fixed by `L × 1` commuting with `G₂` is a scalar. -/
theorem exists_eq_smul_descent (hW : firstFixed ρ L ≠ ⊥)
    (φ : firstFixed ρ L →ₗ[K] firstFixed ρ L)
    (hφ : ∀ (g : G₂) (w : firstFixed ρ L), φ (secondRep ρ L g w) = secondRep ρ L g (φ w)) :
    ∃ c : K, ∀ w, φ w = c • w := by
  have hWk := firstFixed_extendScalars (k := k) (ρ := ρ) (L := L)
  have hσ := isSmooth_extendScalars (k := k) hρ.1
  have hW0 : firstFixed (extendScalars (k := k) ρ) L ≠ ⊥ := by
    rw [hWk]
    exact baseChange_ne_bot hW
  obtain ⟨O₂, x₀, hx₀, hx₀0, hx₀O⟩ := exists_secondFixed hσ hW0
  have : FiniteDimensional k
      (fixedVectors (extendScalars (k := k) ρ) (L.openSubgroup.prod O₂).toSubgroup) :=
    (isAdmissible_extendScalars hρ).2 _
  obtain ⟨Φ, hΦ⟩ := LinearMap.exists_extend ((firstFixed ρ L).subtype ∘ₗ φ)
  have hΦw : ∀ w : firstFixed ρ L, Φ w = φ w := fun w => LinearMap.congr_fun hΦ w
  have hΦW : ∀ t ∈ firstFixed (extendScalars (k := k) ρ) L,
      Φ.baseChange k t ∈ firstFixed (extendScalars (k := k) ρ) L := by
    intro t ht
    rw [hWk] at ht ⊢
    exact baseChange_stable (fun v hv => by rw [hΦw ⟨v, hv⟩]; exact (φ ⟨v, hv⟩).2) ht
  have hΦ₂ : ∀ g : G₂, ∀ t ∈ firstFixed (extendScalars (k := k) ρ) L,
      Φ.baseChange k (extendScalars (k := k) ρ (1, g) t) =
        extendScalars (k := k) ρ (1, g) (Φ.baseChange k t) := by
    intro g t ht
    rw [hWk] at ht
    obtain ⟨u, rfl⟩ := ht
    induction u using TensorProduct.inductionOn with
    | tmul a w =>
      have h1 := hΦw (secondRep ρ L g w)
      rw [hφ, secondRep_apply, secondRep_apply] at h1
      simp only [extendScalars_apply, LinearMap.baseChange_tmul, Submodule.subtype_apply]
      rw [h1, hΦw]
    | add s s' hs hs' => simp only [map_add] at hs hs' ⊢; rw [hs, hs']
  obtain ⟨c, hc⟩ := exists_eq_smul_of_commute hσ hirr hx₀ hx₀0 hx₀O hcomm (Φ.baseChange k) hΦW hΦ₂
  obtain ⟨l, hl⟩ := exists_retraction (K := K) (k := k)
  refine ⟨l c, fun w => Subtype.ext ?_⟩
  have h1 := congrArg (descent l) (hc ((1 : k) ⊗ₜ[K] (w : V))
    (by rw [hWk]; exact Submodule.tmul_mem_baseChange_of_mem _ w.2))
  rw [LinearMap.baseChange_tmul, descent_one_tmul hl, hΦw, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one, descent_tmul] at h1
  rw [h1]
  rfl

end Descent

/-! ## The factorization -/

/-- **Factorization through a commutative Hecke algebra**, with absolute irreducibility in the
form: every nonzero subspace of `k ⊗_K V` stable under `k ⊗_K ρ` is everything. -/
theorem exists_equiv_tprod_of_forall {K k : Type} [Field K] [Field k] [Algebra K k]
    [CharZero k] [IsAlgClosed k] {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁]
    [IsTopologicalGroup G₁] [Group G₂] [TopologicalSpace G₂] {V : Type} [AddCommGroup V]
    [Module K V] (ρ : Representation K (G₁ × G₂) V) (hρ : IsAdmissible ρ)
    (hirr : ∀ S : Submodule k (k ⊗[K] V), S ≠ ⊥ →
      (∀ g, ∀ t ∈ S, extendScalars (k := k) ρ g t ∈ S) → S = ⊤)
    (L : CompactOpenLevel G₁)
    (hW : fixedVectors (ρ.comp (MonoidHom.inl G₁ G₂)) L.subgroup ≠ ⊥)
    (hcomm : ∀ a b : LevelHeckeAlgebra k L.subgroup, a * b = b * a) :
    ∃ (π₁ : SmoothRep.{0, 0, 0} K G₁) (π₂ : Rep.{0} K G₂),
      Nonempty (ρ.Equiv (Representation.tprod (π₁.representation.comp (MonoidHom.fst G₁ G₂))
        (π₂.ρ.comp (MonoidHom.snd G₁ G₂)))) := by
  have hle : ∀ S : Submodule K V, S ≤ firstFixed ρ L → S ≠ ⊥ →
      (∀ g : G₂, ∀ v ∈ S, ρ (1, g) v ∈ S) → firstFixed ρ L ≤ S :=
    fun S hSW hS0 hS₂ => firstFixed_le_descent hρ hirr hcomm S hSW hS0 hS₂
  have : (secondRep ρ L).IsIrreducible := isIrreducible_secondRep hW hle
  have hS := intertwiningMap_eq_smul fun φ hφ => exists_eq_smul_descent hρ hirr hcomm hW φ hφ
  obtain ⟨e⟩ := nonempty_equiv_tprod hS (eq_top_of_extendScalars ρ hirr)
  exact ⟨SmoothRep.of (firstRep ρ L) (isSmooth_firstRep hρ.1), Rep.of (secondRep ρ L), ⟨e⟩⟩

/-- **Factorization through a commutative Hecke algebra.** Let `ρ` be an admissible
representation of `G₁ × G₂` over a field `K` whose extension of scalars to an algebraically
closed field `k` of characteristic zero is irreducible. If a compact open subgroup `L` of `G₁`
has nonzero fixed vectors in `ρ` and its Hecke algebra over `k` is commutative, then `ρ` is
isomorphic to `π₁ ⊠ π₂` for a smooth representation `π₁` of `G₁` and a representation `π₂` of
`G₂` over `K`. -/
theorem exists_equiv_tprod {K k : Type} [Field K] [Field k] [Algebra K k] [CharZero k]
    [IsAlgClosed k] {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [Group G₂] [TopologicalSpace G₂] {V : Type} [AddCommGroup V] [Module K V]
    (ρ : Representation K (G₁ × G₂) V) (hρ : IsAdmissible ρ)
    (hirr : Representation.IsIrreducible (extendScalars (k := k) ρ))
    (L : CompactOpenLevel G₁)
    (hW : fixedVectors (ρ.comp (MonoidHom.inl G₁ G₂)) L.subgroup ≠ ⊥)
    (hcomm : ∀ a b : LevelHeckeAlgebra k L.subgroup, a * b = b * a) :
    ∃ (π₁ : SmoothRep.{0, 0, 0} K G₁) (π₂ : Rep.{0} K G₂),
      Nonempty (ρ.Equiv (Representation.tprod (π₁.representation.comp (MonoidHom.fst G₁ G₂))
        (π₂.ρ.comp (MonoidHom.snd G₁ G₂)))) :=
  exists_equiv_tprod_of_forall ρ hρ (eq_top_of_isIrreducible (extendScalars (k := k) ρ)) L hW
    hcomm

end Langlands.HeckeFactorization
