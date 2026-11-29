import Langlands.Geometry.Building.KPTorusRegressionStatement
import Langlands.Geometry.Building.KPTorusBuildingProof
import Langlands.Geometry.Building.Kottwitz.QuotientProof
import Langlands.Geometry.Building.Kottwitz.TorusFundamentalComparisonProof
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneFixedProof
import Langlands.Galois.Local.SeparableUnramifiedProof

/-!
# The Kottwitz quotient of the norm-one torus of a quadratic extension

For a connected reductive group `G` over a nonarchimedean local field `F`, the index of
`G(F)^0` in `G(F)` is the cardinality of `(π₁(G)_I)^Γ` (KP Corollary 11.7.6, through the
Library's `Kottwitz.quotient`). For the norm-one torus `T = R¹_{E/F} 𝔾_m` of a quadratic
extension `E ⊆ SeparableClosure F`, `π₁(T) ≅ ℤ` and the absolute Galois group acts on it by `+1`
on the elements fixing `E` pointwise and by `-1` on the others. Hence, with `I` the absolute
inertia subgroup:

* if `E/F` is ramified, some inertia element acts by `-1`, the inertia coinvariants are
  `ℤ/2ℤ` with trivial residual action, and `(π₁(T)_I)^Γ` has two elements;
* if `E/F` is unramified, inertia acts trivially, the inertia coinvariants are `ℤ` with the
  Frobenius acting by `-1`, and `(π₁(T)_I)^Γ` is trivial.

The section on sign representations proves the two coinvariant computations for any
representation of the Galois group on a module isomorphic to `ℤ` in which every element acts by
`±1`.
-/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Algebra.SeparableTensor

namespace Langlands.Geometry.Building

/-! ### Sum-zero functions on two embeddings -/

section TwoEmbeddings

variable {k K Ω : Type u} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω]
  [FiniteDimensional k K]

/-- With exactly two embeddings, a sum-zero function takes opposite values at two distinct
embeddings. -/
theorem sumZero_apply_eq_neg (hcard : Fintype.card (K →ₐ[k] Ω) = 2)
    (m : (WeilGm.embeddingCoordinateSum k K Ω).ker) {τ₀ τ : K →ₐ[k] Ω} (h : τ ≠ τ₀) :
    m.val τ = - m.val τ₀ := by
  classical
  have huniv : ({τ₀, τ} : Finset (K →ₐ[k] Ω)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair h.symm, hcard])
  have hm : ∑ υ, m.val υ = 0 := m.property
  rw [← huniv, Finset.sum_pair h.symm] at hm
  omega

/-- With exactly two embeddings, a sum-zero function is determined by its value at one
embedding. -/
theorem sumZero_ext (hcard : Fintype.card (K →ₐ[k] Ω) = 2) (τ₀ : K →ₐ[k] Ω)
    {m n : (WeilGm.embeddingCoordinateSum k K Ω).ker} (h : m.val τ₀ = n.val τ₀) : m = n := by
  apply Subtype.ext
  funext τ
  by_cases hτ : τ = τ₀
  · rw [hτ, h]
  · rw [sumZero_apply_eq_neg hcard m hτ, sumZero_apply_eq_neg hcard n hτ, h]

omit [FiniteDimensional k K] in
/-- An automorphism fixes an embedding if and only if its inverse does. -/
theorem symm_comp_eq_iff (σ : Ω ≃ₐ[k] Ω) (τ₀ : K →ₐ[k] Ω) :
    σ.symm.toAlgHom.comp τ₀ = τ₀ ↔ σ.toAlgHom.comp τ₀ = τ₀ := by
  simp only [AlgHom.ext_iff]
  refine forall_congr' fun x => ?_
  change σ.symm (τ₀ x) = τ₀ x ↔ σ (τ₀ x) = τ₀ x
  rw [AlgEquiv.symm_apply_eq, eq_comm]

open Classical in
/-- With exactly two embeddings, an automorphism acts on sum-zero functions by `+1` if it
fixes the embedding `τ₀` and by `-1` otherwise. -/
theorem embeddingSumZeroRepresentation_sign (hcard : Fintype.card (K →ₐ[k] Ω) = 2)
    (τ₀ : K →ₐ[k] Ω) (σ : Ω ≃ₐ[k] Ω) (m : (WeilGm.embeddingCoordinateSum k K Ω).ker) :
    WeilGm.embeddingSumZeroRepresentation k K Ω σ m =
      if σ.toAlgHom.comp τ₀ = τ₀ then m else -m := by
  apply sumZero_ext hcard τ₀
  rw [WeilGm.embeddingSumZeroRepresentation_val, embeddingPermutationRepresentation_apply]
  split_ifs with h
  · rw [(symm_comp_eq_iff σ τ₀).mpr h]
  · have h' : σ.symm.toAlgHom.comp τ₀ ≠ τ₀ := fun h' => h ((symm_comp_eq_iff σ τ₀).mp h')
    rw [sumZero_apply_eq_neg hcard m h']
    rfl

/-- With exactly two embeddings, evaluation at one embedding identifies the sum-zero functions
with `ℤ`. -/
theorem nonempty_sumZero_addEquiv_int (hcard : Fintype.card (K →ₐ[k] Ω) = 2)
    (τ₀ : K →ₐ[k] Ω) : Nonempty ((WeilGm.embeddingCoordinateSum k K Ω).ker ≃+ ℤ) := by
  classical
  obtain ⟨τ₁, hτ₁⟩ := Fintype.exists_ne_of_one_lt_card (by rw [hcard]; norm_num) τ₀
  have huniv : ({τ₀, τ₁} : Finset (K →ₐ[k] Ω)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair hτ₁.symm, hcard])
  let ev : (WeilGm.embeddingCoordinateSum k K Ω).ker →+ ℤ :=
    { toFun := fun m => m.val τ₀
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨AddEquiv.ofBijective ev ⟨fun m n h => sumZero_ext hcard τ₀ h, fun n => ?_⟩⟩
  refine ⟨⟨fun τ => if τ = τ₀ then n else -n, ?_⟩, ?_⟩
  · change (∑ τ, if τ = τ₀ then n else -n) = 0
    rw [← huniv, Finset.sum_pair hτ₁.symm, ite_eq_left rfl, ite_eq_right hτ₁, add_neg_cancel]
  · change (if τ₀ = τ₀ then n else -n) = n
    rw [ite_eq_left rfl]

end TwoEmbeddings

/-! ### Inertia coinvariants of a sign representation

Here `relativeInertia k K Ω` is the kernel of restriction from `Gal(Ω/k)` to `Gal(K/k)`, and an
"inertia element" is an element of this kernel. -/

section SignRepresentation

open Kottwitz Representation

variable {k K Ω : Type u} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower k K Ω] [Normal k K]
  {V : Type u} [AddCommGroup V] [Module ℤ V] (ρ : Representation ℤ (Ω ≃ₐ[k] Ω) V)
  (P : (Ω ≃ₐ[k] Ω) → Prop)

open Classical in
/-- If an inertia element acts by `-1` in a representation where every element acts by `±1`,
every doubled vector lies in the inertia coinvariant kernel. -/
theorem add_self_mem_coinvariantsKer (hρ : ∀ σ x, ρ σ x = if P σ then x else -x)
    {g : Ω ≃ₐ[k] Ω} (hg : g ∈ relativeInertia k K Ω) (hPg : ¬ P g) (x : V) :
    x + x ∈ Coinvariants.ker (ρ.comp (relativeInertia k K Ω).subtype) := by
  have h := Coinvariants.sub_mem_ker (ρ := ρ.comp (relativeInertia k K Ω).subtype) ⟨g, hg⟩ x
  have he : (ρ.comp (relativeInertia k K Ω).subtype) ⟨g, hg⟩ x - x = -(x + x) := by
    change ρ g x - x = _
    rw [hρ, ite_eq_right hPg]
    abel
  rw [he] at h
  simpa using neg_mem h

open Classical in
/-- If an inertia element acts by `-1`, the residual Galois group acts trivially on the inertia
coinvariants. -/
theorem inertiaInvariants_eq_top_of_sign [Normal k Ω]
    (hρ : ∀ σ x, ρ σ x = if P σ then x else -x)
    {g : Ω ≃ₐ[k] Ω} (hg : g ∈ relativeInertia k K Ω) (hPg : ¬ P g) :
    inertiaInvariants k K Ω ρ = ⊤ := by
  rw [eq_top_iff]
  intro y _
  rw [Representation.mem_invariants]
  intro γ
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := k) (E := Ω) (K₁ := K) γ
  induction y using Coinvariants.induction_on with
  | h x =>
    change inertiaGammaRepresentation k K Ω ρ (σ.restrictNormal K)
      (inertiaProjection k K Ω ρ x) = inertiaProjection k K Ω ρ x
    rw [inertiaGammaRepresentation_restrict, hρ]
    split_ifs
    · rfl
    · apply (Coinvariants.mk_eq_iff _).mpr
      rw [show -x - x = -(x + x) by abel]
      exact neg_mem (add_self_mem_coinvariantsKer ρ P hρ hg hPg x)

open Classical in
/-- If an inertia element acts by `-1` on a representation isomorphic to `ℤ` where every
element acts by `±1`, the inertia coinvariants have two elements. -/
theorem card_inertiaCoinvariants_of_sign (f : V ≃+ ℤ)
    (hρ : ∀ σ x, ρ σ x = if P σ then x else -x)
    {g : Ω ≃ₐ[k] Ω} (hg : g ∈ relativeInertia k K Ω) (hPg : ¬ P g) :
    Nat.card (inertiaCoinvariants k K Ω ρ) = 2 := by
  let ρI := ρ.comp (relativeInertia k K Ω).subtype
  let φ : V →ₗ[ℤ] ZMod 2 :=
    { toFun := fun x => ((f x : ℤ) : ZMod 2)
      map_add' := fun x y => by
        change ((f (x + y) : ℤ) : ZMod 2) = ((f x : ℤ) : ZMod 2) + ((f y : ℤ) : ZMod 2)
        rw [map_add, Int.cast_add]
      map_smul' := fun n x => by
        have hx := congrArg (fun y => ((f y : ℤ) : ZMod 2)) (int_smul_eq_zsmul ‹Module ℤ V› n x)
        refine hx.trans ?_
        rw [map_zsmul, smul_eq_mul, Int.cast_mul, RingHom.id_apply, zsmul_eq_mul] }
  have hφ : ∀ h, φ ∘ₗ ρI h = φ := by
    intro h
    apply LinearMap.ext
    intro x
    change ((f (ρ h x) : ℤ) : ZMod 2) = ((f x : ℤ) : ZMod 2)
    rw [hρ]
    split_ifs
    · rfl
    · rw [map_neg, Int.cast_neg, ZMod.neg_eq_self_mod_two]
  let ψ := Coinvariants.lift ρI φ hφ
  have hbij : Function.Bijective ψ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro y hy
      induction y using Coinvariants.induction_on with
      | h x =>
        rw [Coinvariants.lift_mk] at hy
        change ((f x : ℤ) : ZMod 2) = 0 at hy
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hy
        obtain ⟨n, hn⟩ := hy
        apply (Coinvariants.mk_eq_zero _).mpr
        have hx : x = f.symm n + f.symm n := by
          apply f.injective
          rw [map_add, f.apply_symm_apply, hn]
          push_cast
          ring
        rw [hx]
        exact add_self_mem_coinvariantsKer ρ P hρ hg hPg _
    · intro z
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
      refine ⟨Coinvariants.mk ρI (f.symm n), ?_⟩
      rw [Coinvariants.lift_mk]
      change ((f (f.symm n) : ℤ) : ZMod 2) = _
      rw [f.apply_symm_apply]
  rw [Nat.card_congr (Equiv.ofBijective ψ hbij), Nat.card_zmod]

open Classical in
/-- If every inertia element acts trivially, the inertia coinvariant kernel is zero. -/
theorem coinvariantsKer_eq_bot_of_sign (hρ : ∀ σ x, ρ σ x = if P σ then x else -x)
    (hpos : ∀ g ∈ relativeInertia k K Ω, P g) :
    Coinvariants.ker (ρ.comp (relativeInertia k K Ω).subtype) = ⊥ := by
  rw [eq_bot_iff, Coinvariants.ker, Submodule.span_le]
  rintro _ ⟨⟨g, x⟩, rfl⟩
  change ρ g x - x ∈ (⊥ : Submodule ℤ V)
  rw [hρ, ite_eq_left (hpos g g.2), sub_self]
  exact zero_mem _

open Classical in
/-- If every inertia element acts trivially and some element acts by `-1` on a module without
`2`-torsion, the residual Galois invariants of the inertia coinvariants are zero. -/
theorem inertiaInvariants_eq_bot_of_sign [Normal k Ω]
    (hρ : ∀ σ x, ρ σ x = if P σ then x else -x)
    (hpos : ∀ g ∈ relativeInertia k K Ω, P g) {σ : Ω ≃ₐ[k] Ω} (hσ : ¬ P σ)
    (htf : ∀ x : V, x + x = 0 → x = 0) :
    inertiaInvariants k K Ω ρ = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [Representation.mem_invariants] at hy
  induction y using Coinvariants.induction_on with
  | h x =>
    have h := hy (σ.restrictNormal K)
    change inertiaGammaRepresentation k K Ω ρ (σ.restrictNormal K)
      (inertiaProjection k K Ω ρ x) = inertiaProjection k K Ω ρ x at h
    rw [inertiaGammaRepresentation_restrict, hρ, ite_eq_right hσ, Coinvariants.mk_eq_iff,
      coinvariantsKer_eq_bot_of_sign ρ P hρ hpos, Submodule.mem_bot] at h
    have hx : x = 0 := htf x (by rw [← neg_eq_zero, ← h]; abel)
    rw [Submodule.mem_bot, hx, map_zero]

end SignRepresentation

/-! ### The index of `G(F)^0` -/

section Index

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]

open scoped CategoryTheory.MonObj in
/-- The index of `G(F)^0` in `G(F)` is the cardinality of `(π₁(G)_I)^Γ` (KP Corollary
11.7.6). -/
theorem ParahoricBuildingData.zeroSubgroup_index (P : ParahoricBuildingData G)
    (hG : IsConnectedReductive G) :
    P.zeroSubgroup.index = Nat.card (Kottwitz.ReductiveInvariantTarget F G hG) := by
  obtain ⟨hN, -, ⟨e, -⟩, -⟩ := Kottwitz.quotient F G hG _ _ _ _ P.zeroDatum
  let := hN
  rw [Subgroup.index, Nat.card_congr e.toEquiv]
  rfl

end Index

/-! ### The norm-one torus of a quadratic extension -/

section NormOne

open Kottwitz LocalGalois.Separable

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (E : IntermediateField F (SeparableClosure F)) [FiniteDimensional F E]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F E] in
/-- An automorphism of `SeparableClosure F` fixes the inclusion of `E` if and only if it fixes
`E` pointwise, that is, lies in `E.fixingSubgroup`. -/
theorem comp_val_eq_iff_mem_fixingSubgroup (σ : SeparableClosure F ≃ₐ[F] SeparableClosure F) :
    σ.toAlgHom.comp E.val = E.val ↔ σ ∈ E.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff, AlgHom.ext_iff]
  exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x x.2⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
open Classical in
/-- For a quadratic extension `E/F`, the absolute Galois group acts on the algebraic
fundamental group of the norm-one torus by `+1` on the elements fixing `E` pointwise and by `-1`
on the others. -/
theorem normOne_fundamentalGroupGalois_sign (hdeg : Module.finrank F E = 2)
    (hG : IsConnectedReductive (WeilGm.normOne (CommRingCat.of F) E))
    (σ : SeparableClosure F ≃ₐ[F] SeparableClosure F)
    (x : fundamentalGroup F (WeilGm.normOne (CommRingCat.of F) E) (SeparableClosure F) hG) :
    fundamentalGroupGalois F (WeilGm.normOne (CommRingCat.of F) E) (SeparableClosure F) hG σ x =
      if σ ∈ E.fixingSubgroup then x else -x := by
  have : Algebra.IsSeparable F E :=
    Algebra.isSeparable_tower_bot_of_isSeparable F E (SeparableClosure F)
  have hsplit := WeilGm.separable_minpoly_splits F E (SeparableClosure F)
  have hT : IsTorus (WeilGm.normOneCommGroupScheme (CommRingCat.of F) E).toGrp :=
    WeilGm.normOne_isTorus_of_finite_separable F E
  have hcard : Fintype.card (E →ₐ[F] SeparableClosure F) = 2 :=
    (WeilGm.separableEmbedding_card F E _ hsplit).trans hdeg
  have key : ∀ y : fundamentalGroup F (WeilGm.normOneCommGroupScheme (CommRingCat.of F) E).toGrp
      (SeparableClosure F) hT.isConnectedReductive_of_fieldSplitting,
      WeilGm.normOneSeparableEmbeddingCocharacterEquiv F E (SeparableClosure F) hsplit
        (torusFundamentalComparison F (SeparableClosure F) _ hT
          (fundamentalGroupGalois F _ (SeparableClosure F)
            hT.isConnectedReductive_of_fieldSplitting σ y)) =
      WeilGm.normOneSeparableEmbeddingCocharacterEquiv F E (SeparableClosure F) hsplit
        (torusFundamentalComparison F (SeparableClosure F) _ hT
          (if σ ∈ E.fixingSubgroup then y else -y)) := by
    intro y
    have h1 := torusFundamentalComparison_galois F (SeparableClosure F) _ hT σ y
    have h2 := WeilGm.normOneSeparableEmbeddingCocharacterEquiv_equivariant F E
      (SeparableClosure F) hsplit σ (torusFundamentalComparison F (SeparableClosure F) _ hT y)
    have h3 := embeddingSumZeroRepresentation_sign hcard E.val σ
      (WeilGm.normOneSeparableEmbeddingCocharacterEquiv F E (SeparableClosure F) hsplit
        (torusFundamentalComparison F (SeparableClosure F) _ hT y))
    refine (congrArg _ h1).trans (h2.trans (h3.trans ?_))
    have hc : ∀ z w, z = w →
        WeilGm.normOneSeparableEmbeddingCocharacterEquiv F E (SeparableClosure F) hsplit
          (torusFundamentalComparison F (SeparableClosure F) _ hT z) =
        WeilGm.normOneSeparableEmbeddingCocharacterEquiv F E (SeparableClosure F) hsplit
          (torusFundamentalComparison F (SeparableClosure F) _ hT w) := fun _ _ h => h ▸ rfl
    by_cases h : σ ∈ E.fixingSubgroup
    · have h' := (comp_val_eq_iff_mem_fixingSubgroup F E σ).mpr h
      exact (ite_eq_left_of_eq_true _ _ (eq_true h')).trans
        (hc _ _ (ite_eq_left_of_eq_true _ _ (eq_true h))).symm
    · have h' := mt (comp_val_eq_iff_mem_fixingSubgroup F E σ).mp h
      refine (ite_eq_right_of_eq_false _ _ (eq_false h')).trans
        ((hc _ _ (ite_eq_right_of_eq_false _ _ (eq_false h))).trans ?_).symm
      exact (congrArg _ (map_neg (torusFundamentalComparison F (SeparableClosure F) _ hT) y)).trans
        (AddEquiv.map_neg
          (WeilGm.normOneSeparableEmbeddingCocharacterEquiv F E (SeparableClosure F) hsplit) _)
  exact (torusFundamentalComparison_bijective F _ _ hT).1
    ((WeilGm.normOneSeparableEmbeddingCocharacterEquiv F E (SeparableClosure F) hsplit).injective
      (key x))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- For a quadratic extension `E/F`, the algebraic fundamental group of the norm-one torus is
isomorphic to `ℤ`. -/
theorem nonempty_normOne_fundamentalGroup_addEquiv_int (hdeg : Module.finrank F E = 2)
    (hG : IsConnectedReductive (WeilGm.normOne (CommRingCat.of F) E)) :
    Nonempty (fundamentalGroup F (WeilGm.normOne (CommRingCat.of F) E) (SeparableClosure F) hG
      ≃+ ℤ) := by
  have : Algebra.IsSeparable F E :=
    Algebra.isSeparable_tower_bot_of_isSeparable F E (SeparableClosure F)
  have hsplit := WeilGm.separable_minpoly_splits F E (SeparableClosure F)
  have hT : IsTorus (WeilGm.normOneCommGroupScheme (CommRingCat.of F) E).toGrp :=
    WeilGm.normOne_isTorus_of_finite_separable F E
  obtain rfl : hG = hT.isConnectedReductive_of_fieldSplitting := Subsingleton.elim _ _
  have hcard : Fintype.card (E →ₐ[F] SeparableClosure F) = 2 :=
    (WeilGm.separableEmbedding_card F E _ hsplit).trans hdeg
  obtain ⟨f⟩ := nonempty_sumZero_addEquiv_int hcard E.val
  exact ⟨((AddEquiv.ofBijective (torusFundamentalComparison F (SeparableClosure F) _ hT)
    (torusFundamentalComparison_bijective F _ _ hT)).trans
    (WeilGm.normOneSeparableEmbeddingCocharacterEquiv F E (SeparableClosure F) hsplit)).trans f⟩

/-- For `K` the maximal unramified extension of `F` in `SeparableClosure F`, the kernel of
restriction from `Gal(SeparableClosure F / F)` to `Gal(K/F)` is the absolute inertia subgroup
`separableInertia F`. -/
theorem mem_relativeInertia_unramifiedClosure_iff
    (σ : SeparableClosure F ≃ₐ[F] SeparableClosure F) :
    σ ∈ relativeInertia F (UnramifiedClosure F) (SeparableClosure F) ↔
      σ ∈ separableInertia F := by
  change σ ∈ (AlgEquiv.restrictNormalHom (inertiaFixedField F)).ker ↔ _
  rw [IntermediateField.restrictNormalHom_ker, fixingSubgroup_inertiaFixedField]

/-- If `E/F` is unramified, every element of the absolute inertia subgroup fixes `E`
pointwise. -/
theorem relativeInertia_le_fixingSubgroup (hun : ArithmeticUnramified F E)
    {σ : SeparableClosure F ≃ₐ[F] SeparableClosure F}
    (hσ : σ ∈ relativeInertia F (UnramifiedClosure F) (SeparableClosure F)) :
    σ ∈ E.fixingSubgroup :=
  (IntermediateField.le_iff_le (separableInertia F) E).mp
    ((finiteUnramifiedMaximality F E).mpr hun)
    ((mem_relativeInertia_unramifiedClosure_iff F σ).mp hσ)

/-- If `E/F` is ramified, some element of the absolute inertia subgroup moves an element of `E`,
that is, does not fix `E` pointwise. -/
theorem exists_relativeInertia_not_mem_fixingSubgroup (hram : ¬ ArithmeticUnramified F E) :
    ∃ σ ∈ relativeInertia F (UnramifiedClosure F) (SeparableClosure F),
      σ ∉ E.fixingSubgroup := by
  have h : ¬ separableInertia F ≤ E.fixingSubgroup := fun h =>
    hram ((finiteUnramifiedMaximality F E).mp ((IntermediateField.le_iff_le _ E).mpr h))
  obtain ⟨σ, hσ, hσE⟩ := IsConcreteLE.not_le_iff_exists.mp h
  exact ⟨σ, (mem_relativeInertia_unramifiedClosure_iff F σ).mpr hσ, hσE⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- For a quadratic extension `E/F`, some automorphism of `SeparableClosure F` does not fix `E`
pointwise: it induces the nonidentity automorphism of `E`. -/
theorem exists_not_mem_fixingSubgroup (hdeg : Module.finrank F E = 2) :
    ∃ σ : SeparableClosure F ≃ₐ[F] SeparableClosure F, σ ∉ E.fixingSubgroup := by
  have : Algebra.IsSeparable F E :=
    Algebra.isSeparable_tower_bot_of_isSeparable F E (SeparableClosure F)
  have hsplit := WeilGm.separable_minpoly_splits F E (SeparableClosure F)
  have hcard : Fintype.card (E →ₐ[F] SeparableClosure F) = 2 :=
    (WeilGm.separableEmbedding_card F E _ hsplit).trans hdeg
  obtain ⟨τ, hτ⟩ := Fintype.exists_ne_of_one_lt_card (by rw [hcard]; norm_num) E.val
  obtain ⟨σ, hσ⟩ := WeilGm.embeddingActionTransitive F E (SeparableClosure F) E.val τ
  refine ⟨σ, fun h => hτ ?_⟩
  rw [← hσ, embeddingPermutation_apply, (comp_val_eq_iff_mem_fixingSubgroup F E σ).mpr h]

/-- For a ramified quadratic extension `E/F`, `(π₁(T)_I)^Γ` has two elements for the norm-one
torus `T`. -/
theorem normOne_card_reductiveInvariantTarget_of_not_unramified
    (hdeg : Module.finrank F E = 2) (hram : ¬ ArithmeticUnramified F E)
    (hG : IsConnectedReductive (WeilGm.normOne (CommRingCat.of F) E)) :
    Nat.card (ReductiveInvariantTarget F (WeilGm.normOne (CommRingCat.of F) E) hG) = 2 := by
  have hex := exists_relativeInertia_not_mem_fixingSubgroup F E hram
  obtain ⟨g, hg, hgE⟩ := hex
  have hf := nonempty_normOne_fundamentalGroup_addEquiv_int F E hdeg hG
  obtain ⟨f⟩ := hf
  have hρ := normOne_fundamentalGroupGalois_sign F E hdeg hG
  have htop : inertiaInvariants F (UnramifiedClosure F) (SeparableClosure F)
      (fundamentalGroupGalois F (WeilGm.normOne (CommRingCat.of F) E) (SeparableClosure F) hG) =
        ⊤ :=
    inertiaInvariants_eq_top_of_sign _ (· ∈ E.fixingSubgroup) hρ hg hgE
  have hcard : Nat.card (inertiaCoinvariants F (UnramifiedClosure F) (SeparableClosure F)
      (fundamentalGroupGalois F (WeilGm.normOne (CommRingCat.of F) E) (SeparableClosure F) hG)) =
        2 :=
    card_inertiaCoinvariants_of_sign _ (· ∈ E.fixingSubgroup) f hρ hg hgE
  have h : Nat.card (inertiaInvariants F (UnramifiedClosure F) (SeparableClosure F)
      (fundamentalGroupGalois F (WeilGm.normOne (CommRingCat.of F) E) (SeparableClosure F) hG)) =
        2 :=
    (Nat.card_congr ((LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv).toEquiv).trans hcard
  exact h

/-- For an unramified quadratic extension `E/F`, `(π₁(T)_I)^Γ` is trivial for the norm-one
torus `T`. -/
theorem normOne_card_reductiveInvariantTarget_of_unramified
    (hdeg : Module.finrank F E = 2) (hun : ArithmeticUnramified F E)
    (hG : IsConnectedReductive (WeilGm.normOne (CommRingCat.of F) E)) :
    Nat.card (ReductiveInvariantTarget F (WeilGm.normOne (CommRingCat.of F) E) hG) = 1 := by
  have hex := exists_not_mem_fixingSubgroup F E hdeg
  obtain ⟨σ, hσ⟩ := hex
  have hf := nonempty_normOne_fundamentalGroup_addEquiv_int F E hdeg hG
  obtain ⟨f⟩ := hf
  have hρ := normOne_fundamentalGroupGalois_sign F E hdeg hG
  have htf : ∀ x : fundamentalGroup F (WeilGm.normOne (CommRingCat.of F) E)
      (SeparableClosure F) hG, x + x = 0 → x = 0 := by
    intro x hx
    have h : f x + f x = 0 := (f.map_add x x).symm.trans ((congrArg f hx).trans f.map_zero)
    have h' : f x = 0 := by omega
    exact f.injective (h'.trans f.map_zero.symm)
  have hbot : inertiaInvariants F (UnramifiedClosure F) (SeparableClosure F)
      (fundamentalGroupGalois F (WeilGm.normOne (CommRingCat.of F) E) (SeparableClosure F) hG) =
        ⊥ :=
    inertiaInvariants_eq_bot_of_sign _ (· ∈ E.fixingSubgroup) hρ
      (fun g hg => relativeInertia_le_fixingSubgroup F E hun hg) hσ htf
  have h : Nat.card (inertiaInvariants F (UnramifiedClosure F) (SeparableClosure F)
      (fundamentalGroupGalois F (WeilGm.normOne (CommRingCat.of F) E) (SeparableClosure F) hG)) =
        1 :=
    (Nat.card_congr (LinearEquiv.ofEq _ _ hbot).toEquiv).trans Nat.card_unique
  exact h

end NormOne

/-! ### `T(F)^0` for the norm-one torus of a quadratic extension -/

section ZeroSubgroup

open LocalGalois.Separable
open scoped CategoryTheory.MonObj

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : IntermediateField F (SeparableClosure F)} [FiniteDimensional F E]

namespace ParahoricBuildingData

/-- For the norm-one torus `T` of a ramified quadratic extension `E/F`, the image `T(F)^0` of
`Z(F)^0` has index `2` in `T(F)`. -/
theorem normOne_centralizerZero_map_index_of_not_unramified
    (P : ParahoricBuildingData (WeilGm.normOne (CommRingCat.of F) E))
    (hdeg : Module.finrank F E = 2) (hram : ¬ ArithmeticUnramified F E) :
    (P.centralizerZero.map (rationalPoints.map P.centralizer.j)).index = 2 := by
  have : Algebra.IsSeparable F E :=
    Algebra.isSeparable_tower_bot_of_isSeparable F E (SeparableClosure F)
  have hT : IsTorus (WeilGm.normOne (CommRingCat.of F) E) :=
    WeilGm.normOne_isTorus_of_finite_separable F E
  have hG : IsConnectedReductive (WeilGm.normOne (CommRingCat.of F) E) :=
    hT.isConnectedReductive_of_fieldSplitting
  rw [← P.zeroSubgroup_eq_of_isTorus hT, P.zeroSubgroup_index hG]
  exact normOne_card_reductiveInvariantTarget_of_not_unramified F E hdeg hram hG

/-- For the norm-one torus `T` of an unramified quadratic extension `E/F`, the image `T(F)^0` of
`Z(F)^0` is all of `T(F)`. -/
theorem normOne_centralizerZero_map_eq_top_of_unramified
    (P : ParahoricBuildingData (WeilGm.normOne (CommRingCat.of F) E))
    (hdeg : Module.finrank F E = 2) (hun : ArithmeticUnramified F E) :
    P.centralizerZero.map (rationalPoints.map P.centralizer.j) = ⊤ := by
  have : Algebra.IsSeparable F E :=
    Algebra.isSeparable_tower_bot_of_isSeparable F E (SeparableClosure F)
  have hT : IsTorus (WeilGm.normOne (CommRingCat.of F) E) :=
    WeilGm.normOne_isTorus_of_finite_separable F E
  have hG : IsConnectedReductive (WeilGm.normOne (CommRingCat.of F) E) :=
    hT.isConnectedReductive_of_fieldSplitting
  apply Subgroup.index_eq_one.mp
  rw [← P.zeroSubgroup_eq_of_isTorus hT, P.zeroSubgroup_index hG]
  exact normOne_card_reductiveInvariantTarget_of_unramified F E hdeg hun hG

end ParahoricBuildingData

end ZeroSubgroup

end Langlands.Geometry.Building
