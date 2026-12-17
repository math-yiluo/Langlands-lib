import Langlands.GroupScheme.Loop.RestrictScalarsEmbedding
import Langlands.GroupScheme.Loop.LatticeComparisonProof
import Langlands.GroupScheme.Loop.LatticeCriterionProof
import Langlands.RingTheory.Grassmannian.InvariantSummand
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Restriction of scalars on lattices by finite coefficient windows -/

noncomputable section

open CategoryTheory TensorProduct Matrix

universe u

namespace Langlands.GroupScheme.Loop
namespace ScalarRestriction

open Langlands.GroupScheme.Loop.Lattice
open Langlands.Grassmannian.InvariantSummand

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {k K A B : Type u} [Field k] [Field K] [Algebra k K] [Module.Finite k K]
  [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] {r N : ℕ}

set_option maxHeartbeats 800000

/-- Coordinates in the scalar extension of a fixed basis. -/
def coord (k K A : Type u) [Field k] [Field K] [Algebra k K] [Module.Finite k K]
    [CommRing A] [Algebra k A] : (K ⊗[k] A) ≃ₗ[A] (Fin (Module.finrank k K) → A) :=
  (Algebra.TensorProduct.commRight k A K).symm.toLinearEquiv.trans
    (((Module.finBasis k K).baseChange A).equivFun)

lemma coord_tmul (x : K) (a : A) (j : Fin (Module.finrank k K)) :
    coord k K A (x ⊗ₜ[k] a) j = (Module.finBasis k K).repr x j • a := by
  change ((Module.finBasis k K).baseChange A).repr (a ⊗ₜ[k] x) j = _
  rw [Module.Basis.baseChange_repr_tmul]

abbrev coeffMap (K : Type u) [Field K] [Algebra k K] (f : A →ₐ[k] B) :=
  Algebra.TensorProduct.map (AlgHom.id K K) f

lemma coord_natural (f : A →ₐ[k] B) (z : K ⊗[k] A) (j : Fin (Module.finrank k K)) :
    coord k K B (coeffMap K f z) j = f (coord k K A z j) := by
  induction z using TensorProduct.inductionOn with
  | tmul x a =>
    change coord k K B (x ⊗ₜ[k] f a) j = _
    rw [coord_tmul, coord_tmul, map_smul]
  | add _ _ h h' => simp only [map_add, Pi.add_apply, h, h']

/-- The basis expansion, applied to each entry of a coefficient window. -/
def window (k K A : Type u) [Field k] [Field K] [Algebra k K] [Module.Finite k K]
    [CommRing A] [Algebra k A] (r N : ℕ) :
    (Index r N → K ⊗[k] A) ≃ₗ[A] (Index (r * Module.finrank k K) N → A) :=
  (LinearEquiv.piCongrRight (fun _ : Index r N => coord k K A)).trans <|
    (LinearEquiv.curry A A (Index r N) (Fin (Module.finrank k K))).symm.trans <|
      LinearEquiv.funCongrLeft A A ((Equiv.prodAssoc _ _ _).trans
        (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)).symm

lemma window_apply (x : Index r N → K ⊗[k] A) (i : Index (r * Module.finrank k K) N) :
    window k K A r N x i = coord k K A (x (i.1, (finProdFinEquiv.symm i.2).1))
      (finProdFinEquiv.symm i.2).2 := rfl

lemma window_natural (f : A →ₐ[k] B) (x : Index r N → K ⊗[k] A) :
    window k K B r N (coeffMap K f ∘ x) = f ∘ window k K A r N x := by
  funext i
  exact coord_natural f _ _

lemma projective_iff {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FormallyUnramified R S] [Algebra.EssFiniteType R S]
    {I J : Type} [Fintype I] [Fintype J]
    (e : (I → S) ≃ₗ[R] (J → R)) (U : Submodule S (I → S)) (V : Submodule R (J → R))
    (h : ∀ x, e x ∈ V ↔ x ∈ U) :
    Module.Projective S ((I → S) ⧸ U) ↔ Module.Projective R ((J → R) ⧸ V) := by
  let p := (U.mkQ.restrictScalars R).comp e.symm.toLinearMap
  have hp : Function.Surjective p := U.mkQ_surjective.comp e.symm.surjective
  have hk : LinearMap.ker p = V := by
    ext x
    rw [LinearMap.mem_ker]
    change U.mkQ (e.symm x) = 0 ↔ x ∈ V
    rw [← LinearMap.mem_ker, U.ker_mkQ, ← h, e.apply_symm_apply]
  rw [← hk]
  let q := p.quotKerEquivOfSurjective hp
  constructor
  · intro hU
    obtain ⟨s, hs⟩ := U.mkQ.exists_rightInverse_of_surjective U.range_mkQ
    have : Module.Projective R (I → S) := Module.Projective.of_equiv' e.symm
    have : Module.Projective R ((I → S) ⧸ U) :=
      Module.Projective.of_split (s.restrictScalars R) (U.mkQ.restrictScalars R)
        (LinearMap.ext fun x => DFunLike.congr_fun hs x)
    exact Module.Projective.of_equiv' q.symm
  · intro hV
    have := Module.Projective.of_equiv' q
    exact Algebra.FormallyUnramified.projective_of_restrictScalars R S _

lemma window_projective [Algebra.IsSeparable k K]
    (U : Submodule (K ⊗[k] A) (Index r N → K ⊗[k] A))
    (V : Submodule A (Index (r * Module.finrank k K) N → A))
    (h : ∀ x, window k K A r N x ∈ V ↔ x ∈ U) :
    Module.Projective (K ⊗[k] A) ((Index r N → K ⊗[k] A) ⧸ U) ↔
      Module.Projective A ((Index (r * Module.finrank k K) N → A) ⧸ V) := by
  have := Algebra.FormallyUnramified.of_isSeparable k K
  let e := Algebra.TensorProduct.commRight k A K
  have := Algebra.FormallyUnramified.of_surjective e.toAlgHom e.surjective
  have : Module.Finite A (K ⊗[k] A) := Module.Finite.of_surjective
    (coord k K A).symm.toLinearMap (coord k K A).symm.surjective
  exact projective_iff (window k K A r N) U V h

/-- Expand the coefficients of Laurent columns in the same basis. -/
def expand (x : Columns r (K ⊗[k] A)) : Columns (r * Module.finrank k K) A :=
  fun i => (x (finProdFinEquiv.symm i).1).map
    ((LinearMap.proj (finProdFinEquiv.symm i).2).comp (coord k K A).toLinearMap)

lemma expand_coeff (x : Columns r (K ⊗[k] A)) (i : Fin (r * Module.finrank k K)) (n : ℤ) :
    (expand x i).coeff n = coord k K A ((x (finProdFinEquiv.symm i).1).coeff n)
      (finProdFinEquiv.symm i).2 := rfl

lemma expand_band {x : Columns r (K ⊗[k] A)} {n : ℤ} :
    expand x ∈ band _ A n ↔ x ∈ band r (K ⊗[k] A) n := by
  rw [mem_band_iff, mem_band_iff]
  constructor
  · intro h i m hm
    apply (coord k K A).injective
    rw [map_zero]
    funext j
    simpa only [expand_coeff, Equiv.symm_apply_apply, Pi.zero_apply] using h (finProdFinEquiv (i, j)) m hm
  · intro h i m hm
    rw [expand_coeff, h _ _ hm, map_zero, Pi.zero_apply]

lemma expand_block (x : Columns r (K ⊗[k] A)) :
    block _ N A (expand x) = window k K A r N (block r N (K ⊗[k] A) x) := rfl

lemma expand_X (x : Columns r (K ⊗[k] A)) :
    expand ((PowerSeries.X : PowerSeries (K ⊗[k] A)) • x) =
      (PowerSeries.X : PowerSeries A) • expand x := by
  funext i
  ext n
  rw [expand_coeff, X_coeff, X_coeff, expand_coeff]

lemma window_shift (x : Index r N → K ⊗[k] A) :
    window k K A r N (shift r N _ *ᵥ x) = shift _ N A *ᵥ window k K A r N x := by
  obtain ⟨y, hy, rfl⟩ := block_surjective x
  rw [← block_shift hy, ← expand_block, expand_X, block_shift (expand_band.mpr hy), expand_block]

/-- Multiplication by a constant from the extension in the expanded window. -/
def act (k K A : Type u) [Field k] [Field K] [Algebra k K] [Module.Finite k K]
    [CommRing A] [Algebra k A] (r N : ℕ) (c : K) :
    Module.End A (Index (r * Module.finrank k K) N → A) :=
  let w := window k K A r N
  w.toLinearMap.comp <| ((c ⊗ₜ[k] (1 : A)) •
    (LinearMap.id (R := A) (M := Index r N → K ⊗[k] A))).comp w.symm.toLinearMap

lemma act_window (c : K) (x : Index r N → K ⊗[k] A) :
    act k K A r N c (window k K A r N x) = window k K A r N ((c ⊗ₜ[k] (1 : A)) • x) := by
  simp [act]

lemma act_natural (f : A →ₐ[k] B) (c : K) (y : Index (r * Module.finrank k K) N → A) :
    act k K B r N c (f ∘ y) = f ∘ act k K A r N c y := by
  obtain ⟨x, rfl⟩ := (window k K A r N).surjective y
  rw [← window_natural, act_window, act_window, ← window_natural]
  congr 1
  funext i
  change (c ⊗ₜ[k] (1 : B)) * coeffMap K f (x i) = coeffMap K f ((c ⊗ₜ[k] (1 : A)) * x i)
  rw [map_mul]
  change _ = (c ⊗ₜ[k] f (1 : A)) * _
  rw [map_one]

/-- Stability of an expanded window under the action of the extension field. -/
def Stable (k K : Type u) [Field k] [Field K] [Algebra k K] [Module.Finite k K]
    {A : Type u} [CommRing A] [Algebra k A] {r N : ℕ}
    (V : Submodule A (Index (r * Module.finrank k K) N → A)) : Prop :=
  ∀ (c : K) y, y ∈ V → act k K A r N c y ∈ V

local notation "extW" => Langlands.Grassmannian.InvariantSummand.extend

section Windows

variable {U : Submodule (K ⊗[k] A) (Index r N → K ⊗[k] A)}
    {V : Submodule A (Index (r * Module.finrank k K) N → A)}

lemma stable_of_window (h : ∀ x, window k K A r N x ∈ V ↔ x ∈ U) : Stable k K V := by
  intro c y hy
  obtain ⟨x, rfl⟩ := (window k K A r N).surjective y
  rw [act_window, h]
  exact U.smul_mem _ ((h x).mp hy)

/-- A stable window is a module over the full tensor product. -/
def Stable.lift (hv : Stable k K V) : Submodule (K ⊗[k] A) (Index r N → K ⊗[k] A) where
  carrier := {x | window k K A r N x ∈ V}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change window k K A r N (x + y) ∈ V
    rw [map_add]
    exact V.add_mem hx hy
  smul_mem' := by
    intro z x hx
    change window k K A r N x ∈ V at hx
    change window k K A r N (z • x) ∈ V
    induction z using TensorProduct.inductionOn with
    | tmul c a =>
      have he : (c ⊗ₜ[k] a) • x = a • ((c ⊗ₜ[k] (1 : A)) • x) := by
        rw [← IsScalarTower.algebraMap_smul (K ⊗[k] A) a, ← mul_smul,
          Algebra.TensorProduct.right_algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, mul_one]
      rw [he, map_smul, ← act_window]
      exact V.smul_mem _ (hv _ _ hx)
    | add _ _ h h' => rw [add_smul, map_add]; exact V.add_mem h h'

set_option maxRecDepth 4000 in
lemma stable_extend_iff (f : A →ₐ[k] B) : Stable k K (extW f.toRingHom V) ↔
    ∀ (c : K) z, z ∈ V → f ∘ act k K A r N c z ∈ extW f.toRingHom V := by
  constructor
  · intro h c z hz
    rw [← act_natural]
    exact h c _ (Submodule.subset_span ⟨z, hz, rfl⟩)
  intro h c
  change extW f.toRingHom V ≤ (extW f.toRingHom V).comap (act k K B r N c)
  apply Submodule.span_le.mpr
  rintro _ ⟨z, hz, rfl⟩
  have hh := h c z hz
  rw [← act_natural] at hh
  exact hh

lemma Stable.extend (hv : Stable k K V) (f : A →ₐ[k] B) : Stable k K (extW f.toRingHom V) :=
  (stable_extend_iff f).mpr fun c z hz => Submodule.subset_span ⟨_, hv c z hz, rfl⟩

lemma window_extend (h : ∀ x, window k K A r N x ∈ V ↔ x ∈ U) (f : A →ₐ[k] B) :
    ∀ x, window k K B r N x ∈ extW f.toRingHom V ↔
      x ∈ extW (coeffMap K f).toRingHom U := by
  let V' := extW f.toRingHom V
  let U' := extW (coeffMap K f).toRingHom U
  let w := window k K B r N
  have hv : Stable k K V' := (stable_of_window h).extend f
  have h₁ : U' ≤ hv.lift := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.subset_span ⟨_, (h x).mpr hx, (window_natural f x).symm⟩
  have h₂ : V' ≤ (U'.restrictScalars B).comap w.symm.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := (window k K A r N).surjective y
    change (window k K B r N).symm (f ∘ window k K A r N x) ∈ U'
    rw [← window_natural, LinearEquiv.symm_apply_apply]
    exact Submodule.subset_span ⟨_, (h x).mp hy, rfl⟩
  intro x
  refine ⟨fun hx => ?_, fun hx => h₁ hx⟩
  have he : w.symm (w x) ∈ U' := h₂ hx
  rwa [LinearEquiv.symm_apply_apply] at he

end Windows

/-- Test stability by pushing forward the failure of one projection to fix each translate. -/
lemma closed_stable (k K : Type u) [Field k] [Field K] [Algebra k K] [Module.Finite k K]
    {A : Type u} [CommRing A] [Algebra k A] {r N : ℕ}
    (V : Submodule A (Index (r * Module.finrank k K) N → A))
    (h : Module.Projective A ((Index (r * Module.finrank k K) N → A) ⧸ V)) :
    ∃ I : Ideal A, ∀ {B : Type u} [CommRing B] [Algebra k B] (f : A →ₐ[k] B),
      Stable k K (extW f.toRingHom V) ↔ I ≤ RingHom.ker f := by
  obtain ⟨E, hE, he⟩ := exists_projection V h
  let D := Index (r * Module.finrank k K) N
  let S : Set A := {a | ∃ (c : K) (z : D → A), z ∈ V ∧ ∃ i : D,
    (E *ᵥ act k K A r N c z) i - act k K A r N c z i = a}
  refine ⟨Ideal.span S, fun {B} _ _ f => ?_⟩
  have hE' : E.map f.toRingHom * E.map f.toRingHom = E.map f.toRingHom := by
    rw [← RingHom.mapMatrix_apply, ← map_mul, hE]
  have fixed (x : D → A) : f ∘ x ∈ extW f.toRingHom V ↔
      ∀ i, (E *ᵥ x) i - x i ∈ RingHom.ker f := by
    rw [he, extend_cols, mem_cols hE', funext_iff]
    apply forall_congr'
    intro i
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    exact iff_of_eq (congrArg (· = f (x i)) (f.toRingHom.map_mulVec E x i).symm)
  rw [stable_extend_iff, Ideal.span_le]
  constructor
  · rintro H _ ⟨c, z, hz, i, rfl⟩
    exact (fixed _).mp (H c z hz) i
  · intro H c z hz
    exact (fixed _).mpr fun i => H ⟨c, z, hz, i, rfl⟩

section Lattices

variable {L : DiscSubmodule r (K ⊗[k] A)}
    {M : DiscSubmodule (r * Module.finrank k K) A}

/-- A bound-independent description of corresponding disc submodules. -/
def Matches (L : DiscSubmodule r (K ⊗[k] A))
    (M : DiscSubmodule (r * Module.finrank k K) A) : Prop :=
  ∀ x, expand x ∈ M ↔ x ∈ L

lemma Matches.bounds (h : Matches L M) (hm : HasBounds N M) : HasBounds N L := by
  rw [bounds_iff] at hm ⊢
  exact ⟨fun x hx => (h x).mp (hm.1 (expand_band.mpr hx)),
    fun x hx => expand_band.mp (hm.2 ((h x).mpr hx))⟩

lemma matches_iff (hl : HasBounds N L) (hm : HasBounds N M) :
    Matches L M ↔ ∀ x, window k K A r N x ∈ truncate N M ↔ x ∈ truncate N L := by
  constructor
  · intro h v
    obtain ⟨x, hx, rfl⟩ := block_surjective v
    rw [← expand_block]
    exact ⟨fun hv => ⟨x, (h x).mp (mem_of_block_mem hm (expand_band.mpr hx) hv), rfl⟩,
      fun hv => ⟨expand x, (h x).mpr (mem_of_block_mem hl hx hv), rfl⟩⟩
  · intro h x
    have he := h (block r N _ x)
    rw [← expand_block] at he
    exact ⟨fun hx => mem_of_block_mem hl (expand_band.mp ((bounds_iff.mp hm).2 hx))
      (he.mp ⟨_, hx, rfl⟩), fun hx => mem_of_block_mem hm (expand_band.mpr ((bounds_iff.mp hl).2 hx))
      (he.mpr ⟨_, hx, rfl⟩)⟩

lemma Matches.trunc (h : Matches L M) (hm : HasBounds N M) :
    ∀ x, window k K A r N x ∈ truncate N M ↔ x ∈ truncate N L :=
  (matches_iff (h.bounds hm) hm).mp h

lemma Matches.unique {M' : DiscSubmodule (r * Module.finrank k K) A}
    (h : Matches L M) (h' : Matches L M') (hm : IsLattice M) (hm' : IsLattice M') : M = M' := by
  obtain ⟨n, hn⟩ := (latticeBounds ⟨M, hm⟩).1
  obtain ⟨m, hm⟩ := (latticeBounds ⟨M', hm'⟩).1
  have h₁ : HasBounds (max n m) M := HasBounds.mono hn (le_max_left _ _)
  have h₂ : HasBounds (max n m) M' := HasBounds.mono hm (le_max_right _ _)
  refine (existsUnique_truncate _ (truncate_stable h₁)).unique ⟨h₁, rfl⟩ ⟨h₂, ?_⟩
  ext v
  obtain ⟨x, rfl⟩ := (window k K A r (max n m)).surjective v
  rw [h.trunc h₁, h'.trunc h₂]

lemma Matches.extend (h : Matches L M) (hm : IsLattice M) (f : A →ₐ[k] B) :
    Matches (Lattice.extend (coeffMap K f).toRingHom L) (Lattice.extend f.toRingHom M) := by
  obtain ⟨n, hn⟩ := (latticeBounds ⟨M, hm⟩).1
  have hb : HasBounds n M := hn
  apply (matches_iff ((h.bounds hb).extend _) (hb.extend _)).mpr
  rw [truncate_extend _ hb, truncate_extend _ (h.bounds hb)]
  exact window_extend (h.trunc hb) f

variable [Algebra.IsSeparable k K]

lemma Matches.lattice_iff (h : Matches L M) (hm : HasBounds N M) :
    IsLattice L ↔ IsLattice M := by
  rw [latticeCriterion L (h.bounds hm), latticeCriterion M hm]
  exact window_projective _ _ (h.trunc hm)

lemma exists_matches (hL : IsLattice L) :
    ∃ M : Lattice (r * Module.finrank k K) A, Matches L M.val := by
  obtain ⟨n, hn⟩ := (latticeBounds ⟨L, hL⟩).1
  have hl : HasBounds n L := hn
  let w := window k K A r n
  let V := ((truncate n L).restrictScalars A).map w.toLinearMap
  have hv (x) : w x ∈ V ↔ x ∈ truncate n L := by
    constructor
    · rintro ⟨y, hy, he⟩
      exact w.injective he ▸ (show y ∈ truncate n L from hy)
    · exact fun hx => ⟨x, hx, rfl⟩
  have hs : ∀ v ∈ V, shift _ n A *ᵥ v ∈ V := by
    intro v h
    obtain ⟨x, rfl⟩ := w.surjective v
    rw [← window_shift, hv]
    exact truncate_stable hl _ ((hv x).mp h)
  obtain ⟨M, ⟨hm, he⟩, _⟩ := existsUnique_truncate V hs
  have h : Matches L M := (matches_iff hl hm).mpr (by rw [he]; exact hv)
  exact ⟨⟨M, (h.lattice_iff hm).mp hL⟩, h⟩

lemma exists_preimage (hm : HasBounds N M) (hM : IsLattice M)
    (hs : Stable k K (truncate N M)) :
    ∃ L : Lattice r (K ⊗[k] A), Matches L.val M := by
  have ht : ∀ x ∈ hs.lift, shift r N _ *ᵥ x ∈ hs.lift := by
    intro x hx
    change window k K A r N (shift r N _ *ᵥ x) ∈ truncate N M
    rw [window_shift]
    exact truncate_stable hm _ hx
  obtain ⟨L, ⟨hl, he⟩, _⟩ := existsUnique_truncate hs.lift ht
  have h : Matches L M := (matches_iff hl hm).mpr (by rw [he]; intro x; rfl)
  exact ⟨⟨L, (h.lattice_iff hm).mpr hM⟩, h⟩

/-- The unique lattice having the basis-expanded window of the original. -/
def restrict (L : Lattice r (K ⊗[k] A)) : Lattice (r * Module.finrank k K) A :=
  (exists_matches L.property).choose

lemma restrict_spec (L : Lattice r (K ⊗[k] A)) : Matches L.val (restrict L).val :=
  (exists_matches L.property).choose_spec

lemma restrict_injective : Function.Injective (restrict (k := k) (K := K) (A := A) (r := r)) := by
  intro L L' h
  apply Subtype.ext
  ext x
  rw [← restrict_spec L x, ← restrict_spec L' x, h]

lemma restrict_range (M : Lattice (r * Module.finrank k K) A) (hm : HasBounds N M.val) :
    M ∈ Set.range (restrict (k := k) (K := K) (r := r)) ↔ Stable k K (truncate N M.val) := by
  constructor
  · rintro ⟨L, rfl⟩
    exact stable_of_window ((restrict_spec L).trunc hm)
  · intro hs
    obtain ⟨L, h⟩ := exists_preimage hm M.property hs
    exact ⟨L, Subtype.ext ((restrict_spec L).unique h (restrict L).property M.property)⟩

end Lattices

variable [Algebra.IsSeparable k K]

lemma restrict_natural (f : A →ₐ[k] B) (L : Lattice r (K ⊗[k] A))
    (L' : Lattice r (K ⊗[k] B)) (he : L'.val = Lattice.extend (coeffMap K f).toRingHom L.val) :
    (restrict L').val = Lattice.extend f.toRingHom (restrict L).val := by
  have h := (restrict_spec L).extend (restrict L).property f
  rw [← he] at h
  exact (restrict_spec L').unique h (restrict L').property
    (((latticeBaseChange (restrict L)).2 f.toRingHom).1)

lemma restrict_closed (M : Lattice (r * Module.finrank k K) A) :
    ∃ I : Ideal A, ∀ {B : Type u} [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
      (M' : Lattice (r * Module.finrank k K) B), M'.val = Lattice.extend f.toRingHom M.val →
        (M' ∈ Set.range (restrict (k := k) (K := K) (r := r)) ↔ I ≤ RingHom.ker f) := by
  obtain ⟨n, hn⟩ := (latticeBounds M).1
  have hb : HasBounds n M.val := hn
  obtain ⟨I, hI⟩ := closed_stable k K (truncate n M.val) ((latticeCriterion _ hb).mp M.property)
  refine ⟨I, fun {B} _ _ f M' he => ?_⟩
  have hb' : HasBounds n M'.val := he.symm ▸ hb.extend f.toRingHom
  rw [restrict_range M' hb', he, truncate_extend _ hb]
  exact hI f

lemma range_transport {X Y L M : Type*} (e : L ≃ X) (d : M ≃ Y) (g : L → M) (y : Y) :
    y ∈ Set.range (fun x => d (g (e.symm x))) ↔ d.symm y ∈ Set.range g := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨e.symm x, (d.symm_apply_apply _).symm⟩
  · rintro ⟨x, hx⟩
    exact ⟨e x, by simp only [e.symm_apply_apply, hx, d.apply_symm_apply]⟩

end ScalarRestriction

open ScalarRestriction

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
/-- Restriction of scalars is a closed immersion of the GL Grassmannians on affine tests. -/
theorem restrictScalarsClosedEmbedding :
    RestrictScalarsClosedEmbeddingStatement.{u} := by
  intro k K _ _ _ _ _ r
  let R := CommRingCat.of k
  let S := CommRingCat.of K
  let D := r * Module.finrank k K
  let G := GeneralLinear.groupScheme (Fin r) (CommRingCat.of (PowerSeries K))
  let H := GeneralLinear.groupScheme (Fin D) (CommRingCat.of (PowerSeries k))
  let F := CommAlgCat.extendScalars R K
  obtain ⟨e, he⟩ := latticeComparison S r
  obtain ⟨d, hd⟩ := latticeComparison R D
  let g (A : CommAlgCat.{u} R) : Lattice r (F.obj A) → Lattice D A :=
    ScalarRestriction.restrict (k := k) (K := K) (A := A) (r := r)
  let a (A : CommAlgCat.{u} R) (x : Grassmannian G (F.obj A)) :=
    d A (g A ((e (F.obj A)).symm x))
  refine ⟨{ app := fun A => TypeCat.ofHom (a A), naturality := ?_ }, ?_, ?_⟩
  · intro A B f
    ext x
    change a B (mapGrassmannian (k := S) G (F.map f) x) = mapGrassmannian (k := R) H f (a A x)
    apply (d B).symm.injective
    apply Subtype.ext
    rw [hd]
    unfold a
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact restrict_natural (k := k) (K := K) (r := r) f.hom ((e (F.obj A)).symm x)
      ((e (F.obj B)).symm (mapGrassmannian (k := S) G (F.map f) x)) (he (F.map f) x)
  · intro A
    have hg : Function.Injective (g A) := restrict_injective (k := k) (K := K) (A := A) (r := r)
    exact (d A).injective.comp (hg.comp (e (F.obj A)).symm.injective)
  · intro A x
    obtain ⟨I, hI⟩ := restrict_closed (k := k) (K := K) (r := r) (A := A) ((d A).symm x)
    refine ⟨I, fun B f => ?_⟩
    change mapGrassmannian (k := R) H f x ∈ Set.range (a B) ↔ I ≤ RingHom.ker f.hom
    exact (range_transport (e (F.obj B)) (d B) (g B) _).trans
      (hI f.hom ((d B).symm (mapGrassmannian (k := R) H f x)) (hd f x))

end Langlands.GroupScheme.Loop
