import Langlands.Endoscopy.Nonstandard.TripleLevi
import Langlands.Endoscopy.Weighted.DiagramForwardEllipticLeviProof
import Langlands.Endoscopy.Weighted.DiagramLeviCoverProof
import Langlands.Endoscopy.Weighted.DiagramInnerClassProof
import Langlands.Endoscopy.Weighted.PairedRootScaling

/-! # Standard Levi subgroups and nonstandard Lie correspondence: proof -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard

open _root_.CategoryTheory GroupScheme Weighted LocalDuality Langlands.Ngo.Nonstandard
open scoped TensorProduct

namespace TripleLeviProof

/-! ### Rational lattices and lines -/

section Lattice

theorem ratMap_cochar_injective (D : BasedDatum) : Function.Injective (ratMap D.Y) :=
  Module.Flat.tensorProduct_mk_injective ℤ D.Y ℚ

/-- A root evaluated on a cocharacter, as a value of the rational pairing. -/
theorem root'_rat (D : BasedDatum) (i : D.I) (y : D.Y) :
    ((D.datum.root' i y : ℤ) : ℚ) = D.pairing (ratMap D.X (D.datum.root i)) (ratMap D.Y y) :=
  (PairedCut.pairing_rat D _ y).symm

/-- A bijection of index sets along which `e` multiplies vectors by nonzero scalars
carries the lines of the corresponding subsets onto each other. -/
theorem carriesLines_of_scale {V W ι κ : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (e : V ≃ₗ[ℚ] W) (f : ι → V) (g : κ → W) (σ : ι ≃ κ)
    (c : ι → ℚ) (hc : ∀ i, c i ≠ 0) (he : ∀ i, e (f i) = c i • g (σ i))
    (S : Set ι) (S' : Set κ) (hS : ∀ i, i ∈ S ↔ σ i ∈ S') :
    CarriesLines e (f '' S) (g '' S') := by
  unfold CarriesLines
  rw [Set.image_image, Set.image_image]
  ext L
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨σ i, (hS i).mp hi, ?_⟩
    beta_reduce
    rw [he, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (hc i))]
  · rintro ⟨k, hk, rfl⟩
    refine ⟨σ.symm k, (hS _).mpr (by rwa [σ.apply_symm_apply]), ?_⟩
    beta_reduce
    rw [he, σ.apply_symm_apply, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (hc _))]

/-- Based automorphisms permute the simple roots. -/
theorem simple_image {D : BasedDatum} (a : D.datum.Aut)
    (ha : ∀ i, i ∈ D.base.support ↔ a.indexEquiv i ∈ D.base.support) :
    a.indexEquiv '' D.simple = D.simple := by
  ext k
  simp only [BasedDatum.simple, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact (ha i).mp hi
  · intro hk
    exact ⟨a.indexEquiv.symm k, (ha _).mpr (by simpa using hk), by simp⟩

end Lattice

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-! ### Standard faces -/

section Face

variable {p r : DiagramPinned F K} {ν : p.datum.Y} (face : DiagramStandardFace p r ν)

/-- The pullback of characters identifies the expansions in simple roots, so a
root of the face and its image have the same height. -/
theorem height_index (i : r.datum.I) :
    p.datum.base.height (face.index i) = r.datum.base.height i := by
  classical
  obtain ⟨g, hg, -, hsum⟩ := r.datum.base.exists_root_eq_sum_int i
  let g' : p.datum.I → ℤ := Function.extend face.index g 0
  have hg' : ∀ k, g' (face.index k) = g k := fun k =>
    face.index.injective.extend_apply g 0 k
  have hsub : r.datum.base.support.map face.index ⊆ p.datum.base.support := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
    exact (face.simple k).mp hk
  have hzero : ∀ j ∈ p.datum.base.support, j ∉ r.datum.base.support.map face.index →
      g' j = 0 := by
    intro j _ hj
    by_cases h : ∃ k, face.index k = j
    · obtain ⟨k, rfl⟩ := h
      rw [hg']
      by_contra hk
      exact hj (Finset.mem_map_of_mem _ (hg hk))
    · exact Function.extend_apply' _ _ _ h
  have hroot : p.datum.datum.root (face.index i) =
      ∑ j ∈ p.datum.base.support, g' j • p.datum.datum.root j := by
    apply face.pull.injective
    rw [face.roots, hsum, map_sum,
      ← Finset.sum_subset hsub (fun j hj hj' => by rw [hzero j hj hj', zero_smul, map_zero]),
      Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, hg', face.roots]
  rw [RootPairing.Base.height_eq_sum hroot, RootPairing.Base.height_eq_sum hsum,
    ← Finset.sum_subset hsub hzero, Finset.sum_map]
  exact Finset.sum_congr rfl fun k _ => hg' k

theorem isPos_index (i : r.datum.I) :
    p.datum.base.IsPos (face.index i) ↔ r.datum.base.IsPos i := by
  rw [RootPairing.Base.isPos_iff, RootPairing.Base.isPos_iff, height_index face]

/-- The face pairing after rationalization. -/
theorem face_pairing (x : p.datum.XQ) (y : r.datum.YQ) :
    r.datum.pairing (face.pull.baseChange ℤ ℚ _ _ x) y =
      p.datum.pairing x (face.push.baseChange ℤ ℚ _ _ y) := by
  obtain ⟨s, χ, hs, hx⟩ := PairedCut.clear_multiple x
  obtain ⟨t, z, ht, hy⟩ := PairedCut.clear_multiple y
  have h : r.datum.pairing (face.pull.baseChange ℤ ℚ _ _ ((s : ℚ) • x)) ((t : ℚ) • y) =
      p.datum.pairing ((s : ℚ) • x) (face.push.baseChange ℤ ℚ _ _ ((t : ℚ) • y)) := by
    rw [hx, hy]
    change r.datum.pairing (ratMap _ (face.pull χ)) (ratMap _ z) =
      p.datum.pairing (ratMap _ χ) (ratMap _ (face.push z))
    rw [PairedCut.pairing_rat, PairedCut.pairing_rat, face.pairing]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  exact mul_left_cancel₀ (Int.cast_ne_zero.mpr hs)
    (mul_left_cancel₀ (Int.cast_ne_zero.mpr ht) h)

/-- The star action on characters, after rationalization. -/
theorem face_star (σ : K ≃ₐ[F] K) (z : p.datum.XQ) :
    face.pull.baseChange ℤ ℚ _ _
        ((pinningStar p.pin σ).val.weightEquiv.baseChange ℤ ℚ _ _ z) =
      (pinningStar r.pin σ).val.weightEquiv.baseChange ℤ ℚ _ _
        (face.pull.baseChange ℤ ℚ _ _ z) := by
  have h : (pinningStar p.pin σ).val.weightEquiv.trans face.pull =
      face.pull.trans (pinningStar r.pin σ).val.weightEquiv :=
    LinearEquiv.ext (face.star σ)
  have h' := congrArg (fun e => LinearEquiv.baseChange ℤ ℚ _ _ e z) h
  simpa only [LinearEquiv.baseChange_trans, LinearEquiv.trans_apply] using h'

/-- The pushforward of cocharacters commutes with the inverse coweight maps of the
star actions, by transposition of `DiagramStandardFace.star`. -/
theorem face_coweight_int (σ : K ≃ₐ[F] K) (y : r.datum.Y) :
    face.push ((pinningStar r.pin σ).val.coweightEquiv.symm y) =
      (pinningStar p.pin σ).val.coweightEquiv.symm (face.push y) := by
  apply p.datum.datum.flip.toPerfPair.injective
  refine LinearMap.ext fun χ => ?_
  have hw : (pinningStar r.pin σ).val.weightEquiv.symm (face.pull χ) =
      face.pull ((pinningStar p.pin σ).val.weightEquiv.symm χ) := by
    rw [LinearEquiv.symm_apply_eq, ← face.star, LinearEquiv.apply_symm_apply]
  change p.datum.datum.toLinearMap χ (face.push _) = p.datum.datum.toLinearMap χ _
  rw [← face.pairing, ← DiagramForwardEllipticLeviProof.pair_weight_symm,
    ← DiagramForwardEllipticLeviProof.pair_weight_symm, ← face.pairing, hw]

theorem face_coweight (σ : K ≃ₐ[F] K) (y : r.datum.YQ) :
    face.push.baseChange ℤ ℚ _ _
        ((pinningStar r.pin σ).val.coweightEquiv.symm.baseChange ℤ ℚ _ _ y) =
      (pinningStar p.pin σ).val.coweightEquiv.symm.baseChange ℤ ℚ _ _
        (face.push.baseChange ℤ ℚ _ _ y) := by
  have h : (pinningStar r.pin σ).val.coweightEquiv.symm.trans face.push =
      face.push.trans (pinningStar p.pin σ).val.coweightEquiv.symm :=
    LinearEquiv.ext (face_coweight_int face σ)
  have h' := congrArg (fun e => LinearEquiv.baseChange ℤ ℚ _ _ e y) h
  simpa only [LinearEquiv.baseChange_trans, LinearEquiv.trans_apply] using h'

/-- Evaluation after pushing a cocharacter tensor uses the pulled back character. -/
theorem toral_push (x : K ⊗[ℤ] r.datum.Y) :
    diagramToralPoint p.datum K (face.push.toLinearMap.baseChange K x) =
      (diagramToralPoint r.datum K x).comp face.pull.toLinearMap := by
  refine LinearMap.ext fun χ => ?_
  change _ = diagramToralPoint r.datum K x (face.pull χ)
  induction x using TensorProduct.inductionOn with
  | tmul c y =>
    rw [LinearMap.baseChange_tmul, DiagramInnerClassProof.diagramToralPoint_tmul,
      DiagramInnerClassProof.diagramToralPoint_tmul, face.pairing]
    rfl
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- The inclusion of a standard face maps the rational locus of a toral class into
the rational locus of the class obtained by pulling back characters. -/
theorem face_mapsTo (X : ToralPoint r.datum K) :
    Set.MapsTo (Lie.targetMapLinear face.incl F) (stableToralClass r.pin X)
      (stableToralClass p.pin (X.comp face.pull.toLinearMap)) := by
  obtain ⟨x, rfl⟩ := DiagramLieCoverLattice.toral_bijective.2 X
  intro Y hY
  obtain ⟨u, hu⟩ := (DiagramLieCoverTorus.mem_iff_vec r.pin _ Y).mp hY
  rw [← toral_push face x]
  refine (DiagramLieCoverTorus.mem_iff_vec p.pin _ _).mpr ⟨u ≫ face.incl.hom.hom, ?_⟩
  rw [lieKernelMapLinear_targetMapLinear, DiagramLieCoverClass.adjoint_target, hu,
    DiagramLeviCoverProof.vec_torus face.torus]

end Face

/-! ### The root formula -/

section Roots

variable {A B : DiagramPinned F K} (T : LeviTriple A B) {μ : A.datum.Y} {ν : B.datum.Y}
  {c : ℚ}

theorem root'_eq (h : ratMap B.datum.Y ν = c • T.j.push (ratMap A.datum.Y μ))
    (i : B.datum.I) :
    ((B.datum.datum.root' i ν : ℤ) : ℚ) =
      c * T.b i * (A.datum.datum.root' (T.τ i) μ : ℚ) := by
  rw [root'_rat, root'_rat, h, map_smul, ← T.j.transpose, (T.roots i).2, map_smul,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

theorem root'_eq_zero_iff (hc : 0 < c)
    (h : ratMap B.datum.Y ν = c • T.j.push (ratMap A.datum.Y μ)) (i : B.datum.I) :
    B.datum.datum.root' i ν = 0 ↔ A.datum.datum.root' (T.τ i) μ = 0 := by
  have hcb : 0 < c * T.b i := mul_pos hc (T.roots i).1
  rw [← Int.cast_eq_zero (α := ℚ), root'_eq T h i, mul_eq_zero, or_iff_right hcb.ne',
    Int.cast_eq_zero]

theorem root'_nonneg_iff (hc : 0 < c)
    (h : ratMap B.datum.Y ν = c • T.j.push (ratMap A.datum.Y μ)) (i : B.datum.I) :
    0 ≤ B.datum.datum.root' i ν ↔ 0 ≤ A.datum.datum.root' (T.τ i) μ := by
  have hcb : 0 < c * T.b i := mul_pos hc (T.roots i).1
  have key := root'_eq T h i
  constructor
  · intro h0
    have h1 : (0 : ℚ) ≤ (B.datum.datum.root' i ν : ℚ) := by exact_mod_cast h0
    rw [key] at h1
    have h2 := (mul_nonneg_iff_of_pos_left hcb).mp h1
    exact_mod_cast h2
  · intro h0
    have h1 : (0 : ℚ) ≤ (A.datum.datum.root' (T.τ i) μ : ℚ) := by exact_mod_cast h0
    have h2 : (0 : ℚ) ≤ (B.datum.datum.root' i ν : ℚ) := by
      rw [key]
      exact mul_nonneg hcb.le h1
    exact_mod_cast h2

theorem coweight_fixed_iff (hc : c ≠ 0)
    (h : ratMap B.datum.Y ν = c • T.j.push (ratMap A.datum.Y μ)) (σ : K ≃ₐ[F] K) :
    (pinningStar A.pin σ).val.coweightEquiv μ = μ ↔
      (pinningStar B.pin σ).val.coweightEquiv ν = ν := by
  have hg := (T.galois σ).2.2.2
  rw [T.chamber₁ σ, T.chamber₂ σ] at hg
  have key : ratMap _ ((pinningStar B.pin σ).val.coweightEquiv.symm ν) =
      c • T.j.push (ratMap _ ((pinningStar A.pin σ).val.coweightEquiv.symm μ)) := by
    change (pinningStar B.pin σ).val.coweightEquiv.symm.baseChange ℤ ℚ _ _ (ratMap _ ν) =
      c • T.j.push ((pinningStar A.pin σ).val.coweightEquiv.symm.baseChange ℤ ℚ _ _
        (ratMap _ μ))
    rw [h, map_smul, hg]
  have e₁ : (pinningStar A.pin σ).val.coweightEquiv μ = μ ↔
      (pinningStar A.pin σ).val.coweightEquiv.symm μ = μ := by
    rw [LinearEquiv.symm_apply_eq, eq_comm]
  have e₂ : (pinningStar B.pin σ).val.coweightEquiv ν = ν ↔
      (pinningStar B.pin σ).val.coweightEquiv.symm ν = ν := by
    rw [LinearEquiv.symm_apply_eq, eq_comm]
  rw [e₁, e₂, ← (ratMap_cochar_injective B.datum).eq_iff, key, h,
    ← (ratMap_cochar_injective A.datum).eq_iff]
  constructor
  · intro h'
    rw [h']
  · intro h'
    exact T.j.push.injective (smul_right_injective _ hc h')

theorem dominantFixed_iff (hc : 0 < c)
    (h : ratMap B.datum.Y ν = c • T.j.push (ratMap A.datum.Y μ)) :
    DominantFixed A μ ↔ DominantFixed B ν := by
  unfold DominantFixed
  refine and_congr ?_ (forall_congr' fun σ => coweight_fixed_iff T hc.ne' h σ)
  constructor
  · intro hA i hi
    exact (root'_nonneg_iff T hc h i).mpr (hA _ ((T.simple i).mp hi))
  · intro hB k hk
    obtain ⟨i, rfl⟩ := T.τ.surjective k
    exact (root'_nonneg_iff T hc h i).mp (hB i ((T.simple i).mpr hk))

/-- The bijection of full standard root subsets. -/
theorem standardRoots_iff (S : Set A.datum.I) :
    StandardRoots A S ↔ StandardRoots B (T.τ ⁻¹' S) := by
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    obtain ⟨d, hd, ν, hν⟩ := DiagramCartanProof.exists_den (T.j.push (ratMap A.datum.Y μ))
    have hc : (0 : ℚ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have h : ratMap B.datum.Y ν = (d : ℚ) • T.j.push (ratMap A.datum.Y μ) := by
      rw [Nat.cast_smul_eq_nsmul]
      exact hν
    refine ⟨ν, (dominantFixed_iff T hc h).mp hμ, ?_⟩
    ext i
    exact (root'_eq_zero_iff T hc h i).symm
  · rintro ⟨ν, hν, hS⟩
    obtain ⟨d, hd, μ, hμ⟩ :=
      DiagramCartanProof.exists_den (T.j.push.symm (ratMap B.datum.Y ν))
    have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    have hc : (0 : ℚ) < (d : ℚ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))
    have h : ratMap B.datum.Y ν = (d : ℚ)⁻¹ • T.j.push (ratMap A.datum.Y μ) := by
      rw [hμ, ← Nat.cast_smul_eq_nsmul ℚ, map_smul, LinearEquiv.apply_symm_apply, smul_smul,
        inv_mul_cancel₀ hd', one_smul]
    refine ⟨μ, (dominantFixed_iff T hc h).mpr hν, ?_⟩
    ext k
    obtain ⟨i, rfl⟩ := T.τ.surjective k
    change i ∈ T.τ ⁻¹' S ↔ _
    rw [hS]
    exact root'_eq_zero_iff T hc h i

end Roots

/-! ### The restricted triple -/

section Restrict

variable {A B M N : DiagramPinned F K} (T : LeviTriple A B) {μ : A.datum.Y} {ν : B.datum.Y}
  (m : DiagramStandardFace A M μ) (n : DiagramStandardFace B N ν)

/-- The rational character pullback of the restricted pair. -/
def restrictPull : N.datum.XQ ≃ₗ[ℚ] M.datum.XQ :=
  (n.pull.baseChange ℤ ℚ _ _).symm.trans (T.j.pull.trans (m.pull.baseChange ℤ ℚ _ _))

/-- The rational cocharacter pushforward of the restricted pair. -/
def restrictPush : M.datum.YQ ≃ₗ[ℚ] N.datum.YQ :=
  (m.push.baseChange ℤ ℚ _ _).trans (T.j.push.trans (n.push.baseChange ℤ ℚ _ _).symm)

theorem restrictPull_apply (x : N.datum.XQ) :
    restrictPull T m n x =
      m.pull.baseChange ℤ ℚ _ _ (T.j.pull ((n.pull.baseChange ℤ ℚ _ _).symm x)) := rfl

theorem restrictPush_apply (y : M.datum.YQ) :
    restrictPush T m n y =
      (n.push.baseChange ℤ ℚ _ _).symm (T.j.push (m.push.baseChange ℤ ℚ _ _ y)) := rfl

variable (hmn : Set.range n.index = T.τ ⁻¹' Set.range m.index)

/-- The matching of the roots of the two faces induced by `T.τ`. -/
def restrictIndex : N.datum.I ≃ M.datum.I :=
  (Equiv.ofInjective n.index n.index.injective).trans
    ((T.τ.subtypeEquiv fun a => by rw [hmn, Set.mem_preimage]).trans
      (Equiv.ofInjective m.index m.index.injective).symm)

theorem index_restrictIndex (i : N.datum.I) :
    m.index (restrictIndex T m n hmn i) = T.τ (n.index i) := by
  simp only [restrictIndex, Equiv.trans_apply, Equiv.apply_ofInjective_symm,
    Equiv.subtypeEquiv_apply, Equiv.ofInjective_apply]

theorem restrict_simple (i : N.datum.I) :
    i ∈ N.datum.simple ↔ restrictIndex T m n hmn i ∈ M.datum.simple := by
  rw [n.simple, T.simple, ← index_restrictIndex T m n hmn i, ← m.simple]

theorem restrict_positive (i : N.datum.I) :
    N.datum.base.IsPos i ↔ M.datum.base.IsPos (restrictIndex T m n hmn i) := by
  rw [← isPos_index n, T.positive, ← index_restrictIndex T m n hmn i, isPos_index m]

theorem restrictPull_root (i : N.datum.I) :
    restrictPull T m n (ratMap N.datum.X (N.datum.datum.root i)) =
      T.b (n.index i) • ratMap M.datum.X (M.datum.datum.root (restrictIndex T m n hmn i)) := by
  have h₁ : (n.pull.baseChange ℤ ℚ _ _).symm (ratMap _ (N.datum.datum.root i)) =
      ratMap _ (B.datum.datum.root (n.index i)) := by
    rw [LinearEquiv.symm_apply_eq, ← n.roots i]
    rfl
  rw [restrictPull_apply, h₁, (T.roots _).2, map_smul, ← index_restrictIndex T m n hmn i]
  congr 1
  exact congrArg (ratMap _) (m.roots _)

theorem restrictPush_coroot (i : N.datum.I) :
    restrictPush T m n (ratMap M.datum.Y (M.datum.datum.coroot (restrictIndex T m n hmn i))) =
      T.b (n.index i) • ratMap N.datum.Y (N.datum.datum.coroot i) := by
  have h₁ : m.push.baseChange ℤ ℚ _ _
      (ratMap _ (M.datum.datum.coroot (restrictIndex T m n hmn i))) =
      ratMap _ (A.datum.datum.coroot (T.τ (n.index i))) := by
    change ratMap _ (m.push _) = _
    rw [m.coroots, index_restrictIndex]
  rw [restrictPush_apply, h₁, T.coroots, map_smul]
  congr 1
  rw [LinearEquiv.symm_apply_eq]
  change _ = ratMap _ (n.push _)
  rw [n.coroots]

theorem restrictPush_coroot' (k : M.datum.I) :
    restrictPush T m n (ratMap M.datum.Y (M.datum.datum.coroot k)) =
      T.b (n.index ((restrictIndex T m n hmn).symm k)) •
        ratMap N.datum.Y (N.datum.datum.coroot ((restrictIndex T m n hmn).symm k)) := by
  have h := restrictPush_coroot T m n hmn ((restrictIndex T m n hmn).symm k)
  rwa [Equiv.apply_symm_apply] at h

theorem restrict_transpose (x : N.datum.XQ) (y : M.datum.YQ) :
    M.datum.pairing (restrictPull T m n x) y = N.datum.pairing x (restrictPush T m n y) := by
  obtain ⟨x, rfl⟩ := (n.pull.baseChange ℤ ℚ _ _).surjective x
  rw [restrictPull_apply, restrictPush_apply, LinearEquiv.symm_apply_apply, face_pairing,
    T.j.transpose, face_pairing, LinearEquiv.apply_symm_apply]

/-- The rational isogeny of the restricted pair. -/
def restrictIsogeny : Isogeny M.datum N.datum where
  pull := restrictPull T m n
  push := restrictPush T m n
  transpose := restrict_transpose T m n
  roots := carriesLines_of_scale _ _ _ (restrictIndex T m n hmn) (fun i => T.b (n.index i))
    (fun i => (T.roots _).1.ne') (restrictPull_root T m n hmn) _ _ (fun _ => by simp)
  simpleRoots := carriesLines_of_scale _ _ _ (restrictIndex T m n hmn)
    (fun i => T.b (n.index i)) (fun i => (T.roots _).1.ne') (restrictPull_root T m n hmn) _ _
    (restrict_simple T m n hmn)
  coroots := carriesLines_of_scale _ _ _ (restrictIndex T m n hmn).symm
    (fun k => T.b (n.index ((restrictIndex T m n hmn).symm k))) (fun k => (T.roots _).1.ne')
    (restrictPush_coroot' T m n hmn) _ _ (fun _ => by simp)
  simpleCoroots := carriesLines_of_scale _ _ _ (restrictIndex T m n hmn).symm
    (fun k => T.b (n.index ((restrictIndex T m n hmn).symm k))) (fun k => (T.roots _).1.ne')
    (restrictPush_coroot' T m n hmn) _ _ (fun k => by
      rw [restrict_simple T m n hmn, Equiv.apply_symm_apply])

theorem restrict_galois (σ : K ≃ₐ[F] K) :
    (restrictIsogeny T m n hmn).ActsTogether (M.pin.galoisAction σ) (N.pin.galoisAction σ) := by
  have hT := T.galois σ
  rw [T.chamber₁ σ, T.chamber₂ σ] at hT
  obtain ⟨-, -, hw, hc⟩ := hT
  rw [m.chamber σ, n.chamber σ]
  refine ⟨simple_image _ (pinningStar M.pin σ).property,
    simple_image _ (pinningStar N.pin σ).property, fun x => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := (n.pull.baseChange ℤ ℚ _ _).surjective x
    change (pinningStar M.pin σ).val.weightEquiv.baseChange ℤ ℚ _ _ (restrictPull T m n _) =
      restrictPull T m n _
    rw [restrictPull_apply, restrictPull_apply, ← face_star n, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, ← face_star m, hw]
  · apply (n.push.baseChange ℤ ℚ _ _).injective
    change n.push.baseChange ℤ ℚ _ _ ((pinningStar N.pin σ).val.coweightEquiv.symm.baseChange
      ℤ ℚ _ _ (restrictPush T m n y)) = n.push.baseChange ℤ ℚ _ _ (restrictPush T m n _)
    rw [restrictPush_apply, restrictPush_apply, face_coweight n]
    simp only [LinearEquiv.apply_symm_apply]
    rw [face_coweight m, hc]

variable [CharZero F] [IsAlgClosure F K]

/-- The restriction of the triple to matching standard faces. -/
def restrict : LeviTriple M N where
  first := quasiSplit_of_rationalChamber diagramStandardLevi M m.chamber
  second := quasiSplit_of_rationalChamber diagramStandardLevi N n.chamber
  chamber₁ := m.chamber
  chamber₂ := n.chamber
  j := restrictIsogeny T m n hmn
  galois := restrict_galois T m n hmn
  τ := restrictIndex T m n hmn
  b i := T.b (n.index i)
  positive := restrict_positive T m n hmn
  simple := restrict_simple T m n hmn
  roots i := ⟨(T.roots _).1, restrictPull_root T m n hmn i⟩
  coroots i := restrictPush_coroot T m n hmn i

theorem restrict_restricts : T.Restricts m n (restrict T m n hmn) := by
  refine ⟨fun y => ?_, fun i => ⟨index_restrictIndex T m n hmn i, rfl⟩⟩
  change n.push.baseChange ℤ ℚ _ _ (restrictPush T m n y) = _
  rw [restrictPush_apply, LinearEquiv.apply_symm_apply]

end Restrict

/-! ### Any restriction -/

section Restricts

variable {A B M N : DiagramPinned F K} {T : LeviTriple A B} {μ : A.datum.Y} {ν : B.datum.Y}
  {m : DiagramStandardFace A M μ} {n : DiagramStandardFace B N ν} {L : LeviTriple M N}

/-- The restricted pullback on characters is transposed to the restricted pushforward. -/
theorem restricts_pull (hL : T.Restricts m n L) (x : B.datum.XQ) :
    L.j.pull (n.pull.baseChange ℤ ℚ _ _ x) = m.pull.baseChange ℤ ℚ _ _ (T.j.pull x) := by
  apply DiagramIsogeny.pairing_injective M.datum
  refine LinearMap.ext fun y => ?_
  rw [L.j.transpose, face_pairing n, hL.1, ← T.j.transpose, face_pairing m]

/-- The two inclusions intertwine the torus Lie maps. -/
theorem lieMap_comp [CharZero K] (hL : T.Restricts m n L) (X : ToralPoint M.datum K) :
    (L.lieMap X).comp n.pull.toLinearMap = T.lieMap (X.comp m.pull.toLinearMap) := by
  obtain ⟨f, -, hf, -⟩ := clearedCharacterMaps T.j
  have hc : ((firstIndex T.j * secondIndex T.j : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (DiagramCartanProof.firstIndex_ne_zero _))
      (Nat.cast_ne_zero.mpr (DiagramCartanProof.secondIndex_ne_zero _))
  refine LinearMap.ext fun χ => ?_
  have hT : T.lieMap (X.comp m.pull.toLinearMap) ((firstIndex T.j * secondIndex T.j) • χ) =
      X (m.pull (f χ)) := by
    unfold LeviTriple.lieMap
    exact toralTransport_eval _ _ (by rw [map_nsmul, map_nsmul, hf])
  have hLm : L.lieMap X (n.pull ((firstIndex T.j * secondIndex T.j) • χ)) =
      X (m.pull (f χ)) := by
    unfold LeviTriple.lieMap
    refine toralTransport_eval _ _ ?_
    change L.j.pull (n.pull.baseChange ℤ ℚ _ _ (ratMap _ _)) = _
    rw [restricts_pull hL, map_nsmul, map_nsmul, ← hf]
    rfl
  rw [map_nsmul, map_nsmul, nsmul_eq_mul] at hLm
  rw [map_nsmul, nsmul_eq_mul] at hT
  change L.lieMap X (n.pull χ) = T.lieMap (X.comp m.pull.toLinearMap) χ
  exact mul_left_cancel₀ hc (hLm.trans hT.symm)

end Restricts

end TripleLeviProof

open TripleLeviProof in
/-- Standard Levi subgroups correspond under a nonstandard triple, the matching faces
carry restricted triples, and every restriction is compatible with the torus Lie maps and
with the stable class correspondence on the ambient regular locus. -/
theorem tripleLevi : TripleLeviStatement := by
  intro F K _ _ _ _ _ _ A B T
  refine ⟨standardRoots_iff T, ?_, ?_⟩
  · rintro S ⟨μ, hμ, rfl⟩
    obtain ⟨ν, hν, hS⟩ := (standardRoots_iff T _).mp ⟨μ, hμ, rfl⟩
    obtain ⟨M, ⟨m⟩⟩ := diagramStandardLevi A μ T.chamber₁ hμ.1 hμ.2
    obtain ⟨N, ⟨n⟩⟩ := diagramStandardLevi B ν T.chamber₂ hν.1 hν.2
    exact ⟨μ, ν, M, N, m, n, hμ, hν, m.image, n.image.trans hS.symm⟩
  · intro μ ν M N m n _ _ hmn
    refine ⟨⟨restrict T m n hmn, restrict_restricts T m n hmn⟩, fun L hL =>
      ⟨lieMap_comp hL, ?_⟩⟩
    rintro X hX Y hY Z ⟨X', -, hY', hZ'⟩
    refine ⟨X'.comp m.pull.toLinearMap, ?_, face_mapsTo m X' hY', ?_⟩
    · exact DiagramInnerClassProof.toralRegular_of_orbit
        (StableToralClassProof.orbit_eq_of_mem A.pin (face_mapsTo m X hY)
          (face_mapsTo m X' hY')) hX
    · rw [← lieMap_comp hL]
      exact face_mapsTo n _ hZ'

end Langlands.Endoscopy.Nonstandard
