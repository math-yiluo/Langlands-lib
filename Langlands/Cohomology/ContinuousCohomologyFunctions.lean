import Langlands.Cohomology.Profinite.Comparison.Continuous
import Langlands.Cohomology.HomogeneousCochainFunctions
import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Continuous cohomology through homogeneous cochain functions

For a locally compact topological group `G`, the terms `C(G, C(G, … C(G, X)))` of Mathlib's
standard resolution of a topological representation `X` are uncurried to `C(G^m, X)` (local
compactness is what the uncurrying `Homeomorph.curry` needs). Under
this identification the invariants are the equivariant functions and the differential is the
deletion differential `Langlands.HomogeneousCochain.d`. The coefficient ring, the group and the
representation may lie in different universes, the representation in a universe at least that of
the group, as in Mathlib's `continuousCohomology`.
-/

universe u v w

namespace Langlands.HomogeneousCochain

export Langlands.ProfiniteCohomology (finConsHomeomorph)

open CategoryTheory TopRep ContRepresentation

section Cons

variable {G : Type v} [TopologicalSpace G]

end Cons

variable {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- The uncurrying `resolutionX X m ≃ₜ C(G^m, X)` of the iterated continuous maps of the
standard resolution. -/
def nestedHomeomorph (X : TopRep.{max v w} k G) : (m : ℕ) → resolutionX X m ≃ₜ C(Fin m → G, X)
  | 0 => Homeomorph.continuousMapOfUnique
  | m + 1 => ((Homeomorph.refl G).arrowCongr (nestedHomeomorph X m)).trans
      (Homeomorph.curry.symm.trans ((finConsHomeomorph m).arrowCongr (Homeomorph.refl X)))

variable (X : TopRep.{max v w} k G)

@[simp]
theorem nestedHomeomorph_zero_apply (a : resolutionX X 0) (x : Fin 0 → G) :
    nestedHomeomorph X 0 a x = a :=
  rfl

theorem nestedHomeomorph_succ_apply (m : ℕ) (f : resolutionX X (m + 1))
    (x : Fin (m + 1) → G) :
    nestedHomeomorph X (m + 1) f x =
      nestedHomeomorph X m ((f : C(G, resolutionX X m)) (x 0)) (Fin.tail x) :=
  rfl

theorem nestedHomeomorph_add (m : ℕ) (a b : resolutionX X m) :
    nestedHomeomorph X m (a + b) = nestedHomeomorph X m a + nestedHomeomorph X m b := by
  induction m with
  | zero => ext x; rfl
  | succ m ih =>
    ext x
    change nestedHomeomorph X m (((a + b : resolutionX X (m + 1)) : C(G, resolutionX X m)) (x 0))
        (Fin.tail x) = nestedHomeomorph X m ((a : C(G, resolutionX X m)) (x 0)) (Fin.tail x) +
          nestedHomeomorph X m ((b : C(G, resolutionX X m)) (x 0)) (Fin.tail x)
    rw [ContinuousMap.add_apply, ih]
    rfl

theorem nestedHomeomorph_smul (m : ℕ) (r : k) (a : resolutionX X m) :
    nestedHomeomorph X m (r • a) = r • nestedHomeomorph X m a := by
  induction m with
  | zero => ext x; rfl
  | succ m ih =>
    ext x
    change nestedHomeomorph X m (((r • a : resolutionX X (m + 1)) : C(G, resolutionX X m)) (x 0))
        (Fin.tail x) = r • nestedHomeomorph X m ((a : C(G, resolutionX X m)) (x 0)) (Fin.tail x)
    rw [ContinuousMap.smul_apply, ih]
    rfl

/-- `nestedHomeomorph` as a linear equivalence. -/
def nestedLinearEquiv (m : ℕ) : resolutionX X m ≃ₗ[k] C(Fin m → G, X) where
  toFun := nestedHomeomorph X m
  invFun := (nestedHomeomorph X m).symm
  map_add' := nestedHomeomorph_add X m
  map_smul' := nestedHomeomorph_smul X m
  left_inv := (nestedHomeomorph X m).symm_apply_apply
  right_inv := (nestedHomeomorph X m).apply_symm_apply

@[simp]
theorem nestedLinearEquiv_apply (m : ℕ) (a : resolutionX X m) :
    nestedLinearEquiv X m a = nestedHomeomorph X m a :=
  rfl

theorem nestedHomeomorph_ρ_apply (m : ℕ) (g : G) (a : resolutionX X m) (x : Fin m → G) :
    nestedHomeomorph X m ((resolutionX X m).ρ g a) x =
      X.ρ g (nestedHomeomorph X m a fun i => g⁻¹ * x i) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [nestedHomeomorph_succ_apply, nestedHomeomorph_succ_apply]
    exact ih _ _

theorem nestedHomeomorph_d_apply' (m : ℕ) (a : resolutionX X m) (x : Fin (m + 1) → G) :
    nestedHomeomorph X (m + 1) ((TopRep.d X m).hom a) x =
      ∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) •
        nestedHomeomorph X m a (fun j => x (i.succAbove j)) := by
  induction m with
  | zero =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    simp only [Fin.val_zero, pow_zero, one_smul]
    rfl
  | succ m ih =>
    have h1 : ((TopRep.d X (m + 1)).hom a : C(G, resolutionX X (m + 1))) (x 0) =
        a - (TopRep.d X m).hom ((a : C(G, resolutionX X m)) (x 0)) := by
      rw [hom_d_succ]
      rfl
    rw [nestedHomeomorph_succ_apply, h1,
      show nestedHomeomorph X (m + 1) (a - (TopRep.d X m).hom ((a : C(G, resolutionX X m)) (x 0))) =
        nestedHomeomorph X (m + 1) a -
          nestedHomeomorph X (m + 1) ((TopRep.d X m).hom ((a : C(G, resolutionX X m)) (x 0))) from
        map_sub (nestedLinearEquiv X (m + 1)) _ _,
      ContinuousMap.sub_apply, ih, Fin.sum_univ_succ (n := m + 1)]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero, Fin.val_succ, pow_succ,
      mul_neg_one, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [nestedHomeomorph_succ_apply X m a, Fin.succ_succAbove_zero]
    congr 1
    funext j
    simp only [Fin.tail, Fin.succ_succAbove_succ]

/-- Under `nestedHomeomorph`, the differential of the standard resolution is the deletion
differential. -/
theorem nestedHomeomorph_d (n : ℕ) (a : resolutionX X (n + 1)) :
    ⇑(nestedHomeomorph X (n + 2) ((TopRep.d X (n + 1)).hom a)) =
      d n ⇑(nestedHomeomorph X (n + 1) a) := by
  funext x
  rw [nestedHomeomorph_d_apply', d_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul k]
  push_cast
  rfl

/-- The action of `G` on `X`, as additive maps. -/
abbrev additiveAction (g : G) : X →+ X :=
  (X.ρ g : X →L[k] X).toLinearMap.toAddMonoidHom

theorem isEquivariant_nestedHomeomorph {m : ℕ} {a : resolutionX X m}
    (ha : a ∈ (resolutionX X m).ρ.invariants) :
    IsEquivariant (additiveAction X) ⇑(nestedHomeomorph X m a) := by
  intro g x
  have h := nestedHomeomorph_ρ_apply X m g a (fun i => g * x i)
  rw [(mem_invariants a).1 ha g] at h
  simpa using h

theorem nestedHomeomorph_symm_mem_invariants {m : ℕ} {F : C(Fin m → G, X)}
    (hF : IsEquivariant (additiveAction X) ⇑F) :
    (nestedHomeomorph X m).symm F ∈ (resolutionX X m).ρ.invariants := by
  refine (mem_invariants _).2 fun g => (nestedHomeomorph X m).injective ?_
  ext x
  rw [nestedHomeomorph_ρ_apply, Homeomorph.apply_symm_apply]
  have h := hF g fun i => g⁻¹ * x i
  simp only [mul_inv_cancel_left] at h
  exact h.symm

set_option allowUnsafeReducibility true in
attribute [local reducible] CategoryTheory.Functor.mapHomologicalComplex

/-- **Vanishing criterion.** If every continuous equivariant cocycle of degree `n + 1`, in
the homogeneous function model, is the differential of a continuous equivariant cochain, then
the continuous cohomology `H^(n+1)(G, X)` vanishes. -/
theorem subsingleton_continuousCohomology_succ (n : ℕ)
    (h : ∀ F : C(Fin (n + 2) → G, X), IsEquivariant (additiveAction X) ⇑F →
      d (n + 1) ⇑F = 0 →
      ∃ E : C(Fin (n + 1) → G, X), IsEquivariant (additiveAction X) ⇑E ∧ d n ⇑E = ⇑F) :
    Subsingleton (continuousCohomology (n + 1) X) := by
  have hex : (homogeneousCochains X).ExactAt (n + 1) := by
    rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
      ← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (TopModuleCat k) (ModuleCat k)),
      ShortComplex.moduleCat_exact_iff]
    intro σ hσ
    let s : (resolutionX X (n + 2)).ρ.invariants := σ
    have hs : (TopRep.d X (n + 2)).hom s.1 = 0 := by
      have h1 := congrArg Subtype.val hσ
      have h2 := homogeneousCochains.d_apply X (n + 1) σ
      exact h2 ▸ h1
    have hF : d (n + 1) ⇑(nestedHomeomorph X (n + 2) s.1) = 0 := by
      rw [← nestedHomeomorph_d, hs]
      funext x
      exact congrArg (fun f : C(Fin (n + 3) → G, X) => f x) (map_zero (nestedLinearEquiv X (n + 3)))
    obtain ⟨E, hE, hdE⟩ := h (nestedHomeomorph X (n + 2) s.1) (isEquivariant_nestedHomeomorph X s.2) hF
    refine ⟨⟨(nestedHomeomorph X (n + 1)).symm E, nestedHomeomorph_symm_mem_invariants X hE⟩, ?_⟩
    have h3 := homogeneousCochains.d_apply X n
      ⟨(nestedHomeomorph X (n + 1)).symm E, nestedHomeomorph_symm_mem_invariants X hE⟩
    refine Subtype.ext ?_
    refine Eq.trans (h3 : _) ?_
    apply (nestedHomeomorph X (n + 2)).injective
    ext x
    change nestedHomeomorph X (n + 2) ((TopRep.d X (n + 1)).hom
      ((nestedHomeomorph X (n + 1)).symm E)) x = nestedHomeomorph X (n + 2) s.1 x
    rw [nestedHomeomorph_d, Homeomorph.apply_symm_apply, hdE]
  have hz := (forget₂ (TopModuleCat k) (ModuleCat k)).map_isZero
    (((homogeneousCochains X).exactAt_iff_isZero_homology (n + 1)).1 hex)
  exact ModuleCat.subsingleton_of_isZero hz


theorem mem_ker_d_iff {n : ℕ} (σ : (homogeneousCochains X).X (n + 1)) :
    σ ∈ ((homogeneousCochains X).d (n + 1) (n + 2)).hom.ker ↔
      d (n + 1) ⇑(nestedHomeomorph X (n + 2) σ.1) = 0 := by
  rw [LinearMap.mem_ker, Subtype.ext_iff]
  change ((homogeneousCochains X).d (n + 1) (n + 1 + 1)).hom σ = (0 : (resolutionX X (n + 3))) ↔ _
  rw [homogeneousCochains.d_apply, ← nestedHomeomorph_d,
    ← (nestedLinearEquiv X (n + 3)).map_eq_zero_iff]
  exact ⟨fun h => by rw [nestedLinearEquiv_apply] at h; rw [h]; rfl,
    fun h => by rw [nestedLinearEquiv_apply]; exact DFunLike.coe_injective h⟩

section Trivial

variable {X}

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem eq_of_isEquivariant_trivial (hX : ∀ (g : G) (v : X), X.ρ g v = v) {m : ℕ}
    {F : (Fin m → G) → X} (hF : IsEquivariant (additiveAction X) F) (g : G) (x : Fin m → G) :
    F (fun i => g * x i) = F x := by
  rw [hF g x]
  exact hX g (F x)

theorem d_one_apply {Y M : Type*} [AddCommGroup M] (F : (Fin 2 → Y) → M) (x : Fin 3 → Y) :
    d 1 F x = F ![x 1, x 2] - F ![x 0, x 2] + F ![x 0, x 1] := by
  have e0 : (fun j => x (Fin.succAbove 0 j)) = ![x 1, x 2] := by
    funext j; fin_cases j <;> rfl
  have e1 : (fun j => x (Fin.succAbove 1 j)) = ![x 0, x 2] := by
    funext j; fin_cases j <;> rfl
  have e2 : (fun j => x (Fin.succAbove 2 j)) = ![x 0, x 1] := by
    funext j; fin_cases j <;> rfl
  rw [d_apply, Fin.sum_univ_three, e0, e1, e2]
  simp [sub_eq_add_neg]

theorem cocycle_two {Y M : Type*} [AddCommGroup M] {F : (Fin 2 → Y) → M} (hF : d 1 F = 0)
    (a b c : Y) : F ![b, c] - F ![a, c] + F ![a, b] = 0 := by
  have h := d_one_apply F ![a, b, c]
  rw [hF] at h
  exact h.symm

/-- For a representation with trivial action, the cochain differential `C⁰ → C¹` of the
homogeneous cochains vanishes: invariant cochains of degree `0` are constant. -/
theorem homogeneousCochains_d_zero_one (hX : ∀ (g : G) (v : X), X.ρ g v = v) :
    (homogeneousCochains X).d 0 1 = 0 := by
  ext σ : 2
  apply Subtype.ext
  change ((homogeneousCochains X).d 0 (0 + 1)).hom σ = (0 : resolutionX X 2)
  rw [homogeneousCochains.d_apply]
  apply (nestedHomeomorph X 2).injective
  ext x
  rw [nestedHomeomorph_d]
  have hc : ∀ y : Fin 1 → G, nestedHomeomorph X 1 σ.1 y = nestedHomeomorph X 1 σ.1 1 := by
    intro y
    have h := eq_of_isEquivariant_trivial hX (isEquivariant_nestedHomeomorph X σ.2) (y 0) 1
    rw [← h]
    congr 1
    funext i
    rw [Fin.fin_one_eq_zero i]
    simp
  rw [d_apply, Fin.sum_univ_two, hc, show (nestedHomeomorph X (0 + 1) σ.1)
    (fun j => x (Fin.succAbove 1 j)) = nestedHomeomorph X 1 σ.1 1 from hc _]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_zsmul]
  rw [add_neg_cancel]
  exact (congrArg (fun f : C(Fin 2 → G, X) => f x) (map_zero (nestedLinearEquiv X 2))).symm

/-- For a representation with trivial action, `H¹` is the kernel of the differential on
cochains of degree `1`. -/
noncomputable def oneIsoKer (hX : ∀ (g : G) (v : X), X.ρ g v = v) :
    continuousCohomology 1 X ≅ TopModuleCat.ker ((homogeneousCochains X).d 1 2) :=
  ((homogeneousCochains X).isoHomologyπ 0 1 (by simp) (homogeneousCochains_d_zero_one hX)).symm ≪≫
    Limits.KernelFork.mapIsoOfIsLimit ((homogeneousCochains X).cyclesIsKernel 1 2 (by simp))
      (TopModuleCat.isLimitKer _) (Iso.refl _)

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem vecCons_mul (g a b : G) : (fun i => g * (![a, b] : Fin 2 → G) i) = ![g * a, g * b] := by
  funext i; fin_cases i <;> rfl

/-- The character `g ↦ F (1, g)` of a homogeneous `1`-cocycle `F` with trivial coefficients. -/
noncomputable def kerCharacter (hX : ∀ (g : G) (v : X), X.ρ g v = v)
    (σ : ((homogeneousCochains X).d 1 2).hom.ker) : G →ₜ* Multiplicative X where
  toFun g := Multiplicative.ofAdd (nestedHomeomorph X 2 σ.1.1 ![1, g])
  map_one' := by
    have h := cocycle_two ((mem_ker_d_iff X σ.1).1 σ.2) 1 1 1
    rw [sub_self, zero_add] at h
    rw [h, ofAdd_zero]
  map_mul' g g' := by
    have h := cocycle_two ((mem_ker_d_iff X σ.1).1 σ.2) 1 g (g * g')
    have he := eq_of_isEquivariant_trivial hX (isEquivariant_nestedHomeomorph X σ.1.2) g ![1, g']
    rw [vecCons_mul, mul_one] at he
    rw [he] at h
    rw [← ofAdd_add]
    congr 1
    have h' : nestedHomeomorph X 2 σ.1.1 ![1, g'] - nestedHomeomorph X 2 σ.1.1 ![1, g * g'] +
        nestedHomeomorph X 2 σ.1.1 ![1, g] = 0 := h
    rw [← sub_eq_zero, ← neg_eq_zero, ← h']
    abel
  continuous_toFun := continuous_ofAdd.comp
    ((nestedHomeomorph X 2 σ.1.1).continuous.comp (by fun_prop))

variable (X) in
/-- The homogeneous cochain `(x₀, x₁) ↦ χ (x₀⁻¹ x₁)` of a continuous character `χ`. -/
def characterCochain (χ : G →ₜ* Multiplicative X) : C(Fin 2 → G, X) :=
  ⟨fun x => (χ ((x 0)⁻¹ * x 1)).toAdd, continuous_toAdd.comp
    (χ.continuous.comp (((continuous_apply 0).inv).mul (continuous_apply 1)))⟩

omit [LocallyCompactSpace G] in
theorem characterCochain_apply (χ : G →ₜ* Multiplicative X) (x : Fin 2 → G) :
    characterCochain X χ x = (χ ((x 0)⁻¹ * x 1)).toAdd :=
  rfl

omit [LocallyCompactSpace G] in
theorem isEquivariant_characterCochain (hX : ∀ (g : G) (v : X), X.ρ g v = v)
    (χ : G →ₜ* Multiplicative X) :
    IsEquivariant (additiveAction X) ⇑(characterCochain X χ) := by
  intro g x
  change (χ ((g * x 0)⁻¹ * (g * x 1))).toAdd = X.ρ g (χ ((x 0)⁻¹ * x 1)).toAdd
  rw [hX, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

omit [LocallyCompactSpace G] in
theorem d_characterCochain (χ : G →ₜ* Multiplicative X) : d 1 ⇑(characterCochain X χ) = 0 := by
  funext x
  rw [d_one_apply]
  simp only [characterCochain_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Pi.zero_apply]
  have h : (x 0)⁻¹ * x 2 = (x 0)⁻¹ * x 1 * ((x 1)⁻¹ * x 2) := by
    rw [mul_assoc, mul_inv_cancel_left]
  rw [h, map_mul χ ((x 0)⁻¹ * x 1) ((x 1)⁻¹ * x 2), toAdd_mul]
  abel

/-- The homogeneous `1`-cocycle of a continuous character, as an element of the kernel of the
differential. -/
noncomputable def kerOfCharacter (hX : ∀ (g : G) (v : X), X.ρ g v = v)
    (χ : G →ₜ* Multiplicative X) : ((homogeneousCochains X).d 1 2).hom.ker :=
  ⟨⟨(nestedHomeomorph X 2).symm (characterCochain X χ),
      nestedHomeomorph_symm_mem_invariants X (isEquivariant_characterCochain hX χ)⟩,
    (mem_ker_d_iff X _).2 (by
      change d 1 ⇑(nestedHomeomorph X 2 ((nestedHomeomorph X 2).symm (characterCochain X χ))) = 0
      rw [Homeomorph.apply_symm_apply]
      exact d_characterCochain χ)⟩

/-- For a representation with trivial action, the kernel of the differential on homogeneous
cochains of degree `1` is the group of continuous characters `G → X`. -/
noncomputable def kerAddEquiv (hX : ∀ (g : G) (v : X), X.ρ g v = v) :
    ((homogeneousCochains X).d 1 2).hom.ker ≃+ Additive (G →ₜ* Multiplicative X) where
  toFun σ := Additive.ofMul (kerCharacter hX σ)
  invFun χ := kerOfCharacter hX χ.toMul
  left_inv σ := by
    apply Subtype.ext
    apply Subtype.ext
    apply (nestedHomeomorph X 2).injective
    change nestedHomeomorph X 2 ((nestedHomeomorph X 2).symm _) = _
    rw [Homeomorph.apply_symm_apply]
    ext x
    change nestedHomeomorph X 2 σ.1.1 ![1, (x 0)⁻¹ * x 1] = nestedHomeomorph X 2 σ.1.1 x
    have he := eq_of_isEquivariant_trivial hX (isEquivariant_nestedHomeomorph X σ.1.2) (x 0)
      ![1, (x 0)⁻¹ * x 1]
    rw [vecCons_mul, mul_one, mul_inv_cancel_left] at he
    rw [← he]
    congr 1
    funext i
    fin_cases i <;> rfl
  right_inv χ := by
    apply Additive.toMul.injective
    ext g
    change Multiplicative.ofAdd (nestedHomeomorph X 2 ((nestedHomeomorph X 2).symm
      (characterCochain X χ.toMul)) ![1, g]) = χ.toMul g
    rw [Homeomorph.apply_symm_apply, characterCochain_apply]
    simp
  map_add' σ τ := by
    change Additive.ofMul _ = Additive.ofMul (kerCharacter hX σ * kerCharacter hX τ)
    congr 1

/-- **Degree one with trivial coefficients.** For a representation with trivial action, the
continuous cohomology `H¹(G, X)` is the group of continuous characters `G → X`. -/
noncomputable def oneAddEquivOfTrivial (hX : ∀ (g : G) (v : X), X.ρ g v = v) :
    continuousCohomology 1 X ≃+ Additive (G →ₜ* Multiplicative X) :=
  (oneIsoKer hX).toContinuousLinearEquiv.toLinearEquiv.toAddEquiv.trans (kerAddEquiv hX)

end Trivial

end Langlands.HomogeneousCochain
