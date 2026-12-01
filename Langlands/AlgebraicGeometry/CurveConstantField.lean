import Langlands.MathlibBase
import WeilConjectures.AlgebraicGeometry.SteinFactorizationAffine
import WeilConjectures.AlgebraicGeometry.GlobalSectionsProper
import WeilConjectures.AlgebraicGeometry.Proper.ProperGeometricallyReducedGlobalSectionsSeparable
import WeilConjectures.AlgebraicGeometry.Cohomology.Defs
import WeilConjectures.PointCount

/-!
# The constant field of a proper smooth integral scheme

Let `Z` be an integral scheme, proper and smooth of relative dimension `n` over a field `k`. The
ring `κ = Γ(Z, 𝒪_Z)` is a finite separable field extension of `k`, and `Z` is proper, smooth of
relative dimension `n` and geometrically connected over `κ`, with `Γ(Z, 𝒪_Z) = κ`
(`exists_constantField`). This file also compares the invariants of `Z` over `k` and over a
finite extension `κ` of `k` through which the structure morphism factors: residue degrees
(`degreeOver_comp_specMap`) and dimensions of coherent cohomology (`finrankH_eq_finrank_mul`,
`eulerChar_eq_finrank_mul`) are multiplied by `[κ : k]`. Over a finite field `k`, the point
counts satisfy `N_n(Z/k) = [κ : k] N_{n/[κ:k]}(Z/κ)` when `[κ : k] ∣ n` and `N_n(Z/k) = 0`
otherwise (`pointCount_comp_specMap`), so that the zeta functions satisfy
`Z(Z/k, T) = Z(Z/κ, T^{[κ:k]})` (`zetaSeries_comp_specMap`), where `Z/k` is `Z` regarded over `k`
through the composite `Z → Spec κ → Spec k`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

section Smooth

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {Z : Scheme.{u}}

/-- **Smoothness over a finite separable extension.** Let `L/k` be a finite separable field
extension and `q : Z ⟶ Spec L` a morphism such that the composite `Z ⟶ Spec L ⟶ Spec k` is
smooth of relative dimension `n`. Then `q` is smooth of relative dimension `n`: `q` is the
graph `Z ⟶ Z ×_k L`, an open immersion since it is a section of the étale projection
`Z ×_k L ⟶ Z`, followed by the base change `Z ×_k L ⟶ Spec L` of `Z ⟶ Spec k`. -/
theorem smoothOfRelativeDimension_of_comp_specMap [FiniteDimensional k L]
    [Algebra.IsSeparable k L] (q : Z ⟶ Spec (.of L)) (n : ℕ)
    [SmoothOfRelativeDimension n (q ≫ Spec.map (CommRingCat.ofHom (algebraMap k L)))] :
    SmoothOfRelativeDimension n q := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap k L))
  have : Etale a := by
    dsimp [a]
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr Algebra.Etale.of_finite_of_isSeparable
  let γ : Z ⟶ pullback (q ≫ a) a := pullback.lift (𝟙 Z) q (by simp)
  have hγ : γ ≫ pullback.fst (q ≫ a) a = 𝟙 Z := pullback.lift_fst _ _ _
  have : Mono γ := mono_of_mono_fac hγ
  have : Etale (γ ≫ pullback.fst (q ≫ a) a) := by
    rw [hγ]
    infer_instance
  have : Etale γ := Etale.of_comp γ (pullback.fst (q ≫ a) a)
  have : IsOpenImmersion γ := IsOpenImmersion.of_flat_of_mono γ
  have hq : γ ≫ pullback.snd (q ≫ a) a = q := pullback.lift_snd _ _ _
  have h : SmoothOfRelativeDimension (0 + n) (γ ≫ pullback.snd (q ≫ a) a) := inferInstance
  rw [hq, zero_add] at h
  exact h

end Smooth

section ConstantField

/-- A finite extension that is separable in the sense of `Algebra.IsSeparableExtension` (every
finitely generated subextension is separably generated) is separable algebraic. -/
theorem isSeparable_of_isSeparableExtension {k L : Type u} [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] (h : Algebra.IsSeparableExtension k L) : Algebra.IsSeparable k L := by
  have := h ⊤ (IntermediateField.fg_top k L)
  have : Algebra.IsSeparable k (⊤ : IntermediateField k L) :=
    (Algebra.isSeparable_iff_isSeparablyGenerated_and_isAlgebraic k _).mpr ⟨this, inferInstance⟩
  exact AlgEquiv.Algebra.isSeparable
    (IntermediateField.topEquiv : (⊤ : IntermediateField k L) ≃ₐ[k] L)

/-- **The constant field** of a proper smooth integral scheme. Let `Z` be an integral scheme
and `g : Z ⟶ Spec k` proper and smooth of relative dimension `n`. Then `κ = Γ(Z, 𝒪_Z)` is a
finite separable field extension of `k`, and the canonical morphism `q : Z ⟶ Spec κ`, through
which `g` factors, is proper, smooth of relative dimension `n` and geometrically connected, and
`κ → Γ(Z, 𝒪_Z)` is bijective. -/
theorem exists_constantField (k : Type u) [Field k] (Z : Scheme.{u}) [IsIntegral Z]
    (g : Z ⟶ Spec (.of k)) [IsProper g] (n : ℕ) [SmoothOfRelativeDimension n g] :
    ∃ (κ : Type u) (_ : Field κ) (_ : Algebra k κ) (q : Z ⟶ Spec (.of κ)),
      FiniteDimensional k κ ∧ Algebra.IsSeparable k κ ∧
      q ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ)) = g ∧
      IsProper q ∧ SmoothOfRelativeDimension n q ∧ GeometricallyConnected q ∧
      Function.Bijective ((Scheme.ΓSpecIso (.of κ)).inv ≫ q.appTop).hom := by
  let : Z.Over (Spec (.of k)) := ⟨g⟩
  have hg : Z ↘ Spec (.of k) = g := rfl
  have : IsProper (Z ↘ Spec (.of k)) := by rw [hg]; infer_instance
  have : Smooth g := SmoothOfRelativeDimension.smooth n g
  have : GeometricallyReduced (Z ↘ Spec (.of k)) := by
    rw [hg]; exact Smooth.geometricallyReduced g
  have hA : IsField Γ(Z, ⊤) := Scheme.isField_globalSections_of_universallyClosed (k := k)
  let κ := Γ(Z, ⊤)
  let : Field κ := hA.toField
  let : Algebra k κ := (Scheme.globalSectionsRingHom k (X := Z)).toAlgebra
  have : Module.Finite k κ := Scheme.finite_globalSectionsRingHom_of_isProper
  have hsep : Algebra.IsSeparable k κ := isSeparable_of_isSeparableExtension
    (proper_geometricallyReduced_globalSections_isSeparable k Z hA)
  let q : Z ⟶ Spec (.of κ) := Z.toSpecΓ
  have hqg : q ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ)) = g := by
    change Z.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop) = g
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]
    simp
  have hS := g.steinFactorization_affine
  have : IsProper q := hS.2.1
  have : GeometricallyConnected q := hS.2.2.1
  have : SmoothOfRelativeDimension n (q ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ))) := by
    rw [hqg]; infer_instance
  have : SmoothOfRelativeDimension n q := smoothOfRelativeDimension_of_comp_specMap (k := k) q n
  refine ⟨κ, inferInstance, inferInstance, q, inferInstance, hsep, hqg, inferInstance,
    inferInstance, inferInstance, ?_⟩
  change Function.Bijective ((Scheme.ΓSpecIso Γ(Z, ⊤)).inv ≫ Z.toSpecΓ.appTop).hom
  rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
  exact Function.bijective_id

end ConstantField

section Tower

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] {Z : Scheme.{u}}

/-- The embedding of `k` into the residue field of a point `z`, for `Z` over `k` through
`q : Z ⟶ Spec κ`, is the embedding of `κ` composed with `k → κ`. -/
theorem residueFieldAlgebraMap_comp_specMap (q : Z ⟶ Spec (.of κ)) (z : Z) :
    (q ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ))).residueFieldAlgebraMap z =
      (q.residueFieldAlgebraMap z).comp (algebraMap k κ) := by
  have h := Scheme.Hom.specMap_residueFieldAlgebraMap
    (q ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ))) z
  have h' := Scheme.Hom.specMap_residueFieldAlgebraMap q z
  have e : Spec.map (CommRingCat.ofHom ((q.residueFieldAlgebraMap z).comp (algebraMap k κ))) =
      Spec.map (CommRingCat.ofHom
        ((q ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ))).residueFieldAlgebraMap z)) := by
    rw [h, CommRingCat.ofHom_comp, Spec.map_comp, h', Category.assoc]
  have := Spec.map_injective e
  exact (congrArg CommRingCat.Hom.hom this).symm

/-- **Residue degrees in a tower.** For `Z` over `k` through `q : Z ⟶ Spec κ` and a point `z`,
`[κ(z) : k] = [κ : k] [κ(z) : κ]`. -/
theorem degreeOver_comp_specMap (q : Z ⟶ Spec (.of κ)) (z : Z) :
    (q ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ))).degreeOver z =
      Module.finrank k κ * q.degreeOver z := by
  let : Algebra κ (Z.residueField z) := (q.residueFieldAlgebraMap z).toAlgebra
  let : Algebra k (Z.residueField z) :=
    ((q ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ))).residueFieldAlgebraMap z).toAlgebra
  have : IsScalarTower k κ (Z.residueField z) := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change (q ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ))).residueFieldAlgebraMap z c = _
    rw [residueFieldAlgebraMap_comp_specMap]
    rfl
  exact (Module.finrank_mul_finrank k κ (Z.residueField z)).symm

variable [Z.Over (Spec (.of k))] [Z.Over (Spec (.of κ))]

/-- For `Z` over `k` through `Z ⟶ Spec κ`, the map `k → Γ(Z, 𝒪_Z)` is `k → κ → Γ(Z, 𝒪_Z)`. -/
theorem globalSectionsRingHom_eq_comp
    (h : (Z ↘ Spec (.of κ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ)) = Z ↘ Spec (.of k)) :
    Scheme.globalSectionsRingHom k (X := Z) =
      (Scheme.globalSectionsRingHom κ (X := Z)).comp (algebraMap k κ) := by
  simp only [Scheme.globalSectionsRingHom, ← h, Scheme.Hom.comp_appTop]
  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  rfl

/-- The cohomology of a sheaf of modules on `Z` is a `k`-`κ` scalar tower. -/
theorem isScalarTower_H
    (h : (Z ↘ Spec (.of κ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ)) = Z ↘ Spec (.of k))
    (M : Z.Modules) (n : ℕ) : IsScalarTower k κ (M.H n) := by
  refine ⟨fun c d x ↦ ?_⟩
  rw [Scheme.Modules.smul_H_eq_globalSectionsRingHom_smul k,
    Scheme.Modules.smul_H_eq_globalSectionsRingHom_smul κ,
    Scheme.Modules.smul_H_eq_globalSectionsRingHom_smul κ, Algebra.smul_def, map_mul, mul_smul,
    globalSectionsRingHom_eq_comp h, RingHom.comp_apply]

/-- **Dimensions of coherent cohomology in a tower.** For `Z` over `k` through `Z ⟶ Spec κ`,
`dim_k H^n(Z, M) = [κ : k] dim_κ H^n(Z, M)`. -/
theorem finrankH_eq_finrank_mul
    (h : (Z ↘ Spec (.of κ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ)) = Z ↘ Spec (.of k))
    (M : Z.Modules) (n : ℕ) :
    M.finrankH k n = Module.finrank k κ * M.finrankH κ n := by
  have := isScalarTower_H h M n
  exact (Module.finrank_mul_finrank k κ (M.H n)).symm

/-- **Euler characteristics in a tower.** For `Z` over `k` through `Z ⟶ Spec κ`,
`χ_k(Z, M) = [κ : k] χ_κ(Z, M)`. -/
theorem eulerChar_eq_finrank_mul
    (h : (Z ↘ Spec (.of κ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ)) = Z ↘ Spec (.of k))
    (M : Z.Modules) :
    M.eulerChar k = Module.finrank k κ * M.eulerChar κ := by
  have he : (fun q : ℕ ↦ (-1 : ℤ) ^ q * (M.finrankH k q : ℤ)) =
      fun q ↦ (Module.finrank k κ : ℤ) * ((-1) ^ q * (M.finrankH κ q : ℤ)) := by
    funext q
    rw [finrankH_eq_finrank_mul h]
    push_cast
    ring
  unfold Scheme.Modules.eulerChar
  rw [he]
  exact (mul_finsum _ _).symm

end Tower

section PointCount

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] {Z : Scheme.{u}}

/-- For a finite field extension `κ/k`, the morphism `Spec κ ⟶ Spec k` is finite. -/
theorem isFinite_specMap_algebraMap [Module.Finite k κ] :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k κ))) := by
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

/-- **Point counts in a tower.** Let `k` be a finite field, `κ/k` a finite extension of degree
`d` and `Z` of finite type over `κ` through `q : Z ⟶ Spec κ`. For `n ≠ 0`, the number of points
of `Z` over the degree `n` extension of `k` is `N_n(Z/k) = d N_{n/d}(Z/κ)` if `d ∣ n`, and `0`
otherwise. -/
theorem pointCount_comp_specMap [Finite k] [FiniteDimensional k κ] (q : Z ⟶ Spec (.of κ))
    [QuasiCompact q] [LocallyOfFiniteType q] {n : ℕ} (hn : n ≠ 0) :
    (q ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ))).pointCount n =
      if Module.finrank k κ ∣ n then
        Module.finrank k κ * q.pointCount (n / Module.finrank k κ) else 0 := by
  have := isFinite_specMap_algebraMap (k := k) (κ := κ)
  have : Finite κ := Module.finite_of_finite k
  have hd0 : 0 < Module.finrank k κ := Module.finrank_pos
  let T : Finset Z.finitePoints :=
    ((q ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ))).finite_setOf_degreeOver_le n).toFinset
  have hT : ∀ x : Z.finitePoints,
      (q ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ))).degreeOver x.1 ∣ n → x ∈ T :=
    fun x hx ↦ by
      simp only [T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hx
  rw [Scheme.Hom.pointCount_eq_sum _ hn hT]
  simp only [degreeOver_comp_specMap]
  split_ifs with hdn
  · obtain ⟨m, rfl⟩ := hdn
    have hm : m ≠ 0 := by rintro rfl; simp at hn
    have hT' : ∀ x : Z.finitePoints, q.degreeOver x.1 ∣ m → x ∈ T := fun x hx ↦ hT x (by
      rw [degreeOver_comp_specMap]
      exact Nat.mul_dvd_mul_left _ hx)
    rw [Nat.mul_div_cancel_left m hd0, q.pointCount_eq_sum hm hT', Finset.mul_sum]
    refine Finset.sum_congr (Finset.filter_congr fun x _ ↦ ?_) fun _ _ ↦ rfl
    exact Nat.mul_dvd_mul_iff_left hd0
  · refine Finset.sum_eq_zero fun x hx ↦ ?_
    exact absurd (dvd_trans (Dvd.intro _ rfl) (Finset.mem_filter.mp hx).2) hdn

/-- **Zeta functions in a tower.** Let `k` be a finite field, `κ/k` a finite extension of degree
`d` and `Z` of finite type over `κ` through `q : Z ⟶ Spec κ`. Then `Z(Z/k, T) = Z(Z/κ, T^d)`,
where `Z/k` is `Z` over `k` through the composite `q ≫ Spec.map (k → κ)`. -/
theorem zetaSeries_comp_specMap [Finite k] [FiniteDimensional k κ] (q : Z ⟶ Spec (.of κ))
    [QuasiCompact q] [LocallyOfFiniteType q] :
    (q ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ))).zetaSeries =
      PowerSeries.expand (Module.finrank k κ) Module.finrank_pos.ne' q.zetaSeries := by
  have hd0 : 0 < Module.finrank k κ := Module.finrank_pos
  have hA : PowerSeries.expand (Module.finrank k κ) hd0.ne'
      (PowerSeries.mk fun n ↦ if n = 0 then 0 else (q.pointCount n : ℚ) / n) =
      PowerSeries.mk fun n ↦ if n = 0 then 0 else
        ((q ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ))).pointCount n : ℚ) / n := by
    ext n
    rw [PowerSeries.coeff_expand, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [hn, ↓reduceIte]
    rw [pointCount_comp_specMap q hn]
    split_ifs with hdn hm
    · obtain ⟨m, rfl⟩ := hdn
      rw [Nat.mul_div_cancel_left m hd0] at hm
      simp [hm] at hn
    · obtain ⟨m, rfl⟩ := hdn
      rw [Nat.mul_div_cancel_left m hd0]
      have hm' : (m : ℚ) ≠ 0 := by
        rw [Nat.mul_div_cancel_left m hd0] at hm
        exact_mod_cast hm
      have hd' : (Module.finrank k κ : ℚ) ≠ 0 := by exact_mod_cast hd0.ne'
      push_cast
      field_simp
    · simp
  unfold Scheme.Hom.zetaSeries
  have hs : PowerSeries.HasSubst
      (PowerSeries.mk fun n ↦ if n = 0 then 0 else (q.pointCount n : ℚ) / n) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have h := PowerSeries.expand_subst (Module.finrank k κ) hd0.ne' hs (PowerSeries.exp ℚ)
  exact (congrArg (fun f ↦ PowerSeries.subst f (PowerSeries.exp ℚ)) hA.symm).trans h.symm

end PointCount

end Langlands.AlgebraicGeometry
