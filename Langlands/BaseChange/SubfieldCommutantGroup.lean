import Langlands.BaseChange.RegularMatrixCentralizerAlgebraProof
import Langlands.BushnellKutzko.SubfieldIntegers
import Langlands.TraceFormula.TwistedOrbital

/-! # The group of `E`-linear elements of `GL_n(F)`

Let `E/F` be a field extension acting `F`-linearly on `F^n`. The `E`-linear elements of
`GL_n(F)` form the subgroup `subfieldCommutant F E n`, the centralizer of the image of `E^×`.
It is closed when `F` is a Hausdorff topological field, it contains the centralizer of each of
its elements with separable characteristic polynomial, and it is isomorphic to the group of
`E`-linear automorphisms of `F^n`. For `E/F` finite and `n' = dim_E F^n`, `[E : F] n' = n` and
an `E`-basis of `F^n` identifies it with `GL_{n'}(E)`, the determinant of `GL_n(F)` becoming
`N_{E/F} ∘ det_E`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open Langlands.BushnellKutzko Langlands.TraceFormula

universe u v

namespace SubfieldCommutantGroup

section Commutant

variable (F : Type u) [Field F] (E : Type v) [Field E] [Algebra F E] (n : ℕ)
  [Module E (Fin n → F)] [IsScalarTower F E (Fin n → F)]

/-- The `E`-linear elements of `GL_n(F)`: the centralizer of the image of `E^×`. -/
def subfieldCommutant : Subgroup (GL (Fin n) F) :=
  Subgroup.centralizer (Set.range fun x : Eˣ =>
    Matrix.GeneralLinearGroup.toLin.symm (subfieldUnits F E (Fin n → F) x))

variable {F E n}

theorem mem_subfieldCommutant_iff (g : GL (Fin n) F) :
    g ∈ subfieldCommutant F E n ↔
      ∀ x : Eˣ, Commute (subfieldUnits F E (Fin n → F) x) (Matrix.GeneralLinearGroup.toLin g) := by
  rw [subfieldCommutant, Subgroup.mem_centralizer_iff]
  constructor
  · intro h x
    have hx := congrArg Matrix.GeneralLinearGroup.toLin (h _ ⟨x, rfl⟩)
    simp only [map_mul, MulEquiv.apply_symm_apply] at hx
    exact hx
  · rintro h _ ⟨x, rfl⟩
    apply Matrix.GeneralLinearGroup.toLin.injective
    simpa only [map_mul, MulEquiv.apply_symm_apply] using (h x).eq

/-- An `E`-linear automorphism of `F^n`, read in `GL_n(F)`, lies in `subfieldCommutant`. -/
theorem ofLinearEquiv_mem_subfieldCommutant (g' : (Fin n → F) ≃ₗ[E] (Fin n → F)) :
    Matrix.GeneralLinearGroup.toLin.symm
        (LinearMap.GeneralLinearGroup.ofLinearEquiv (g'.restrictScalars F)) ∈
      subfieldCommutant F E n := by
  rw [mem_subfieldCommutant_iff, MulEquiv.apply_symm_apply]
  intro x
  apply Units.ext
  apply LinearMap.ext
  intro v
  change (x : E) • g' v = g' ((x : E) • v)
  rw [map_smul]

/-- `subfieldCommutant` is closed. -/
theorem isClosed_subfieldCommutant [TopologicalSpace F] [IsTopologicalRing F] [T2Space F] :
    IsClosed (subfieldCommutant F E n : Set (GL (Fin n) F)) := by
  exact Set.isClosed_centralizer (M := GL (Fin n) F) _

/-- If `γ ∈ GL_n(F)` is `E`-linear and regular semisimple (separable characteristic polynomial),
then its centralizer in `GL_n(F)` consists of `E`-linear elements. -/
theorem mem_subfieldCommutant_of_mem_twistedCentralizer {γ : GL (Fin n) F}
    (hγE : γ ∈ subfieldCommutant F E n)
    (hγ : (γ : Matrix (Fin n) (Fin n) F).charpoly.Separable)
    {c : GL (Fin n) F} (hc : c ∈ twistedCentralizer (MonoidHom.id (GL (Fin n) F)) γ) :
    c ∈ subfieldCommutant F E n := by
  rw [mem_twistedCentralizer] at hc
  simp only [MonoidHom.id_apply] at hc
  have hcγ : Commute (c : Matrix (Fin n) (Fin n) F) (γ : Matrix (Fin n) (Fin n) F) := by
    have h : c * γ = γ * c := by
      calc c * γ = c * (c⁻¹ * γ * c) := by rw [hc]
        _ = γ * c := by group
    exact congrArg Units.val h
  rw [subfieldCommutant, Subgroup.mem_centralizer_iff]
  rintro y ⟨x, rfl⟩
  have hyγ : Commute
      ((Matrix.GeneralLinearGroup.toLin.symm (subfieldUnits F E (Fin n → F) x) : GL (Fin n) F) :
        Matrix (Fin n) (Fin n) F) (γ : Matrix (Fin n) (Fin n) F) := by
    rw [subfieldCommutant, Subgroup.mem_centralizer_iff] at hγE
    exact congrArg Units.val (hγE _ ⟨x, rfl⟩)
  obtain ⟨_, _, _, hrange⟩ := regularMatrixCentralizerAlgebra F n (γ : Matrix (Fin n) (Fin n) F) hγ
  obtain ⟨P, hP⟩ := (hrange _).2 hyγ
  obtain ⟨Q, hQ⟩ := (hrange _).2 hcγ
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, ← hP, ← hQ]
  exact ((Commute.all P Q).map _).eq

end Commutant

section Linear

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] {n : ℕ}
  [Module E (Fin n → F)] [IsScalarTower F E (Fin n → F)]

/-- An element of `subfieldCommutant F E n`, as an `E`-linear endomorphism of `F^n`. -/
def subfieldLinearMap (g : subfieldCommutant F E n) : (Fin n → F) →ₗ[E] (Fin n → F) where
  toFun v := ((Matrix.GeneralLinearGroup.toLin (g : GL (Fin n) F) :
    LinearMap.GeneralLinearGroup F (Fin n → F)) : (Fin n → F) →ₗ[F] (Fin n → F)) v
  map_add' v w := map_add _ v w
  map_smul' x v := by
    by_cases hx : x = 0
    · subst hx
      simp
    · have h := congrArg
        (fun u : (Module.End F (Fin n → F))ˣ => (u : Module.End F (Fin n → F)) v)
        (((mem_subfieldCommutant_iff (g : GL (Fin n) F)).1 g.2 (Units.mk0 x hx)).eq)
      exact h.symm

theorem subfieldLinearMap_apply (g : subfieldCommutant F E n) (v : Fin n → F) :
    subfieldLinearMap g v = ((g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).mulVec v :=
  rfl

theorem restrictScalars_subfieldLinearMap (g : subfieldCommutant F E n) :
    (subfieldLinearMap g).restrictScalars F =
      Matrix.toLin' ((g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) :=
  LinearMap.ext fun _ => rfl

theorem subfieldLinearMap_one : subfieldLinearMap (1 : subfieldCommutant F E n) = 1 :=
  LinearMap.ext fun v => by
    rw [subfieldLinearMap_apply]
    simp

theorem subfieldLinearMap_mul (g h : subfieldCommutant F E n) :
    subfieldLinearMap (g * h) = subfieldLinearMap g * subfieldLinearMap h :=
  LinearMap.ext fun v => by
    rw [Module.End.mul_apply, subfieldLinearMap_apply, subfieldLinearMap_apply,
      subfieldLinearMap_apply, Matrix.mulVec_mulVec]
    rfl

/-- `subfieldCommutant F E n` is the group of `E`-linear automorphisms of `F^n`. -/
def subfieldCommutantEquiv :
    subfieldCommutant F E n ≃* LinearMap.GeneralLinearGroup E (Fin n → F) where
  toFun g := ⟨subfieldLinearMap g, subfieldLinearMap g⁻¹,
    by rw [← subfieldLinearMap_mul, mul_inv_cancel, subfieldLinearMap_one],
    by rw [← subfieldLinearMap_mul, inv_mul_cancel, subfieldLinearMap_one]⟩
  invFun u := ⟨Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv
      ((LinearMap.GeneralLinearGroup.toLinearEquiv u).restrictScalars F)),
    ofLinearEquiv_mem_subfieldCommutant _⟩
  left_inv g := by
    apply Subtype.ext
    apply Matrix.GeneralLinearGroup.toLin.injective
    rw [MulEquiv.apply_symm_apply]
    apply Units.ext
    apply LinearMap.ext
    intro v
    rfl
  right_inv u := by
    apply Units.ext
    apply LinearMap.ext
    intro v
    change ((Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.toLin.symm
      (LinearMap.GeneralLinearGroup.ofLinearEquiv
        ((LinearMap.GeneralLinearGroup.toLinearEquiv u).restrictScalars F))) :
      LinearMap.GeneralLinearGroup F (Fin n → F)) : (Fin n → F) →ₗ[F] (Fin n → F)) v =
        (u : (Fin n → F) →ₗ[E] (Fin n → F)) v
    rw [MulEquiv.apply_symm_apply]
    rfl
  map_mul' g h := Units.ext (subfieldLinearMap_mul g h)

theorem coe_subfieldCommutantEquiv (g : subfieldCommutant F E n) :
    ((subfieldCommutantEquiv g : LinearMap.GeneralLinearGroup E (Fin n → F)) :
      (Fin n → F) →ₗ[E] (Fin n → F)) = subfieldLinearMap g :=
  rfl

/-- The `F`-determinant of an `E`-linear element of `GL_n(F)` is the norm of its
`E`-determinant. -/
theorem det_eq_norm_det_subfieldLinearMap (g : subfieldCommutant F E n) :
    ((g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det =
      Algebra.norm F (LinearMap.det (subfieldLinearMap g)) := by
  rw [← LinearMap.det_restrictScalars, restrictScalars_subfieldLinearMap, LinearMap.det_toLin']

/-- The determinant of `GL_n(F)` restricted to `subfieldCommutant F E n` is `N_{E/F}` composed
with the `E`-determinant. -/
theorem det_subtype_eq_map_norm (g : subfieldCommutant F E n) :
    Matrix.GeneralLinearGroup.det (g : GL (Fin n) F) =
      Units.map (Algebra.norm F : E →* F)
        (Units.map (LinearMap.det : ((Fin n → F) →ₗ[E] (Fin n → F)) →* E)
          (subfieldCommutantEquiv g)) := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, Units.coe_map, Units.coe_map]
  exact det_eq_norm_det_subfieldLinearMap g

/-- A character `κ ∘ det` of `GL_n(F)`, restricted to `subfieldCommutant F E n`, is
`(κ ∘ N_{E/F}) ∘ det_E`. -/
theorem character_det_comp_subtype {M : Type*} [Monoid M] (κ : Fˣ →* M) :
    (κ.comp Matrix.GeneralLinearGroup.det).comp (subfieldCommutant F E n).subtype =
      ((κ.comp (Units.map (Algebra.norm F : E →* F))).comp
        (Units.map (LinearMap.det : ((Fin n → F) →ₗ[E] (Fin n → F)) →* E))).comp
        (subfieldCommutantEquiv : subfieldCommutant F E n ≃* _).toMonoidHom :=
  MonoidHom.ext fun g => by
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom]
    rw [det_subtype_eq_map_norm]

/-- `[E : F] · dim_E F^n = n`. -/
theorem finrank_mul_finrank_subfield :
    Module.finrank F E * Module.finrank E (Fin n → F) = n := by
  rw [Module.finrank_mul_finrank, Module.finrank_fin_fun]

/-- With `n' = dim_E F^n`, an `E`-basis of `F^n` identifies `subfieldCommutant F E n` with
`GL_{n'}(E)`, and the `F`-determinant with the norm of the `E`-determinant. -/
theorem exists_mulEquiv_generalLinear [FiniteDimensional F E] :
    ∃ θ : subfieldCommutant F E n ≃* GL (Fin (Module.finrank E (Fin n → F))) E,
      ∀ g : subfieldCommutant F E n, Matrix.GeneralLinearGroup.det (g : GL (Fin n) F) =
        Units.map (Algebra.norm F : E →* F) (Matrix.GeneralLinearGroup.det (θ g)) := by
  have : Module.Finite E (Fin n → F) := Module.Finite.of_restrictScalars_finite F E _
  let b := Module.finBasis E (Fin n → F)
  refine ⟨subfieldCommutantEquiv.trans (Matrix.GeneralLinearGroup.toLin' b).symm, fun g => ?_⟩
  rw [det_subtype_eq_map_norm]
  congr 1
  apply Units.ext
  rw [Units.coe_map, MulEquiv.trans_apply, Matrix.GeneralLinearGroup.val_det_apply]
  generalize subfieldCommutantEquiv g = u
  obtain ⟨M, rfl⟩ := (Matrix.GeneralLinearGroup.toLin' b).surjective u
  rw [MulEquiv.symm_apply_apply]
  change LinearMap.det (b.equivFun.symm.toLinearMap ∘ₗ
    Matrix.toLin' (M : Matrix _ _ E) ∘ₗ b.equivFun.symm.symm.toLinearMap) = _
  rw [LinearMap.det_conj, LinearMap.det_toLin']

end Linear

end SubfieldCommutantGroup

section Summary

open SubfieldCommutantGroup

/-- The group `G'` of `E`-linear elements of `GL_n(F)`, for a field extension `E/F` acting
`F`-linearly on `F^n`.

1. If `F` is a Hausdorff topological field, `G'` is closed in `GL_n(F)`, and the centralizer in
   `GL_n(F)` of an element of `G'` with separable characteristic polynomial lies in `G'`.
2. If `E/F` is finite and `n' = dim_E F^n`, then `[E : F] n' = n`, and there is a group
   isomorphism `θ : G' ≃* GL_{n'}(E)` with `det_F g = N_{E/F}(det_E(θ g))` for every `g ∈ G'`. -/
def SubfieldCommutantGroupStatement : Prop :=
  (∀ (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
      (E : Type v) [Field E] [Algebra F E] (n : ℕ) [Module E (Fin n → F)]
      [IsScalarTower F E (Fin n → F)],
      IsClosed (subfieldCommutant F E n : Set (GL (Fin n) F)) ∧
      ∀ γ ∈ subfieldCommutant F E n, (γ : Matrix (Fin n) (Fin n) F).charpoly.Separable →
        ∀ c ∈ twistedCentralizer (MonoidHom.id (GL (Fin n) F)) γ, c ∈ subfieldCommutant F E n) ∧
  (∀ (F : Type u) [Field F] (E : Type v) [Field E] [Algebra F E] [FiniteDimensional F E] (n : ℕ)
      [Module E (Fin n → F)] [IsScalarTower F E (Fin n → F)],
      Module.finrank F E * Module.finrank E (Fin n → F) = n ∧
      ∃ θ : subfieldCommutant F E n ≃* GL (Fin (Module.finrank E (Fin n → F))) E,
        ∀ g : subfieldCommutant F E n, Matrix.GeneralLinearGroup.det (g : GL (Fin n) F) =
          Units.map (Algebra.norm F : E →* F) (Matrix.GeneralLinearGroup.det (θ g)))

theorem subfieldCommutantGroup : SubfieldCommutantGroupStatement.{u, v} := by
  refine ⟨?_, ?_⟩
  · intro F _ _ _ _ E _ _ n _ _
    exact ⟨isClosed_subfieldCommutant, fun γ hγE hγ c hc =>
      mem_subfieldCommutant_of_mem_twistedCentralizer hγE hγ hc⟩
  · intro F _ E _ _ _ n _ _
    exact ⟨finrank_mul_finrank_subfield, exists_mulEquiv_generalLinear⟩

end Summary

end Langlands.BaseChange
