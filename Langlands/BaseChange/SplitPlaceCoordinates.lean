import Langlands.BaseChange.CyclicGlobalizationPlaceComparison
import Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorTraceStatement

/-!
# Coordinates of a split place

Let `L/K` be an extension of number fields and `p` a finite place of `K`. An isomorphism
`e : K_p ⊗_K L ≃ K_p^l` of `K_p`-algebras matches the coordinates of `K_p^l` with the places of `L`
above `p` (`SplitPlaceCoordinatesStatement`, proved by `splitPlaceCoordinates`). Under this
matching, the tensor product of representations of the groups `GL_n(L_w)`, `w | p`, read on
`GL_n(K_p ⊗_K L)` through `finiteTensorMap p`, is isomorphic to a tensor product read through the
coordinates of `e` (`splitPlaceTensorEquiv`). See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.BaseChange

open Global Global.AdelicFunctoriality IsDedekindDomain
open scoped NumberField FiniteExtension TensorProduct BigOperators

section ProductOfFields

variable {A : Type*} [Field A] {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
  [DecidableEq J] {B : J → Type*} [∀ j, Field (B j)] [∀ j, Algebra A (B j)]

/-- An `A`-algebra isomorphism `A^ι ≃ ∏ⱼ Bⱼ` onto a finite product of fields matches the
coordinates: there is a bijection `c : ι ≃ J` with `g(x)_{c i} = x_i` in `B_{c i}`. -/
theorem exists_equiv_of_algEquiv_pi_fields (g : (ι → A) ≃ₐ[A] (∀ j, B j)) :
    ∃ c : ι ≃ J, ∀ (x : ι → A) (i : ι), g x (c i) = algebraMap A (B (c i)) (x i) := by
  classical
  let δ (i : ι) : ι → A := Pi.single i 1
  have hsum : (∑ i, δ i) = 1 := by
    funext i
    simp [δ, Finset.sum_apply, Pi.single_apply]
  have hid (i : ι) : δ i * δ i = δ i := by
    funext j
    by_cases h : j = i
    · subst j
      simp [δ]
    · simp [δ, Pi.single_eq_of_ne h]
  have hδx (i : ι) (x : ι → A) : δ i * x = δ i * algebraMap A (ι → A) (x i) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [δ, Pi.algebraMap_apply]
    · simp [δ, Pi.single_eq_of_ne h]
  -- For each `j`, some coordinate is not killed by the `j`-th component.
  have hex (j : J) : ∃ i, g (δ i) j ≠ 0 := by
    by_contra! h
    have he := congrArg (fun y => y j) (congrArg g hsum)
    simp only [map_sum, Finset.sum_apply, h, Finset.sum_const_zero, map_one, Pi.one_apply] at he
    exact zero_ne_one he
  choose t ht using hex
  have hone (j : J) : g (δ (t j)) j = 1 := by
    have h := congrArg (fun y => y j) (map_mul g (δ (t j)) (δ (t j)))
    simp only [hid, Pi.mul_apply] at h
    exact (mul_left_cancel₀ (ht j) (by rw [← h, mul_one])).symm
  have hform (j : J) (x : ι → A) : g x j = algebraMap A (B j) (x (t j)) := by
    have h := congrArg (fun y => y j) (congrArg g (hδx (t j) x))
    simp only [map_mul, Pi.mul_apply, hone, one_mul, AlgEquiv.commutes] at h
    rw [h]
    rfl
  have hinj : Function.Injective t := by
    intro j j' hjj'
    by_contra hne
    let x := g.symm (Pi.single j 1)
    have h1 : g x j = 1 := by simp [x]
    have h0 : g x j' = 0 := by simp [x, Pi.single_eq_of_ne' hne]
    rw [hform] at h1 h0
    rw [← hjj'] at h0
    have h1' : x (t j) = 1 := (algebraMap A (B j)).injective (by rw [h1, map_one])
    have h0' : x (t j) = 0 := (algebraMap A (B j')).injective (by rw [h0, map_zero])
    exact one_ne_zero (h1'.symm.trans h0')
  have hsurj : Function.Surjective t := by
    intro i
    by_contra! h
    have hzero : g (δ i) = 0 := by
      funext j
      rw [hform, Pi.zero_apply]
      simp [δ, Pi.single_eq_of_ne (h j)]
    have : δ i = 0 := g.injective (by rw [hzero, map_zero])
    have hi := congrFun this i
    simp [δ] at hi
  let c := (Equiv.ofBijective t ⟨hinj, hsurj⟩).symm
  refine ⟨c, fun x i => ?_⟩
  rw [hform]
  congr 1
  exact congrArg x (Equiv.ofBijective_apply_symm_apply t ⟨hinj, hsurj⟩ i)

end ProductOfFields

section SplitPlace

variable {K : Type u} {L : Type v} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] (p : FinitePlace K)

/-- **Coordinates of a split place.** An isomorphism `e : K_p ⊗_K L ≃ K_p^l` of `K_p`-algebras
matches the coordinates of `K_p^l` with the places `w` of `L` above `p`: there is a bijection
`c : Fin l ≃ {w | p}` such that the `c i`-component of the canonical map
`finiteTensorMap p : K_p ⊗_K L → ∏_{w | p} L_w` is the `i`-th coordinate of `e` followed by
`K_p → L_{c i}`. -/
theorem exists_placesAbove_equiv_of_tensor_algEquiv_pi {l : ℕ}
    (e : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin l → p.adicCompletion K)) :
    ∃ c : Fin l ≃ FinitePlacesAbove L p, ∀ (x : p.adicCompletion K ⊗[K] L) (i : Fin l),
      finiteTensorMap p x (c i) =
        algebraMap (p.adicCompletion K) ((c i).1.adicCompletion L) (e x i) := by
  classical
  let := Fintype.ofFinite (FinitePlacesAbove L p)
  let T := AlgEquiv.ofBijective (finiteTensorMap p) ((completedTensorComparison K L).1 p)
  obtain ⟨c, hc⟩ := exists_equiv_of_algEquiv_pi_fields (e.symm.trans T)
  refine ⟨c, fun x i => ?_⟩
  have h := hc (e x) i
  rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at h
  exact h

end SplitPlace

section TensorReindex

variable {K : Type u} {L : Type v} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] (p : FinitePlace K) {l n : ℕ}
  (e : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin l → p.adicCompletion K))
  (c : Fin l ≃ FinitePlacesAbove L p)
  (hc : ∀ (x : p.adicCompletion K ⊗[K] L) (i : Fin l),
    finiteTensorMap p x (c i) =
      algebraMap (p.adicCompletion K) ((c i).1.adicCompletion L) (e x i))
  {V : FinitePlacesAbove L p → Type*} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)]
  (π : ∀ w : FinitePlacesAbove L p, Representation ℂ (GeneralLinear n (w.1.adicCompletion L)) (V w))

include hc in
/-- **The local factor at a split place in the coordinates of a splitting.** With `c` as in
`exists_placesAbove_equiv_of_tensor_algEquiv_pi`, the tensor product `⨂_{w | p} π_w`, read on
`GL_n(K_p ⊗_K L)` through the components of `finiteTensorMap p`, is isomorphic, by reindexing the
tensor factors along `c`, to `⨂_i π_{c i} ∘ GL_n(K_p → L_{c i})`, read through the coordinates of
`e`. -/
def splitPlaceTensorEquiv :
    (TraceFormula.tensorPullbackRepresentation n
      (fun w => (Pi.evalRingHom (fun q : FinitePlacesAbove L p => q.1.adicCompletion L) w).comp
        (finiteTensorMap p).toRingHom) π).Equiv
    (TraceFormula.tensorPullbackRepresentation n
      (fun i => (Pi.evalRingHom (fun _ : Fin l => p.adicCompletion K) i).comp
        e.toRingEquiv.toRingHom)
      (fun i => (π (c i)).comp (Matrix.GeneralLinearGroup.map
        (algebraMap (p.adicCompletion K) ((c i).1.adicCompletion L))))) :=
  Representation.Equiv.mk (PiTensorProduct.reindex ℂ V c.symm) (fun g => by
    apply PiTensorProduct.ext
    ext v
    simp only [TraceFormula.tensorPullbackRepresentation, LinearMap.compMultilinearMap_apply,
      LinearMap.coe_comp, Function.comp_apply, MonoidHom.coe_comp, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod]
    simp only [PiTensorProduct.mapMonoidHom_apply, MonoidHom.pi_apply, MonoidHom.comp_apply,
      PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod]
    congr 1
    funext i
    have hg : Matrix.GeneralLinearGroup.map ((Pi.evalRingHom
        (fun q : FinitePlacesAbove L p => q.1.adicCompletion L) (c.symm.symm i)).comp
          (finiteTensorMap p).toRingHom) g =
        Matrix.GeneralLinearGroup.map (algebraMap (p.adicCompletion K)
          ((c i).1.adicCompletion L)) (Matrix.GeneralLinearGroup.map
            ((Pi.evalRingHom (fun _ : Fin l => p.adicCompletion K) i).comp
              e.toRingEquiv.toRingHom) g) := by
      apply Units.ext
      funext a b
      exact hc ((g : Matrix (Fin n) (Fin n) (p.adicCompletion K ⊗[K] L)) a b) i
    rw [hg]
    rfl)

@[simp] theorem splitPlaceTensorEquiv_toLinearEquiv :
    (splitPlaceTensorEquiv p e c hc π).toLinearEquiv = PiTensorProduct.reindex ℂ V c.symm := rfl

end TensorReindex

/-- **Coordinates of a split place.** For an extension `L/K` of number fields, a finite place `p`
of `K` and an isomorphism `e : K_p ⊗_K L ≃ K_p^l` of `K_p`-algebras, there is a bijection
`c : Fin l ≃ {w | p}` from the coordinates to the places of `L` above `p` such that, for every
`x ∈ K_p ⊗_K L`, the `c i`-component of `finiteTensorMap p x ∈ ∏_{w | p} L_w` is the image of the
`i`-th coordinate of `e x` under `K_p → L_{c i}`. -/
def SplitPlaceCoordinatesStatement : Prop :=
  ∀ (K : Type u) (L : Type v) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (p : FinitePlace K) (l : ℕ)
    (e : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin l → p.adicCompletion K)),
    ∃ c : Fin l ≃ FinitePlacesAbove L p, ∀ (x : p.adicCompletion K ⊗[K] L) (i : Fin l),
      finiteTensorMap p x (c i) =
        algebraMap (p.adicCompletion K) ((c i).1.adicCompletion L) (e x i)

/-- Proof of `SplitPlaceCoordinatesStatement`. -/
theorem splitPlaceCoordinates : SplitPlaceCoordinatesStatement.{u, v} := by
  intro K L _ _ _ _ _ p l e
  exact exists_placesAbove_equiv_of_tensor_algEquiv_pi p e

end Langlands.BaseChange
