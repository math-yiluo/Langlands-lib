import Langlands.BaseChange.Unitary.SimilitudeComponentParameter
import Langlands.BaseChange.Unitary.PrincipalSeriesPermutationRepresentatives
import Langlands.BaseChange.Unitary.PrincipalSeriesTorusCoordinates

/-! # Invariant representatives of stable orbits of unramified characters -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open PrincipalSeries PrincipalSeries.ComponentParameter Langlands.Group.RelativeWeyl

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- Transport the graph on a conjugate pair along a permutation of components and rows. -/
theorem componentParameter_comp (χ : C.T →* ℂˣ) (α : MulAut C.T)
    (π : Equiv.Perm C.unitary.W) (hπ : ∀ w, π (C.unitary.bar w) = C.unitary.bar (π w))
    (p : C.unitary.W → Equiv.Perm (Fin n)) (hp : C.IsMirrorFamily p)
    (h : ∀ t w i, C.diagonalOrd (α t) w i = C.diagonalOrd t (π w) (p w i))
    (w : C.unitary.W) :
    C.componentParameter (χ.comp α.toMonoidHom) (π w) =
      reorder (p w) (C.componentParameter χ w) := by
  have hs (t) : C.SupportedAt t (π w) ↔ C.SupportedAt (α t) w := by
    constructor
    · intro ht v hv hv' i
      rw [h, ht _ (π.injective.ne hv) (by rw [← hπ]; exact π.injective.ne hv')]
    · intro ht v hv hv' i
      obtain ⟨v, rfl⟩ := π.surjective v
      obtain ⟨i, rfl⟩ := (p v).surjective i
      rw [← h, ht _ (fun e => hv (congrArg π e)) (fun e => hv' (by rw [e, hπ]))]
  have he (t v) (x : Fin n → ℤ) : C.diagonalOrd t (π v) = x ↔
      C.diagonalOrd (α t) v = x ∘ p v := by
    rw [funext_iff, funext_iff]
    simp only [h, Function.comp_apply]
    exact (p v).surjective.forall
  funext x y c
  apply propext
  unfold reorder componentParameter
  conv_rhs => rw [α.surjective.exists]
  have hm : p (C.unitary.bar w) = mirror (p w) := Equiv.ext (hp w)
  simp only [← hπ, hs, he, hm, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

theorem componentParameter_weylCharacter (h2 : IsUnit (2 : S))
    (χ : C.principalSeriesBorel.UnramifiedCharacter) (x : C.principalSeriesBorel.W)
    (w : C.unitary.W) :
    C.componentParameter (χ.weylCharacter x) w =
      reorder ((C.principalSeriesMatrixModel h2).weylPerm x w)
        (C.componentParameter χ.toMonoidHom w) := by
  let M := C.fullMatrixChart h2
  refine C.componentParameter_comp χ.toMonoidHom
    (torusAction C.principalSeriesBorel.borel.M x⁻¹) 1 (fun _ => rfl) _
    (M.isMirrorFamily_weylPerm x) ?_ w
  intro t v i
  have he := M.diagonalOrd_torusAction x
    (torusAction C.principalSeriesBorel.borel.M x⁻¹ t) v i
  erw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at he
  exact he.symm

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)

/-- The generator acts by a permutation on coefficient orders, respecting conjugation. -/
theorem exists_componentPermutation :
    ∃ π : Equiv.Perm D.upper.unitary.W,
      (∀ w, π (D.upper.unitary.bar w) = D.upper.unitary.bar (π w)) ∧
      ∀ w (x : D.upper.M), (D.upper.unitary.localData w).ord (D.coefficientAction x w) =
        (D.upper.unitary.localData (π w)).ord (x (π w)) := by
  classical
  choose p hp using D.exists_ord_coefficientAction
  let o (v) (x : D.upper.M) := (D.upper.unitary.localData v).ord (x v)
  have sep {u v} (h : ∀ x, o u x = o v x) : u = v := by
    by_contra hn
    let k (w : D.upper.unitary.W) (_ : Fin n) : ℤ := if w = u then 1 else 0
    have he := h (fun w => D.upper.uniformizerPowers k w 0)
    simp only [o, D.upper.ord_uniformizerPowers, k, ite_eq_right (Ne.symm hn)] at he
    exact one_ne_zero he
  have hinj : Function.Injective p := by
    intro u v huv
    apply sep
    intro x
    obtain ⟨y, rfl⟩ := D.coefficientAction.surjective x
    exact (hp u y).trans ((congrArg (fun w => o w y) huv).trans (hp v y).symm)
  refine ⟨Equiv.ofBijective p ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩, ?_, hp⟩
  intro w
  change p (D.upper.unitary.bar w) = D.upper.unitary.bar (p w)
  apply sep
  intro x
  have hc (v) (y : D.upper.M) : o v (D.upper.unitary.coefficientConjugation y) =
      o (D.upper.unitary.bar v) y := D.upper.ord_c v _
  calc
    _ = o (D.upper.unitary.bar w) (D.coefficientAction x) := (hp _ x).symm
    _ = o w (D.coefficientAction (D.upper.unitary.coefficientConjugation x)) := by
      rw [D.coefficientAction_conj, hc]
    _ = o (p w) (D.upper.unitary.coefficientConjugation x) := hp _ _
    _ = _ := hc _ _

/-- Precomposition of a character with the generator on the upper torus. -/
noncomputable def cyclicTranslate (η : D.upper.principalSeriesBorel.UnramifiedCharacter) :
    D.upper.principalSeriesBorel.UnramifiedCharacter where
  toMonoidHom := η.toMonoidHom.comp D.cyclicBorelAction.torusAutomorphism.toMonoidHom
  trivial_on_level := by
    intro t ht
    apply η.trivial_on_level
    exact (D.cyclicBorelAction.preserves_level t).mpr ht

/-- A stable Weyl orbit of unramified characters contains an invariant representative. -/
theorem exists_invariant_weylCharacter (η : D.upper.principalSeriesBorel.UnramifiedCharacter)
    (x : D.upper.principalSeriesBorel.W)
    (hx : (D.cyclicTranslate η).toMonoidHom = η.weylCharacter x) :
    ∃ r : D.upper.principalSeriesBorel.WeylRepresentative,
      (D.cyclicTranslate (r.translate η)).toMonoidHom = (r.translate η).toMonoidHom := by
  have h2 : IsUnit (2 : D.extension.L) := by
    have h := (two_ne_zero (α := F)).isUnit.map (algebraMap F D.extension.L)
    rwa [map_ofNat] at h
  obtain ⟨π, hπ, ho⟩ := D.exists_componentPermutation
  have hσ (ψ : D.upper.principalSeriesBorel.UnramifiedCharacter) (w) :
      D.upper.componentParameter (D.cyclicTranslate ψ).toMonoidHom (π w) =
        D.upper.componentParameter ψ.toMonoidHom w := by
    refine (D.upper.componentParameter_comp ψ.toMonoidHom D.cyclicBorelAction.torusAutomorphism
      π hπ 1 D.upper.isMirrorFamily_one ?_ w).trans (reorder_one _)
    exact fun t v i => ho v (D.upper.linearMatrix t.val i i)
  let a := D.upper.componentParameter η.toMonoidHom
  let q := (D.upper.principalSeriesMatrixModel h2).weylPerm x
  have hq : D.upper.IsMirrorFamily q := (D.upper.fullMatrixChart h2).isMirrorFamily_weylPerm x
  have hc (w) : choices D.upper.unitary.bar a w = choices D.upper.unitary.bar a (π w) := by
    refine choices_eq ?_ (q (π w)) ?_ ?_
    · rw [← hπ, π.injective.eq_iff]
    · intro he
      have hm : q (D.upper.unitary.bar (π w)) = mirror (q (π w)) := Equiv.ext (hq _)
      rw [he] at hm
      exact hm.symm
    · have h := (hσ η w).symm
      rw [hx, D.upper.componentParameter_weylCharacter h2] at h
      exact h
  obtain ⟨p, hp, he⟩ := exists_compatible (a := a) D.upper.unitary.bar_involutive
    (D.upper.componentParameter_bar η.toMonoidHom) (D.upper.componentParameter_paired η)
  have hm : D.upper.IsMirrorFamily p := fun w i => DFunLike.congr_fun (hp w) i
  let r := D.upper.permRepresentative hm
  refine ⟨r, D.upper.componentParameter_injective (D.cyclicTranslate (r.translate η))
    (r.translate η) ?_⟩
  intro v
  obtain ⟨w, rfl⟩ := π.surjective v
  rw [hσ]
  change D.upper.componentParameter (η.weylCharacter r.classOf) w =
    D.upper.componentParameter (η.weylCharacter r.classOf) (π w)
  rw [D.upper.componentParameter_weylCharacter h2, D.upper.componentParameter_weylCharacter h2,
    D.upper.weylPerm_permRepresentative h2 hm]
  exact he _ _ (hc w)

/-- Descent of a stable unramified orbit to a character on the base torus. -/
theorem exists_pullback_of_stable (T₀ : TorusCoordinates D.base.principalSeriesBorel)
    (η : D.upper.principalSeriesBorel.UnramifiedCharacter) (x : D.upper.principalSeriesBorel.W)
    (hx : (D.cyclicTranslate η).toMonoidHom = η.weylCharacter x) :
    ∃ (χ : D.base.principalSeriesBorel.UnramifiedCharacter)
      (r : D.upper.principalSeriesBorel.WeylRepresentative),
      D.normComparison.pullback χ = r.translate η := by
  obtain ⟨r, hr⟩ := D.exists_invariant_weylCharacter η x hx
  obtain ⟨χ, hχ⟩ := D.exists_pullback_of_invariant T₀ (r.translate η) hr
  exact ⟨χ, r, hχ⟩

end UnramifiedSimilitudeDatum
end Langlands.BaseChange.Unitary
