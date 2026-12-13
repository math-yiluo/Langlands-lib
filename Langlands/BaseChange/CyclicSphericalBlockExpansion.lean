import Langlands.BaseChange.BlockSatakeConcatenation
import Langlands.BaseChange.CyclicInductionDeterminantSupport
import Langlands.BaseChange.UnramifiedInductionHeckeHom
import Langlands.HarmonicAnalysis.SchwartzBruhatPiTensor

/-! # Simultaneous spherical expansions for cyclic induction -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.CyclicSpherical

open Correspondence GeneralLinear RankinSelberg Unramified TwistedVanDijk HarmonicAnalysis Hecke

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)

set_option maxHeartbeats 1500000 in
private theorem separate {k N M : ℕ} {m : Fin k → ℕ}
    (f : Fin N → ∀ i, SphericalHeckeAlgebra F (m i))
    (g : Fin M → ∀ i, SphericalHeckeAlgebra F (m i))
    (h : ∀ (s : ∀ i, Eigenvalues (m i + 1))
      (ω : ∀ i, SphericalHeckeAlgebra F (m i) →ₐ[ℂ] ℂ),
      (∀ i, IsSatakeCharacter F (m i) (s i) (ω i)) →
        ∑ j, ∏ i, ω i (f j i) = ∑ j, ∏ i, ω i (g j i))
    (x : ∀ i, GeneralLinear (m i + 1) F.Carrier) :
    ∑ j, ∏ i, f j i (x i) = ∑ j, ∏ i, g j i (x i) := by
  classical
  let V := fun i => SphericalHeckeAlgebra F (m i)
  let W := fun i => V i →ₗ[ℂ] ℂ
  have aux (S : Finset (Fin k)) (L : ∀ i, W i)
      (hL : ∀ i ∉ S, ∃ s ω, IsSatakeCharacter F (m i) s ω ∧ L i = ω.toLinearMap) :
      ∑ j, ∏ i, L i (f j i) = ∑ j, ∏ i, L i (g j i) := by
    induction S using Finset.induction_on generalizing L with
    | empty =>
      choose s ω hω heq using fun i => hL i (Finset.notMem_empty i)
      rw [funext heq]
      exact h s ω hω
    | @insert a S ha ih =>
      let X {n : ℕ} (u : Fin n → ∀ i, V i) : V a :=
        ∑ j, (∏ i ∈ Finset.univ.erase a, L i (u j i)) • u j a
      have eval {n : ℕ} (u : Fin n → ∀ i, V i) (T : ∀ i, W i)
          (hT : ∀ i, i ≠ a → T i = L i) :
          T a (X u) = ∑ j, ∏ i, T i (u j i) := by
        simp only [X, map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
        exact congrArg (· * _) (Finset.prod_congr rfl fun i hi => by rw [hT i (Finset.mem_erase.mp hi).1])
      have hx : X f = X g := by
        apply sub_eq_zero.mp
        apply (satakeCharacter p F (m a)).2
        intro s ω hω
        let T : ∀ i, W i := Function.update L a ω.toLinearMap
        have he : T a = ω.toLinearMap := Function.update_self ..
        have ht (i) (hi : i ≠ a) : T i = L i := Function.update_of_ne hi ..
        rw [map_sub, sub_eq_zero]
        change ω.toLinearMap (X f) = ω.toLinearMap (X g)
        rw [← he, eval f T ht, eval g T ht]
        apply ih T
        intro i hi
        by_cases hia : i = a
        · subst i; exact ⟨s, ω, hω, he⟩
        rw [ht i hia]
        exact hL i (by simp [hi, hia])
      rw [← eval f L (fun _ _ => rfl), hx, eval g L (fun _ _ => rfl)]
  exact aux Finset.univ (fun i => SphericalGeneration.evalAt F (x i)) (by simp)

variable {k g h r : ℕ} {m n : Fin k → ℕ}
  (hF : ∑ i, (m i + 1) = g + 1) (hE : ∑ i, (n i + 1) = h + 1)

set_option maxHeartbeats 2000000 in
theorem blockExpansion (hr : 0 < r) (hs : ∀ i, m i + 1 = (n i + 1) * r)
    {b : SphericalHeckeAlgebra F g →ₐ[ℂ] SphericalHeckeAlgebra E h}
    (hb : IsUnramifiedInductionHeckeHom F E r g h b)
    (c : ∀ i, SphericalHeckeAlgebra F (m i) →ₐ[ℂ] SphericalHeckeAlgebra E (n i))
    (hc : ∀ i, IsUnramifiedInductionHeckeHom F E r (m i) (n i) (c i))
    (φ : SphericalHeckeAlgebra F g) :
    ∃ (N : ℕ) (f : Fin N → ∀ i, SphericalHeckeAlgebra F (m i)),
      (∀ L : (succBlockShape m hF).Levi F.Carrier,
        normalizedParabolicConstantTerm F.Carrier (succBlockShape m hF) φ.val L =
          ∑ j, ∏ i, f j i (L i)) ∧
      (∀ L : (succBlockShape n hE).Levi E.Carrier,
        normalizedParabolicConstantTerm E.Carrier (succBlockShape n hE) (b φ).val L =
          ∑ j, ∏ i, c i (f j i) (L i)) := by
  obtain ⟨N, f, hf, hf'⟩ := blockSatakeConcatenation F hF φ
  obtain ⟨M, f', he, he'⟩ := blockSatakeConcatenation E hE (b φ)
  refine ⟨N, f, hf, fun L => (he L).trans ?_⟩
  apply separate E f' (fun j i => c i (f j i)) _ L
  intro t ω hω
  choose s hst using fun i => exists_expandedEulerPolynomial hr (hs i) (t i)
  choose η hη using fun i => (satakeCharacter p F (m i)).1 (s i)
  obtain ⟨S, hS⟩ := exists_eulerPolynomial_eq_prod hF s
  obtain ⟨T, hT⟩ := exists_eulerPolynomial_eq_prod hE t
  obtain ⟨U, hU⟩ := (satakeCharacter p F g).1 S
  obtain ⟨V, hV⟩ := (satakeCharacter p E h).1 T
  have hST : S.eulerPolynomial = Polynomial.expand ℂ r T.eulerPolynomial := by
    rw [hS, hT, map_prod]
    exact Finset.prod_congr rfl fun i _ => hst i
  have hφ : V (b φ) = U φ := DFunLike.congr_fun (hb S T U V hST hU hV) φ
  rw [← he' T t V ω hV hω hT, hφ, hf' S s U η hU hη hS]
  refine Finset.sum_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  exact (DFunLike.congr_fun (hc i _ _ _ _ (hst i) (hη i) (hω i)) (f j i)).symm

private theorem tensorSum (f : ∀ i, SphericalHeckeAlgebra F (m i))
    (orders : Fin k → Finset ℤ)
    (u : ∀ i : Fin k, ℤ → SphericalHeckeAlgebra F (m i))
    (hu : ∀ i, f i = ∑ a ∈ orders i, u i a) :
    SchwartzBruhat.piTensor (fun i => (f i).val) =
      ∑ a ∈ Fintype.piFinset orders, SchwartzBruhat.piTensor (fun i => (u i (a i)).val) := by
  classical
  apply Subtype.ext
  funext x
  simp only [Submodule.coe_sum, Finset.sum_apply]
  refine Eq.trans ?_ (Finset.prod_univ_sum orders (fun i a => u i a (x i)))
  change (∏ i, f i (x i)) = _
  refine Finset.prod_congr rfl fun i _ => ?_
  have he := congrArg (SphericalGeneration.evalAt F (x i)) (hu i)
  rw [map_sum] at he
  exact he

set_option maxHeartbeats 1500000 in
theorem transferConstantTerm (hr : 0 < r) (hs : ∀ i, m i + 1 = (n i + 1) * r)
    {b : SphericalHeckeAlgebra F g →ₐ[ℂ] SphericalHeckeAlgebra E h}
    (hb : IsUnramifiedInductionHeckeHom F E r g h b)
    (DF : Distribution ((succBlockShape m hF).Levi F.Carrier))
    (DE : Distribution ((succBlockShape n hE).Levi E.Carrier))
    (ht : ∀ (c : ∀ i, SphericalHeckeAlgebra F (m i) →ₐ[ℂ] SphericalHeckeAlgebra E (n i)),
      (∀ i, IsUnramifiedInductionHeckeHom F E r (m i) (n i) (c i)) →
      ∀ (f : ∀ i, SphericalHeckeAlgebra F (m i)) (a : Fin k → ℤ),
      (∀ i x, matrixDeterminantOrder F (m i) x ≠ a i → f i x = 0) →
      DF (SchwartzBruhat.piTensor (fun i => (f i).val)) =
        DE (SchwartzBruhat.piTensor (fun i => (c i (f i)).val)))
    (φ : SphericalHeckeAlgebra F g) :
    DF (normalizedParabolicConstantTerm F.Carrier (succBlockShape m hF) φ.val) =
      DE (normalizedParabolicConstantTerm E.Carrier (succBlockShape n hE) (b φ).val) := by
  classical
  choose c hc using fun i => (unramifiedInductionHeckeHom p F E r (m i) (n i) (hs i)).exists
  obtain ⟨N, f, hf, he⟩ := blockExpansion F E hF hE hr hs hb c hc φ
  have h₁ : normalizedParabolicConstantTerm F.Carrier (succBlockShape m hF) φ.val =
      ∑ j, SchwartzBruhat.piTensor (fun i => (f j i).val) := by
    apply Subtype.ext
    funext x
    rw [Submodule.coe_sum, Finset.sum_apply]
    exact hf x
  have h₂ : normalizedParabolicConstantTerm E.Carrier (succBlockShape n hE) (b φ).val =
      ∑ j, SchwartzBruhat.piTensor (fun i => (c i (f j i)).val) := by
    apply Subtype.ext
    funext x
    rw [Submodule.coe_sum, Finset.sum_apply]
    exact he x
  rw [h₁, h₂, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  choose orders hord using fun i => sphericalDeterminantSlices p F (m i) (f j i)
  let u := fun i => sphericalDeterminantSlice F (m i) (f j i)
  rw [tensorSum F (f j) orders u hord,
    tensorSum E (fun i => c i (f j i)) orders (fun i a => c i (u i a))
      (fun i => by rw [hord i, map_sum]), map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ht c hc (fun i => u i (a i)) a ?_
  intro i x hx
  simp only [u, sphericalDeterminantSlice_apply, ite_eq_right hx]

end Langlands.BaseChange.CyclicSpherical
