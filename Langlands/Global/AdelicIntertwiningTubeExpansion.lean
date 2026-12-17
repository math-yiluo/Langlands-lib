import Langlands.Global.AdelicIntertwiningInvertedRootTubeReduction
import Langlands.Global.AdelicIntertwiningInvertedRootExpansionProof
import Langlands.Global.AdelicIntertwiningInvertedRootIntegrabilityProof

/-! # Untwisted intertwining expansions on inverted-root tubes -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter Topology
open scoped CategoryTheory.MonObj Manifold
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.Global
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Analysis.Meromorphic Langlands.Analysis.SeveralComplex
  Langlands.Aubert.General.RationalPointFamily

section Expansion
variable {X Y : Type*} [AddCommGroup X] [Module ℂ X]

/-- A pointwise expansion, with a common meromorphic domain containing the
whole specified region and vectors satisfying `P`. -/
def HasMeromorphicExpansionOn (P : (Y → ℂ) → Prop) (f : X → Y → ℂ) (T : Set X) : Prop :=
  ∃ (k : ℕ) (v : Fin k → Y → ℂ) (c : Fin k → X → ℂ) (D : Set X),
    (∀ i, P (v i)) ∧ (∀ i, IsMeromorphicInCoordinatesOn (c i) D) ∧ T ⊆ D ∧
    ∀ x ∈ T, ∀ y, f x y = ∑ i, c i x * v i y

/-- Interpolate in an independent subfamily on the connected region of
holomorphy, then glue the resulting coefficients to their meromorphic continuations. -/
theorem hasMeromorphicExpansionOn_of_open {P : (Y → ℂ) → Prop} {f : X → Y → ℂ}
    {m : ℕ} (e : (Fin m → ℂ) ≃ₗ[ℂ] X) {O : Set (Fin m → ℂ)} {T : Set X}
    (hTo : ∀ n (a : (Fin n → ℂ) ≃ₗ[ℂ] X), IsOpen (a ⁻¹' T))
    (hTc : IsPreconnected (e ⁻¹' T))
    (hf : ∀ n (a : (Fin n → ℂ) ≃ₗ[ℂ] X) y, DifferentiableOn ℂ (fun z => f (a z) y) (a ⁻¹' T))
    (ho : IsOpen O) (hne : O.Nonempty) (hsub : O ⊆ e ⁻¹' T)
    {k : ℕ} (v : Fin k → Y → ℂ) (c : Fin k → X → ℂ) {D : Set X}
    (hv : ∀ i, P (v i)) (hc : ∀ i, IsMeromorphicInCoordinatesOn (c i) D)
    (he : ∀ x ∈ O, ∀ y, f (e x) y = ∑ i, c i (e x) * v i y) :
    HasMeromorphicExpansionOn P f T := by
  classical
  let : FiniteDimensional ℂ X := LinearEquiv.finiteDimensional e
  obtain ⟨l, σ, hli, hA⟩ := exists_fin_linearIndependent_subfamily v
  choose A ha using hA
  let w := v ∘ σ
  let b (i : Fin l) (x : X) := ∑ j, c j x * A j i
  have hb (i) : IsMeromorphicInCoordinatesOn (b i) D := by
    have hD := (hc (σ i)).isOpenDenseInCoordinates
    exact isMeromorphicInCoordinatesOn_sum' Finset.univ hD fun j _ => (hc j).mul_const' hD (A j i)
  have hw (x) (hx : x ∈ O) (y) : f (e x) y = ∑ i, b i (e x) * w i y :=
    (he x hx y).trans (sum_mul_eq_sum_of_expansion v w A ha (fun j => c j (e x)) y)
  choose r q a hq using fun i => exists_points_coeff_eq hli i
  let d (i : Fin l) (x : X) := ∑ j, f x (q i j) * a i j
  have hd (n) (u : (Fin n → ℂ) ≃ₗ[ℂ] X) (i) :
      DifferentiableOn ℂ (fun z => d i (u z)) (u ⁻¹' T) :=
    DifferentiableOn.fun_sum fun j _ => (hf n u (q i j)).mul_const (a i j)
  have heq (i) (x) (hx : x ∈ O) : b i (e x) = d i (e x) := by
    rw [hq i fun t => b t (e x)]
    exact Finset.sum_congr rfl fun j _ => congrArg (· * a i j) (hw x hx (q i j)).symm
  let C (i : Fin l) (x : X) := if x ∈ T then d i x else b i x
  refine ⟨l, w, C, D ∪ T, fun i => hv (σ i), ?_, subset_union_right, ?_⟩
  · intro i
    have hagree : EqOn (d i) (b i) (T ∩ D) := by
      intro x hx
      have h := eqOn_of_meromorphic_of_isPreconnected_inCoordinates (hTo m e) hTc
        (hd m e i) ((hb i).2 m e) ho hne hsub (fun z hz => (heq i z hz).symm)
      simpa using h (show e.symm x ∈ e ⁻¹' T ∩ e ⁻¹' D by simpa using hx)
    refine ⟨inferInstance, fun n u => ?_⟩
    have hpw : C i ∘ u = (u ⁻¹' T).piecewise (fun z => d i (u z)) (b i ∘ u) := by
      funext z
      simp only [C, Function.comp_apply, piecewise, mem_preimage]
    rw [hpw, preimage_union]
    exact isMeromorphicOn_piecewise_of_eqOn ((hb i).2 n u) (hTo n u) (hd n u i)
      fun z hz => hagree (show u z ∈ T ∩ D from ⟨hz.1, hz.2⟩)
  · intro x hx y
    obtain ⟨z, hz⟩ := hne
    have h := eqOn_of_isPreconnected_of_eventuallyEq (hf m e y)
      (DifferentiableOn.fun_sum fun i _ => (hd m e i).mul_const (w i y)) (hTo m e)
      hTc (hsub hz) (eventually_of_mem (ho.mem_nhds hz) fun t ht => by
        change f (e t) y = ∑ i, d i (e t) * w i y
        rw [hw t ht y]
        exact Finset.sum_congr rfl fun i _ => by rw [heq i t ht])
      (show e.symm x ∈ e ⁻¹' T by simpa using hx)
    simpa only [C, ite_eq_left hx, LinearEquiv.apply_symm_apply] using h

end Expansion

namespace StandardParabolicFamily
attribute [local instance] isClosedImmersion_p
variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G)
    {K : Subgroup (AdelicGroupPoints F G)}
    (hK : ∀ I, IsIwasawaCompact (fam.p I) K)
    {I J : StandardIndex F G fam.i fam.ν} (n : normalizerPoints fam.i)
local notation "Ad" => AdelicGroupPoints F G

/-- Absolute convergence at every output point. -/
def IntertwiningConverges (I J : StandardIndex F G fam.i fam.ν) (n : normalizerPoints fam.i)
    (φ : Ad → ℂ) (mu : ComplexCharacterParameter F (fam.P I)) : Prop :=
  ∀ g, Integrable ((hK I).intertwiningIntegrand (fam.iU I) (fam.iU J ≫ fam.p J) n.val φ mu g)
    (intertwiningMeasure F (fam.p I) (fam.iU I) (fam.iU J ≫ fam.p J) (innerAdelicPoint F G n.val))

variable [Fintype (relativeWeylGroup fam.i)]
    [∀ L, Mono (CommGroupScheme.groupHom (fam.f L)).hom.hom.left]
    (hKmax : IsMaximalCompactSubgroup F G K)
    (hLevi : ∀ J, IsMaximalCompactSubgroup F (fam.M J)
      (K.comap (AdelicGroupPoints.map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom))
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hs : SmoothOfRelativeDimension d G.X.hom) (hρ : IsClosedSubgroup rho)
local notation "Aut" => fam.IsAutomorphicOn hs (K.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G))) rho

include hKmax hLevi hρ in
/-- Keep the actual operator expansion and absolute convergence on the same
inverted-root tube, with automorphic output vectors. -/
theorem exists_intertwiningTubeExpansion
    (c : fam.M J ⟶ fam.M I) (π : fam.P J ⟶ fam.M J)
    (hw : IsWeylConjugation (fam.p I) (fam.l I) (fam.p J) (fam.l J) n.val c)
    (hπ : fam.l J ≫ π = 𝟙 (fam.M J)) (φ : Ad → ℂ) (hφ : Aut I φ) :
    ∃ R : ℝ, (∀ mu, fam.IsInvertedRootRegular I n R mu →
        fam.IntertwiningConverges hK I J n φ mu) ∧
      HasMeromorphicExpansionOn (Aut J)
        ((hK I).intertwiningOperator (hK J) (fam.iU I) (fam.l I) (fam.iU J) c π n.val φ)
        {mu | fam.IsInvertedRootRegular I n R mu} := by
  let h₀ := hK ⟨∅, empty_subset _⟩
  obtain ⟨R, hi⟩ := intertwiningInvertedRootIntegrability F G fam K h₀ hKmax hLevi rho hs hρ
    I J n c hw φ hφ
  refine ⟨R, hi, ?_⟩
  obtain ⟨k, v, b, D, hv, hb, _, S, he⟩ :=
    intertwiningInvertedRootExpansion F G fam K h₀ hKmax hLevi rho hs hρ I J n c π hw hπ φ hφ
  obtain ⟨m, ⟨e⟩⟩ := exists_complexParameterEquiv fam.connectedReductive
    (fam.isCompatible I).parabolic
  let r := fam.rootPresentation I
  let hA := (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
  let hT := fam.maximalSplit.isSplitSubtorus.1
  let O := {z | r.IsRegularParameter hA hT (max R S) (e z)}
  have ho : IsOpen O := r.isOpen_regularParameter_inCoordinates hA hT _ e
  have hn : O.Nonempty := r.nonempty_regularParameter_inCoordinates hA hT _ e
  refine hasMeromorphicExpansionOn_of_open e
    (fun _ u => fam.isOpen_isInvertedRootRegular_inCoordinates I n R u.toLinearMap)
    (fam.convex_isInvertedRootRegular_inCoordinates I n R e.toLinearMap).isPreconnected
    ?_ ho hn ?_ v b hv hb ?_
  · have hinv : IsLeftInvariantUnder F G (parabolicUnipotentImage F (fam.p I) (fam.iU I)) φ :=
      fun x hx g => hφ.1 x (Subgroup.mem_sup_left hx) g
    exact fun _ u g => differentiableOn_intertwiningOperator_of_integrable (hK I) (hK J)
      (fam.iU I) (fam.l I) (fam.iU J) c π n.val (fam.isUnipotentRadical I).1.isUnipotent
      hinv hφ.2.1.1 u.toLinearMap g
      (fam.isOpen_isInvertedRootRegular_inCoordinates I n R u.toLinearMap)
      fun z hz => hi (u z) hz g
  · exact fun z hz => fam.isInvertedRootRegular_of_isRegularParameter n
      (fun β hβ => (le_max_left R S).trans_lt (hz β hβ))
  · exact fun z hz => he (e z) (fun β hβ => (le_max_right R S).trans_lt (hz β hβ))

end StandardParabolicFamily

end Langlands.Global
