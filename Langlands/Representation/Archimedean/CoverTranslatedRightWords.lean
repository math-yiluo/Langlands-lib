import Langlands.Analysis.CompactTranslationDerivative
import Langlands.Representation.Archimedean.CoverOrbitBasisDerivative

/-! # Right derivatives of translated compact restrictions -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace Langlands.Archimedean

open Function Filter Multiplicative Langlands.Analysis Langlands.LinearLieGroup
  Langlands.RealReductive
open scoped Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [TopologicalSpace E] [IsTopologicalGroup E] in
/-- A right-translation derivative at zero at every base point gives the
derivative at each time along a right-translation curve. -/
theorem hasDerivAt_rightCurve {u d : E → V} (γ : Multiplicative ℝ →* E)
    (hd : ∀ g, HasDerivAt (fun s : ℝ => u (g * γ (ofAdd s))) (d g) 0)
    (g : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => u (g * γ (ofAdd s))) (d (g * γ (ofAdd t))) t := by
  have h := hd (g * γ (ofAdd t))
  rw [← sub_self t] at h
  convert h.comp_sub_const t t using 1
  funext s
  have hs : ofAdd t * ofAdd (s - t) = ofAdd s := by
    change ofAdd (t + (s - t)) = _
    congr 1
    ring
  rw [mul_assoc, ← map_mul, hs]

variable (D : List ↥R.lieAlgebra → E → V)
  (hc : ∀ w, Continuous (D w))
  (hd : ∀ X w g, HasDerivAt (fun t : ℝ => D w (g * R.coverOneParameter p X (ofAdd t)))
    (D (X :: w) g) 0)

include hp hc hd in
/-- The derivative in an arbitrary direction expands in the Lie basis in any
slot of a right derivative word. -/
theorem coverRightWords_append_basis {d : ℕ} (b : Module.Basis (Fin d) ℝ ↥R.lieAlgebra)
    (v : List ↥R.lieAlgebra) (X : R.lieAlgebra) (w : List ↥R.lieAlgebra) (g : E) :
    D (v ++ X :: w) g = ∑ j, b.equivFun X j • D (v ++ b j :: w) g := by
  let Γ := R.coverOneParameter p
  induction v generalizing g with
  | nil =>
      obtain ⟨c, hc₀, hcd, hfact⟩ := exists_coverOneParameter_factorization R p hp b X
      have hγ (j : Fin d) : Continuous (Γ (b j)) := by
        have h : Continuous (fun t : ℝ => R.coverExp p (t • b j)) :=
          (R.continuous_coverExp p hp).comp (continuous_id.smul continuous_const)
        exact (h.comp continuous_toAdd).congr fun t =>
          (R.coverOneParameter_apply p hp (b j) (toAdd t)).symm
      have hj (j : Fin d) : HasDerivAt (fun t : ℝ => c t j) (b.equivFun X j) 0 :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).hasFDerivAt.comp_hasDerivAt 0 hcd
      have h := hasDerivAt_orbitProduct (fun j => Γ (b j)) hγ
        (u := D w) (d := fun j => D (b j :: w)) (fun j => hc _)
        (fun j => hasDerivAt_rightCurve (Γ (b j)) (hd (b j) w))
        (fun j => congrFun hc₀ j) hj (List.ofFn id) (q := fun _ => g) tendsto_const_nhds
      have heq : (fun t : ℝ => D w (g * Γ X (ofAdd t)) - D w g) =ᶠ[𝓝 0]
          fun t => D w (g * (List.ofFn fun j => Γ (b j) (ofAdd (c t j))).prod) - D w g :=
        hfact.mono fun t ht => congrArg (fun e => D w (g * e) - D w g) ht
      have hs : HasDerivAt
          (fun t : ℝ => D w (g * (List.ofFn fun j => Γ (b j) (ofAdd (c t j))).prod) - D w g)
          (∑ j, b.equivFun X j • D (b j :: w) g) 0 := by
        simpa only [List.map_ofFn, comp_def, id_eq, List.sum_ofFn] using h
      exact ((hd X w g).sub_const (D w g)).unique (hs.congr_of_eventuallyEq heq)
  | cons Y v ih =>
      have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (hd Y (v ++ b j :: w) g).const_smul (b.equivFun X j)
      change D (Y :: (v ++ X :: w)) g = ∑ j, b.equivFun X j • D (Y :: (v ++ b j :: w)) g
      have heq : (fun t : ℝ => D (v ++ X :: w) (g * Γ Y (ofAdd t))) =ᶠ[𝓝 0]
          fun t => ∑ j, b.equivFun X j • D (v ++ b j :: w) (g * Γ Y (ofAdd t)) :=
        Eventually.of_forall fun t => ih (g * Γ Y (ofAdd t))
      exact (hd Y (v ++ X :: w) g).unique (h.congr_of_eventuallyEq heq)

include hp in
/-- Joint continuity of fixed directions gives joint continuity when some
directions vary continuously, by expanding them in a finite Lie algebra basis. -/
theorem continuous_coverRightWords_substitution {X : Type*} [TopologicalSpace X]
    (D' : X → List ↥R.lieAlgebra → E → V)
    (hc' : ∀ z w, Continuous (D' z w))
    (hd' : ∀ z X w g, HasDerivAt (fun t : ℝ => D' z w (g * R.coverOneParameter p X (ofAdd t)))
      (D' z (X :: w) g) 0)
    {x : X → E} (hx : ∀ w, Continuous (fun z => D' z w (x z)))
    {ι : Type*} (A : ι → X → ↥R.lieAlgebra)
    (hA : ∀ i, Continuous (A i)) (v : List ι) (l w : List ↥R.lieAlgebra) :
    Continuous (fun z => D' z (l ++ v.map (fun i => A i z) ++ w) (x z)) := by
  let b := Module.finBasis ℝ ↥R.lieAlgebra
  induction v generalizing l with
  | nil => simpa only [List.map_nil, List.append_nil] using hx (l ++ w)
  | cons i v ih =>
      have h (z : X) :
          D' z (l ++ (i :: v).map (fun i => A i z) ++ w) (x z) =
            ∑ j, b.equivFun (A i z) j •
              D' z ((l ++ [b j]) ++ v.map (fun i => A i z) ++ w) (x z) := by
        simpa only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append] using
          coverRightWords_append_basis R p hp (D' z) (hc' z) (hd' z) b l (A i z)
            (v.map (fun i => A i z) ++ w) (x z)
      rw [funext h]
      exact continuous_finsetSum _ fun j _ =>
        ((continuous_apply j).comp (b.equivFun.toContinuousLinearEquiv.continuous.comp (hA i))).smul
          (ih (l ++ [b j]))

include hp in
/-- The adjoint action of the base point of a cover element in a fixed Lie direction
depends continuously on the cover element. -/
theorem continuous_coverAdjoint (X : R.lieAlgebra) :
    Continuous (fun e : E => R.adjoint (p e) X) := by
  apply continuous_induced_rng.2
  have he : Continuous (fun e : E => R.toUnits (p e)) :=
    R.isEmbedding.continuous.comp hp.isCoveringMap.continuous
  change Continuous (fun e : E => (R.adjoint (p e) X : 𝔸))
  simp only [R.coe_adjoint_apply]
  exact
    (((Units.continuous_val.comp he).mul (continuous_const (y := (X : 𝔸)))).mul
      (Units.continuous_val.comp he.inv))

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Ambient right words differentiate the translate variable of a compact
restriction by conjugating each direction by the compact argument. -/
def coverTranslatedRightWord (p : E →* G) (hp : IsFiniteCentralCover p)
    (D : List ↥R.lieAlgebra → E → V) (hc : ∀ w, Continuous (D w))
    (hd : ∀ X w g, HasDerivAt (fun t : ℝ => D w (g * R.coverOneParameter p X (ofAdd t)))
      (D (X :: w) g) 0)
    {j : K → E} (hj : Continuous j) (v w : List ↥R.lieAlgebra) : C(E, C(K, V)) := by
  let F : E × K → V := fun z =>
    D (v.map (fun X => R.adjoint (p ((j z.2)⁻¹)) X) ++ w) (z.1 * j z.2)
  have h : Continuous F := by
    change Continuous (fun z : E × K =>
      D (v.map (fun X => R.adjoint (p ((j z.2)⁻¹)) X) ++ w) (z.1 * j z.2))
    simpa only [List.nil_append, comp_def, Pi.mul_apply] using
      continuous_coverRightWords_substitution R p hp (fun _ => D) (fun _ => hc) (fun _ => hd)
        (fun w => (hc w).comp (continuous_fst.mul (hj.comp continuous_snd)))
        (fun X z => R.adjoint (p ((j z.2)⁻¹)) X)
        (fun X => (continuous_coverAdjoint R p hp X).comp (hj.comp continuous_snd).inv) v [] w
  let curry (g : E) : C(K, V) :=
    ⟨F ∘ fun k : K => (g, k), h.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨curry, ContinuousMap.continuous_of_continuous_uncurry curry ?_⟩
  exact h

variable {j : K → E} (hj : Continuous j)

/-- The conjugated word formula gives the derivative in the supremum norm. -/
theorem hasDerivAt_coverTranslatedRightWord (X : R.lieAlgebra) (v w : List ↥R.lieAlgebra) (g : E) :
    HasDerivAt (fun t : ℝ =>
      coverTranslatedRightWord R p hp D hc hd hj v w (g * R.coverOneParameter p X (ofAdd t)))
      (coverTranslatedRightWord R p hp D hc hd hj (X :: v) w g) 0 := by
  let Γ := R.coverOneParameter p
  have hline : Continuous (fun t : ℝ => Γ X (ofAdd t)) := by
    simpa only [Γ, R.coverOneParameter_apply p hp, comp_def, Pi.smul_apply', id_eq] using
      (R.continuous_coverExp p hp).comp (continuous_id.smul (continuous_const (y := X)))
  have hcont : Continuous fun t : ℝ =>
      coverTranslatedRightWord R p hp D hc hd hj (X :: v) w (g * Γ X (ofAdd t)) :=
    (coverTranslatedRightWord R p hp D hc hd hj (X :: v) w).continuous.comp
      (continuous_const.mul hline)
  have h :=
    hasDerivAt_of_compactPointwise
      (F := fun t => coverTranslatedRightWord R p hp D hc hd hj v w (g * Γ X (ofAdd t)))
      hcont (fun t k => by
        let Y := R.adjoint (p ((j k)⁻¹)) X
        let l := v.map (fun Z => R.adjoint (p ((j k)⁻¹)) Z) ++ w
        have hmul (s : ℝ) : (g * Γ X (ofAdd s)) * j k = (g * j k) * Γ Y (ofAdd s) := by
          simp only [Y, Γ, R.coverOneParameter_apply p hp, ← map_smul, R.coverExp_adjoint p hp, inv_inv]
          group
        change HasDerivAt (fun s : ℝ => D l ((g * Γ X (ofAdd s)) * j k))
          (D (Y :: l) ((g * Γ X (ofAdd t)) * j k)) t
        simpa only [hmul] using hasDerivAt_rightCurve (Γ Y) (hd Y l) (g * j k) t) 0
  simpa only [Γ, show ofAdd (0 : ℝ) = 1 from rfl, map_one, mul_one] using h

end Langlands.Archimedean
