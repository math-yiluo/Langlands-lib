import Langlands.Covering.KazhdanPatterson.KPEllipticOrthogonalityProof
import Langlands.Covering.KazhdanPatterson.KPEllipticTorusCharacter

/-! # Elliptic norm of a finite combination of covering characters -/

namespace Langlands.KazhdanPatterson

open MeasureTheory JacquetLanglands
open NormalizedTwoCocycle.Extension (inl projection)
open BaseChange (WeylTorus)
open scoped Classical

attribute [local instance] trivialCoefficientAction

private theorem weighted_integral_sum {T ι : Type} [Finite T] [Fintype ι]
    {X : T → Type} [∀ t, MeasurableSpace (X t)] (ν : ∀ t, Measure (X t))
    (d : T → ℂ) (a : ι → ℂ) (p : ι → ∀ t, X t → ℂ)
    (h : ∀ i t, Integrable (p i t) (ν t)) :
    (∑' t, d t * ∫ q, ∑ i, a i * p i t q ∂ν t) =
      ∑ i, a i * (∑' t, d t * ∫ q, p i t q ∂ν t) := by
  let := Fintype.ofFinite T
  simp only [tsum_fintype, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [integral_finsetSum _ (fun i _ => (h i t).const_mul (a i)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, mul_left_comm]

private theorem weighted_integral_diagonal {T ι : Type} [Finite T] [Fintype ι]
    {X : T → Type} [∀ t, MeasurableSpace (X t)] (ν : ∀ t, Measure (X t))
    (d : T → ℂ) (a : ι → ℂ) (p : ι → ι → ∀ t, X t → ℂ)
    (h : ∀ i j t, Integrable (p i j t) (ν t))
    (hp : ∀ i j, (∑' t, d t * ∫ q, p i j t q ∂ν t) = if i = j then 1 else 0) :
    (∑' t, d t * ∫ q, ∑ i, a i * (∑ j, star (a j) * p i j t q) ∂ν t) =
      ∑ i, (‖a i‖ : ℂ) ^ 2 := by
  rw [weighted_integral_sum ν d a (fun i t q => ∑ j, star (a j) * p i j t q)
    (fun i t => integrable_finsetSum _ fun j _ => (h i j t).const_mul _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weighted_integral_sum ν d (fun j => star (a j)) (p i) (h i)]
  simp [hp, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem weighted_product {ι : Type} [Fintype ι] (a b : ι → ℂ) (w : ℂ) (P : Prop) [Decidable P]
    (p : ι → ι → ℂ) (hp : ∀ i j, p i j = if P then w * b i * star (b j) else 0) :
    ∑ i, a i * (∑ j, star (a j) * p i j) = if P then w * (‖∑ i, a i * b i‖ : ℂ) ^ 2 else 0 := by
  by_cases h : P
  · have hn (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * star z := by
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [hp, ite_eq_left h, hn, star_sum, star_mul]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · simp [hp, h]

set_option maxHeartbeats 1600000 in
/-- The good regular elliptic integral of the squared modulus of a finite
weighted sum of inequivalent genuine discrete characters with the same
central character equals the sum of squared coefficient norms. -/
def KPFiniteEllipticNormStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ r : ℕ, 0 < r →
    ∀ (c : ℤ)
      (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
      (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      (steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    let Q := G.Extension ⧸ Subgroup.center G.Extension
    letI : MeasurableSpace Q := borel Q
    haveI : BorelSpace Q := ⟨rfl⟩
    -- The preimage `T̃` of a maximal torus `T` of `GL_r(F)`.
    let lift : WeylTorus F r → Subgroup G.Extension := fun T => T.val.comap (projection G)
    -- The quotient `T̃ / Z(G̃)`.
    let QT : WeylTorus F r → Type := fun T =>
      lift T ⧸ (Subgroup.center G.Extension).subgroupOf (lift T)
    letI : ∀ T, MeasurableSpace (QT T) := fun _ => borel _
    haveI : ∀ T, BorelSpace (QT T) := fun _ => ⟨rfl⟩
    -- Elliptic tori: centralizers of regular elliptic elements.
    let IsElliptic : WeylTorus F r → Prop := fun T =>
      ∃ g, IsRegularElliptic g ∧ Langlands.BaseChange.glCentralizer g = T.val
    -- The good elements of `G̃` over regular semisimple elements.
    let IsGoodRegular : G.Extension → Prop := fun t =>
      IsRegularSemisimple (projection G t) ∧ IsGoodCoverElement (projection G) t
    ∀ (μZ : Measure Q) [μZ.IsHaarMeasure]
      (S : Set (WeylTorus F r)), WeylTorus.IsRepresentativeSet S →
    ∀ (νT : ∀ T : S, Measure (QT T.val)), (∀ T : S, (νT T).IsHaarMeasure) →
    ∀ {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      (ρ : ∀ i, Representation ℂ G.Extension (V i))
      (hs : ∀ i, IsSquareIntegrableModCenter (ρ i) μZ),
    (∀ i, (ρ i).IsIrreducible) → (∀ i a v, ρ i (inl G a) v = (ε.val a : ℂ) • v) →
    (∀ i j, Nonempty ((ρ i).Equiv (ρ j)) → i = j) →
    ∀ cρ : ∀ i, UnitaryCentralCharacter (ρ i), (∀ i j, (cρ i).character = (cρ j).character) →
    ∀ (Θ : ι → G.Extension → ℂ),
      (∀ i g, IsRegularElliptic (projection G g) → HasCharacterValue (ρ i) (hs i).1 g (Θ i g)) →
    ∀ a : ι → ℂ, ∃ p : ∀ T : {T : S // IsElliptic T.val}, QT T.val.val → ℂ,
      (∀ (T : {T : S // IsElliptic T.val}) (t : lift T.val.val),
        p T (QuotientGroup.mk t) =
          if IsGoodRegular t.val then
            (WeylTorus.integrationWeight T.val.val ⟨projection G t.val, t.property⟩ : ℂ) *
              (‖∑ i, a i * Θ i t.val‖ : ℂ) ^ 2
          else 0) ∧
      (∀ T : {T : S // IsElliptic T.val}, Integrable (p T) (νT T.val)) ∧
      ∑' T : {T : S // IsElliptic T.val},
          (((νT T.val) Set.univ).toReal : ℂ)⁻¹ * ∫ q, p T q ∂νT T.val = ∑ i, (‖a i‖ : ℂ) ^ 2

set_option maxHeartbeats 1600000 in
theorem kpFiniteEllipticNorm : KPFiniteEllipticNormStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH r hr c hc ψ hψ G D ε
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro Q
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  intro lift QT
  let : ∀ T, MeasurableSpace (QT T) := fun _ => borel _
  have : ∀ T, BorelSpace (QT T) := fun _ => ⟨rfl⟩
  intro IsElliptic IsGoodRegular μZ _ S hS νT hν ι _ V _ _ ρ hs hi hg hne cρ he Θ hΘ a
  let E := {T : S // IsElliptic T.val}
  have : Finite E := (finite_elliptic_torus_representatives hS).to_subtype
  choose p hp hint hort using fun i j =>
    (kpEllipticOrthogonality F n hζ hn hA H hH r hr c hc ψ hψ D ε μZ S hS νT hν
      (ρ i) (ρ j) (hs i) (hs j) (hi i) (hi j) (hg i) (hg j) (cρ i) (cρ j) (he i j)
      (Θ i) (Θ j) (hΘ i) (hΘ j)).2
  refine ⟨fun T q => ∑ i, a i * (∑ j, star (a j) * p i j T q), ?_, ?_, ?_⟩
  · intro T t
    exact weighted_product a (fun i => Θ i t.val)
      (WeylTorus.integrationWeight T.val.val ⟨projection G t.val, t.property⟩ : ℂ) (IsGoodRegular t.val)
      (fun i j => p i j T (QuotientGroup.mk t)) (fun i j => hp i j T t)
  · intro T
    exact integrable_finsetSum _ fun i _ => Integrable.const_mul
      (integrable_finsetSum _ fun j _ => (hint i j T).const_mul _) _
  · refine weighted_integral_diagonal (X := fun T : E => QT T.val.val) (fun T => νT T.val)
      (fun T => (((νT T.val) Set.univ).toReal : ℂ)⁻¹) a p hint ?_
    intro i j
    rw [hort]
    by_cases hij : i = j
    · subst j
      simp [show Nonempty ((ρ i).Equiv (ρ i)) from ⟨Representation.Equiv.refl _⟩]
    · simp [hij, mt (hne i j) hij]

end Langlands.KazhdanPatterson
