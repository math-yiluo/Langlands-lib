import Langlands.Shimura.Unitary.HarrisClozelAbstractStableMatching
import Langlands.TraceFormula.PiTwistedOrbitalProduct
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.BaseChange.RegularTransferMeasures

/-! # Stable fibre matching on finite products

For finitely many local data `(G i, θ i, p i, H i, j i)`, stable matching of `φ i` and `f i` on
each factor gives stable matching of the product functions `x ↦ ∏ φ i (x i)` and
`u ↦ ∏ f i (u i)` for the product data, with the product measures. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory Topology MeasureTheory MeasureTheory.Measure
open Langlands.TraceFormula Langlands.QuotientIntegration Langlands.Shimura.KottwitzLocal
open scoped NNReal ENNReal

namespace Langlands.Shimura.HarrisClozel

section Group

variable {m : ℕ} {G : Fin m → Type*} [∀ i, Group (G i)] {H : Fin m → Type*} [∀ i, Group (H i)]

/-- The componentwise homomorphism `Π i, H i → Π i, G i`. -/
def piMapHom (j : ∀ i, H i →* G i) : (∀ i, H i) →* ∀ i, G i where
  toFun u i := j i (u i)
  map_one' := funext fun i => map_one (j i)
  map_mul' u v := funext fun i => map_mul (j i) (u i) (v i)

@[simp] theorem piMapHom_apply (j : ∀ i, H i →* G i) (u : ∀ i, H i) (i : Fin m) :
    piMapHom j u i = j i (u i) := rfl

theorem mem_twistedNormFibre_piTwist (θ : ∀ i, G i →* G i) (p : ∀ i, G i) (y : ∀ i, G i) :
    y ∈ twistedNormFibre (piTwist θ) p ↔ ∀ i, y i ∈ twistedNormFibre (θ i) (p i) := by
  constructor
  · intro h i
    exact congrFun h i
  · intro h
    funext i
    exact h i

theorem mem_conjugateStableSet_piMapHom (j : ∀ i, H i →* G i) (p : ∀ i, G i) (u : ∀ i, H i) :
    u ∈ conjugateStableSet (piMapHom j) p ↔ ∀ i, u i ∈ conjugateStableSet (j i) (p i) := by
  constructor
  · rintro ⟨g, hg⟩ i
    exact ⟨g i, congrFun hg i⟩
  · intro h
    choose g hg using h
    exact ⟨g, funext hg⟩

/-- Twisted conjugacy in a product for a twist acting componentwise. -/
theorem isTwistedConjugate_pi_iff {Θ : (∀ i, G i) →* ∀ i, G i} {θ : ∀ i, G i →* G i}
    (hΘ : ∀ x i, Θ x i = θ i (x i)) (x y : ∀ i, G i) :
    IsTwistedConjugate ⊤ Θ x y ↔ ∀ i, IsTwistedConjugate ⊤ (θ i) (x i) (y i) := by
  constructor
  · rintro ⟨g, -, hg⟩ i
    refine ⟨g i, Subgroup.mem_top _, ?_⟩
    have h := congrFun hg i
    simpa only [Pi.mul_apply, Pi.inv_apply, hΘ] using h
  · intro h
    choose g _ hg using h
    refine ⟨g, Subgroup.mem_top _, funext fun i => ?_⟩
    simpa only [Pi.mul_apply, Pi.inv_apply, hΘ] using hg i

/-- **Product of systems of representatives.** Representatives of the twisted classes of the sets
`X i` give representatives of the twisted classes of their product, indexed through
`finPiFinEquiv`. -/
def piConjugacyRepresentatives {Θ : (∀ i, G i) →* ∀ i, G i} {θ : ∀ i, G i →* G i}
    (hΘ : ∀ x i, Θ x i = θ i (x i)) {X : ∀ i, Set (G i)} {Y : Set (∀ i, G i)}
    (hY : ∀ y, y ∈ Y ↔ ∀ i, y i ∈ X i) (r : ∀ i, ConjugacyRepresentatives (θ i) (X i)) :
    ConjugacyRepresentatives Θ Y where
  count := ∏ i, (r i).count
  rep k := ⟨fun i => ((r i).rep (finPiFinEquiv.symm k i) : G i),
    (hY _).2 fun i => ((r i).rep _).2⟩
  covers y := by
    have h : ∀ i, ∃ k, IsTwistedConjugate ⊤ (θ i) ((r i).rep k : G i) (y.1 i) :=
      fun i => (r i).covers ⟨y.1 i, (hY _).1 y.2 i⟩
    choose κ hκ using h
    refine ⟨finPiFinEquiv κ, (isTwistedConjugate_pi_iff hΘ _ _).2 fun i => ?_⟩
    simpa only [Equiv.symm_apply_apply] using hκ i
  distinct k k' h := by
    apply finPiFinEquiv.symm.injective
    funext i
    exact (r i).distinct _ _ ((isTwistedConjugate_pi_iff hΘ _ _).1 h i)

theorem piConjugacyRepresentatives_rep {Θ : (∀ i, G i) →* ∀ i, G i} {θ : ∀ i, G i →* G i}
    (hΘ : ∀ x i, Θ x i = θ i (x i)) {X : ∀ i, Set (G i)} {Y : Set (∀ i, G i)}
    (hY : ∀ y, y ∈ Y ↔ ∀ i, y i ∈ X i) (r : ∀ i, ConjugacyRepresentatives (θ i) (X i))
    (k : Fin (piConjugacyRepresentatives hΘ hY r).count) (i : Fin m) :
    ((piConjugacyRepresentatives hΘ hY r).rep k : ∀ i, G i) i =
      (r i).rep (finPiFinEquiv.symm k i) := rfl

end Group

section Data

variable {m : ℕ} {G : Fin m → Type*} [∀ i, Group (G i)] {H : Fin m → Type*} [∀ i, Group (H i)]

/-- The product of involutive endomorphisms is involutive. -/
theorem piTwist_involutive {θ : ∀ i, G i →* G i} (hθ : ∀ i c, θ i (θ i c) = c)
    (c : ∀ i, G i) : piTwist θ (piTwist θ c) = c :=
  funext fun i => hθ i (c i)

/-- A point fixed by every factor is fixed by the product. -/
theorem piTwist_fix {θ : ∀ i, G i →* G i} {p : ∀ i, G i} (hp : ∀ i, θ i (p i) = p i) :
    piTwist θ p = p :=
  funext hp

/-- If in each factor the elements commuting with `p i` commute with each other, the same holds
in the product for `p`. -/
theorem pi_commute_of_commute {p : ∀ i, G i}
    (hC : ∀ i, ∀ c d : G i, Commute c (p i) → Commute d (p i) → Commute c d)
    (c d : ∀ i, G i) (hc : Commute c p) (hd : Commute d p) : Commute c d :=
  funext fun i => (hC i (c i) (d i) (congrFun hc.eq i) (congrFun hd.eq i)).eq

/-- If each `j i` maps onto the `θ i`-fixed points, the product map is onto the fixed points of
the product twist. -/
theorem pi_range_of_range {θ : ∀ i, G i →* G i} {j : ∀ i, H i →* G i}
    (hrange : ∀ i, ∀ c, θ i c = c → ∃ u, j i u = c) (c : ∀ i, G i) (hc : piTwist θ c = c) :
    ∃ u, piMapHom j u = c := by
  choose u hu using fun i => hrange i (c i) (congrFun hc i)
  exact ⟨u, funext hu⟩

/-- The image of the product map is fixed by the product twist. -/
theorem piMapHom_fixed {θ : ∀ i, G i →* G i} {j : ∀ i, H i →* G i}
    (hjθ : ∀ i u, θ i (j i u) = j i u) (u : ∀ i, H i) :
    piTwist θ (piMapHom j u) = piMapHom j u :=
  funext fun i => hjθ i (u i)

/-- A product of embeddings is an embedding. -/
theorem isEmbedding_piMapHom [∀ i, TopologicalSpace (G i)] [∀ i, TopologicalSpace (H i)]
    {j : ∀ i, H i →* G i} (hj : ∀ i, IsEmbedding (j i)) : IsEmbedding (piMapHom j) :=
  IsEmbedding.piMap hj

/-- Representatives of the twisted classes of the product fibre, given by the products of the
representatives in the factors. -/
def piFibreRepresentatives (θ : ∀ i, G i →* G i) (p : ∀ i, G i)
    (rD : ∀ i, ConjugacyRepresentatives (θ i) (twistedNormFibre (θ i) (p i))) :
    ConjugacyRepresentatives (piTwist θ) (twistedNormFibre (piTwist θ) p) :=
  piConjugacyRepresentatives (θ := θ) (fun _ _ => rfl) (mem_twistedNormFibre_piTwist θ p) rD

/-- Representatives of the conjugacy classes of the product set of points whose image is
conjugate to `p`, given by the products of the representatives in the factors. -/
def piStableRepresentatives (j : ∀ i, H i →* G i) (p : ∀ i, G i)
    (rU : ∀ i, ConjugacyRepresentatives (MonoidHom.id (H i)) (conjugateStableSet (j i) (p i))) :
    ConjugacyRepresentatives (MonoidHom.id (∀ i, H i)) (conjugateStableSet (piMapHom j) p) :=
  piConjugacyRepresentatives (θ := fun i => MonoidHom.id (H i)) (fun _ _ => rfl)
    (mem_conjugateStableSet_piMapHom j p) rU

/-- The conjugating elements of the product representatives. -/
theorem piStableRepresentatives_conj (j : ∀ i, H i →* G i) (p : ∀ i, G i)
    (rU : ∀ i, ConjugacyRepresentatives (MonoidHom.id (H i)) (conjugateStableSet (j i) (p i)))
    (gU : ∀ i, Fin (rU i).count → G i)
    (hgU : ∀ i l, j i ((rU i).rep l : H i) = (gU i l)⁻¹ * p i * gU i l)
    (l : Fin (piStableRepresentatives j p rU).count) :
    piMapHom j ((piStableRepresentatives j p rU).rep l : ∀ i, H i) =
      (fun i => gU i (finPiFinEquiv.symm l i))⁻¹ * p * fun i => gU i (finPiFinEquiv.symm l i) :=
  funext fun i => hgU i _

/-- A componentwise endomorphism is the product twist of its components. -/
theorem eq_piTwist_of_apply {Θ : (∀ i, G i) →* ∀ i, G i} {θ : ∀ i, G i →* G i}
    (hΘ : ∀ x i, Θ x i = θ i (x i)) : Θ = piTwist θ :=
  MonoidHom.ext fun x => funext (hΘ x)

/-- The component of an element of the twisted centralizer of a componentwise endomorphism. -/
def centralizerComponent {Θ : (∀ i, G i) →* ∀ i, G i} {θ : ∀ i, G i →* G i}
    (hΘ : ∀ x i, Θ x i = θ i (x i)) {δ : ∀ i, G i} (c : twistedCentralizer Θ δ) (i : Fin m) :
    twistedCentralizer (θ i) (δ i) :=
  ⟨(c : ∀ i, G i) i, (mem_twistedCentralizer_piTwist θ δ c).1
    (by rw [← eq_piTwist_of_apply hΘ]; exact c.2) i⟩

/-- A point whose components lie in the twisted centralizers of the components lies in the
twisted centralizer of the componentwise endomorphism. -/
theorem mem_twistedCentralizer_of_components {Θ : (∀ i, G i) →* ∀ i, G i}
    {θ : ∀ i, G i →* G i} (hΘ : ∀ x i, Θ x i = θ i (x i)) {δ : ∀ i, G i} (x : ∀ i, G i)
    (hx : ∀ i, x i ∈ twistedCentralizer (θ i) (δ i)) : x ∈ twistedCentralizer Θ δ := by
  obtain rfl := eq_piTwist_of_apply hΘ
  exact (mem_twistedCentralizer_piTwist θ δ x).2 hx

@[simp] theorem centralizerComponent_coe {Θ : (∀ i, G i) →* ∀ i, G i} {θ : ∀ i, G i →* G i}
    (hΘ : ∀ x i, Θ x i = θ i (x i)) {δ : ∀ i, G i} (c : twistedCentralizer Θ δ) (i : Fin m) :
    (centralizerComponent hΘ c i : G i) = (c : ∀ i, G i) i := rfl

end Data

section Single

variable {X : Type*} [Group X] {Y : Type*} [Group Y]

/-- Elements of the twisted centralizer of a point of the fibre commute with each other. -/
theorem commute_of_mem_twistedCentralizer_fibre {θ : X →* X} {p : X} (hθ : ∀ c, θ (θ c) = c)
    (hp : θ p = p) (hC : ∀ c d : X, Commute c p → Commute d p → Commute c d) {y : X}
    (hy : y ∈ twistedNormFibre θ p) (a b : twistedCentralizer θ y) : Commute a b := by
  have ha := ((mem_twistedCentralizer_iff_of_centralizer_comm θ p hθ hp hC hy a).1 a.2).2
  have hb := ((mem_twistedCentralizer_iff_of_centralizer_comm θ p hθ hp hC hy b).1 b.2).2
  exact Subtype.ext (hC _ _ ha hb).eq

variable [TopologicalSpace X] [IsTopologicalGroup X] [TopologicalSpace Y] [IsTopologicalGroup Y]

/-- Elements of the centralizer of a point of `Y` whose image is conjugate to `p` commute with
each other. -/
theorem commute_of_mem_centralizer_conjugateStable {θ : X →* X} {p : X} {j : Y →* X}
    (hθ : ∀ c, θ (θ c) = c) (hp : θ p = p)
    (hC : ∀ c d : X, Commute c p → Commute d p → Commute c d) (hj : IsEmbedding j)
    (hrange : ∀ c, θ c = c → ∃ u, j u = c) (hjθ : ∀ u, θ (j u) = j u) {y : X}
    (hy : y ∈ twistedNormFibre θ p) {y' : Y} {g : X} (hy' : j y' = g⁻¹ * p * g)
    (a b : twistedCentralizer (MonoidHom.id Y) y') : Commute a b := by
  let e := fibreCentralizerConjEquiv hθ hp hC hy hj hrange hjθ hy'
  have h := (commute_of_mem_twistedCentralizer_fibre hθ hp hC hy (e.symm a) (e.symm b)).map e
  rwa [e.apply_symm_apply, e.apply_symm_apply] at h

end Single

attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace subgroupBorelSpace' subgroupSecondCountable'
  QuotientIntegration.isMulRightInvariant_map transportOrbitSubgroupMeasure_isMulRightInvariant
  transportOrbitSubgroupMeasure_isHaarMeasure

section Invariance

/-- On a commutative group, a right-invariant measure is left-invariant. -/
theorem isMulLeftInvariant_of_commute {K : Type*} [Group K] [MeasurableSpace K] (μ : Measure K)
    [μ.IsMulRightInvariant] (hK : ∀ a b : K, Commute a b) : μ.IsMulLeftInvariant :=
  ⟨fun g => by
    rw [show (fun x : K => g * x) = fun x => x * g from funext fun x => (hK g x).eq]
    exact map_mul_right_eq_self μ g⟩

/-- On a commutative group, a left-invariant measure is right-invariant. -/
theorem isMulRightInvariant_of_commute {K : Type*} [Group K] [MeasurableSpace K] (μ : Measure K)
    [μ.IsMulLeftInvariant] (hK : ∀ a b : K, Commute a b) : μ.IsMulRightInvariant :=
  ⟨fun g => by
    rw [show (fun x : K => x * g) = fun x => g * x from funext fun x => (hK x g).eq]
    exact map_mul_left_eq_self μ g⟩

variable {X : Type*} [Group X] [TopologicalSpace X] [MeasurableSpace X]

/-- Carrying a measure along an equality of subgroups commutes with scaling. -/
theorem transportOrbitSubgroupMeasure_smul {K K' : Subgroup X} (h : K' = K) (μ : Measure K)
    (c : ℝ≥0) :
    transportOrbitSubgroupMeasure h (c • μ) = c • transportOrbitSubgroupMeasure h μ := by
  subst h
  rfl

end Invariance

section Box

variable {m : ℕ} {G : Fin m → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  {H : Fin m → Type*} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  [∀ i, SecondCountableTopology (H i)] [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]

theorem measurable_centralizerComponent {Θ : (∀ i, G i) →* ∀ i, G i} {θ : ∀ i, G i →* G i}
    (hΘ : ∀ x i, Θ x i = θ i (x i)) (δ : ∀ i, G i) (i : Fin m) :
    Measurable fun c : twistedCentralizer Θ δ => centralizerComponent hΘ c i :=
  (((continuous_apply i).comp continuous_subtype_val).subtype_mk _).measurable

/-- Boxes in a product twisted centralizer are measurable. -/
theorem measurableSet_centralizerBox {Θ : (∀ i, G i) →* ∀ i, G i} {θ : ∀ i, G i →* G i}
    (hΘ : ∀ x i, Θ x i = θ i (x i)) (δ : ∀ i, G i) (B : ∀ i, Set (twistedCentralizer (θ i) (δ i)))
    (hB : ∀ i, MeasurableSet (B i)) :
    MeasurableSet {c : twistedCentralizer Θ δ | ∀ i, centralizerComponent hΘ c i ∈ B i} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurable_centralizerComponent hΘ δ i (hB i)

/-- The twisted centralizer of a componentwise endomorphism is the product of the twisted
centralizers of the components, as measurable spaces. -/
def centralizerMeasurableEquiv {Θ : (∀ i, G i) →* ∀ i, G i} {θ : ∀ i, G i →* G i}
    (hΘ : ∀ x i, Θ x i = θ i (x i)) (δ : ∀ i, G i) :
    twistedCentralizer Θ δ ≃ᵐ ∀ i, twistedCentralizer (θ i) (δ i) where
  toFun c i := centralizerComponent hΘ c i
  invFun z := ⟨fun i => (z i : G i), mem_twistedCentralizer_of_components hΘ _ fun i => (z i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr (measurable_centralizerComponent hΘ δ)
  measurable_invFun := (measurable_pi_iff.mpr fun i =>
    measurable_subtype_coe.comp (measurable_pi_apply i)).subtype_mk

@[simp] theorem centralizerMeasurableEquiv_apply {Θ : (∀ i, G i) →* ∀ i, G i}
    {θ : ∀ i, G i →* G i} (hΘ : ∀ x i, Θ x i = θ i (x i)) (δ : ∀ i, G i)
    (c : twistedCentralizer Θ δ) (i : Fin m) :
    centralizerMeasurableEquiv hΘ δ c i = centralizerComponent hΘ c i := rfl

/-- **Uniqueness of product measures on twisted centralizers.** Two measures on the twisted
centralizer of a componentwise endomorphism that give each box the product of the measures of
its sides, for the same σ-finite measures on the factors, are equal. -/
theorem eq_of_centralizerBox {Θ : (∀ i, G i) →* ∀ i, G i} {θ : ∀ i, G i →* G i}
    (hΘ : ∀ x i, Θ x i = θ i (x i)) {δ : ∀ i, G i}
    (mC : ∀ i, Measure (twistedCentralizer (θ i) (δ i))) [∀ i, SigmaFinite (mC i)]
    {M M' : Measure (twistedCentralizer Θ δ)}
    (hM : ∀ B : ∀ i, Set (twistedCentralizer (θ i) (δ i)), (∀ i, MeasurableSet (B i)) →
      M {c | ∀ i, centralizerComponent hΘ c i ∈ B i} = ∏ i, mC i (B i))
    (hM' : ∀ B : ∀ i, Set (twistedCentralizer (θ i) (δ i)), (∀ i, MeasurableSet (B i)) →
      M' {c | ∀ i, centralizerComponent hΘ c i ∈ B i} = ∏ i, mC i (B i)) :
    M = M' := by
  let e := centralizerMeasurableEquiv hΘ δ
  have h : ∀ N : Measure (twistedCentralizer Θ δ),
      (∀ B : ∀ i, Set (twistedCentralizer (θ i) (δ i)), (∀ i, MeasurableSet (B i)) →
        N {c | ∀ i, centralizerComponent hΘ c i ∈ B i} = ∏ i, mC i (B i)) →
      Measure.map e N = Measure.pi mC := by
    intro N hN
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [e.map_apply]
    convert hN s hs using 2
    ext c
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq, e,
      centralizerMeasurableEquiv_apply]
  calc M = Measure.map e.symm (Measure.map e M) := e.map_symm_map.symm
    _ = Measure.map e.symm (Measure.map e M') := by rw [h M hM, h M' hM']
    _ = M' := e.map_symm_map

/-- **Images of product measures.** If a measurable map of product twisted centralizers acts
componentwise by measurable maps, the image of a measure given on boxes by the product of
measures on the factors is given on boxes by the product of the images of these measures. -/
theorem centralizerBox_map {Θ : (∀ i, G i) →* ∀ i, G i} {θ : ∀ i, G i →* G i}
    (hΘ : ∀ x i, Θ x i = θ i (x i)) {δ : ∀ i, G i}
    {Θ' : (∀ i, H i) →* ∀ i, H i} {θ' : ∀ i, H i →* H i}
    (hΘ' : ∀ x i, Θ' x i = θ' i (x i)) {δ' : ∀ i, H i}
    (mC : ∀ i, Measure (twistedCentralizer (θ i) (δ i))) {M : Measure (twistedCentralizer Θ δ)}
    (hM : ∀ B : ∀ i, Set (twistedCentralizer (θ i) (δ i)), (∀ i, MeasurableSet (B i)) →
      M {c | ∀ i, centralizerComponent hΘ c i ∈ B i} = ∏ i, mC i (B i))
    (Φ : twistedCentralizer Θ δ → twistedCentralizer Θ' δ') (hΦ : Measurable Φ)
    (Φi : ∀ i, twistedCentralizer (θ i) (δ i) → twistedCentralizer (θ' i) (δ' i))
    (hΦi : ∀ i, Measurable (Φi i))
    (hcomp : ∀ c i, centralizerComponent hΘ' (Φ c) i = Φi i (centralizerComponent hΘ c i))
    (B : ∀ i, Set (twistedCentralizer (θ' i) (δ' i))) (hB : ∀ i, MeasurableSet (B i)) :
    Measure.map Φ M {c | ∀ i, centralizerComponent hΘ' c i ∈ B i} =
      ∏ i, Measure.map (Φi i) (mC i) (B i) := by
  rw [Measure.map_apply hΦ (measurableSet_centralizerBox hΘ' δ' B hB)]
  have hpre : Φ ⁻¹' {c | ∀ i, centralizerComponent hΘ' c i ∈ B i} =
      {c | ∀ i, centralizerComponent hΘ c i ∈ Φi i ⁻¹' B i} := by
    ext c
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hcomp]
  rw [hpre, hM _ fun i => hΦi i (hB i)]
  exact Finset.prod_congr rfl fun i _ => (Measure.map_apply (hΦi i) (hB i)).symm

end Box

section Main

variable {m : ℕ}
  {G : Fin m → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)] [∀ i, LocallyCompactSpace (G i)]
  [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  {H : Fin m → Type*} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)]
  [∀ i, SecondCountableTopology (H i)] [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]

/-- **Product twisted orbital integrals at one point.** Let `Θ` act componentwise by continuous
endomorphisms `θ i` whose twisted centralizers at `δ i` are commutative. Let `mC i` be right
invariant Haar measures on these centralizers, `νi i` quotient measures compatible with `μ i`
and `mC i`, and `M` a right-invariant measure on the twisted centralizer of `δ` giving each box
the product of the `mC i`-measures of its sides. If `ν` is compatible with the product measure
and `c • M`, then `c` times the twisted orbital integral of `x ↦ ∏ φ i (x i)` for `ν` is the
product of the twisted orbital integrals of the `φ i` for the `νi i`. -/
theorem smul_twistedOrbitalIntegral_pi {Θ : (∀ i, G i) →* ∀ i, G i} {θ : ∀ i, G i →* G i}
    (hΘ : ∀ x i, Θ x i = θ i (x i)) (hθc : ∀ i, Continuous (θ i)) {δ : ∀ i, G i}
    (hcomm : ∀ i (a b : twistedCentralizer (θ i) (δ i)), Commute a b)
    (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure]
    (mC : ∀ i, Measure (twistedCentralizer (θ i) (δ i))) (hmC : ∀ i, (mC i).IsHaarMeasure)
    (hmCR : ∀ i, (mC i).IsMulRightInvariant)
    (νi : ∀ i, Measure (LeftQuotient (twistedCentralizer (θ i) (δ i))))
    (hνi : ∀ i, IsCompatible _ (μ i) (mC i) (νi i))
    (M : Measure (twistedCentralizer Θ δ)) (hMR : M.IsMulRightInvariant)
    (hM : ∀ B : ∀ i, Set (twistedCentralizer (θ i) (δ i)), (∀ i, MeasurableSet (B i)) →
      M {c | ∀ i, centralizerComponent hΘ c i ∈ B i} = ∏ i, mC i (B i))
    (c : ℝ≥0) (ν : Measure (LeftQuotient (twistedCentralizer Θ δ)))
    (hν : IsCompatible _ (Measure.pi μ) (c • M) ν) (φ : ∀ i, G i → ℂ) :
    (c : ℝ) • twistedOrbitalIntegral Θ δ ν (fun x => ∏ i, φ i (x i)) =
      ∏ i, twistedOrbitalIntegral (θ i) (δ i) (νi i) (φ i) := by
  obtain rfl := eq_piTwist_of_apply hΘ
  have _ : ∀ i, SigmaFinite (mC i) := fun i =>
    sigmaFinite_of_isClosed_subgroup (isClosed_twistedCentralizer (θ i) (hθc i) (δ i)) (mC i)
  obtain ⟨M₁, ν₁, hM₁f, hM₁o, hR₁, hc₁, hTO₁, hB₁⟩ :=
    piOrbitalProductConclusion_holds m θ hθc δ μ mC νi hνi
  have hclosed : IsClosed (twistedCentralizer (piTwist θ) δ : Set (∀ i, G i)) :=
    isClosed_twistedCentralizer (piTwist θ) (continuous_piTwist θ hθc) δ
  have hcommP : ∀ a b : twistedCentralizer (piTwist θ) δ, Commute a b := fun a b =>
    Subtype.ext (funext fun i => congrArg Subtype.val
      (hcomm i (piCentralizerEval θ δ a i) (piCentralizerEval θ δ b i)).eq)
  have hL : M₁.IsMulLeftInvariant := isMulLeftInvariant_of_commute M₁ hcommP
  have hH : M₁.IsHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := hM₁f
      toIsMulLeftInvariant := hL
      toIsOpenPosMeasure := hM₁o }
  have hreg : M₁.Regular := regular_of_isClosed_subgroup hclosed M₁
  have hMM : M₁ = M := eq_of_centralizerBox hΘ mC hB₁ hM
  have hν₁ : ν₁ = c • ν := hc₁.eq_smul_of_subgroup_smul hclosed hν (by rw [hMM])
  rw [← hTO₁ φ, hν₁, twistedOrbitalIntegral_smul_measure]

/-- Regrouping a sum over a product system of representatives. -/
theorem sum_prod_finPiFinEquiv {n : Fin m → ℕ} (F : ∀ i, Fin (n i) → ℂ) :
    ∑ k : Fin (∏ i, n i), ∏ i, F i (finPiFinEquiv.symm k i) = ∏ i, ∑ l, F i l := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Fintype.sum_equiv finPiFinEquiv.symm _ _ fun _ => rfl

/-- **Stable matching on finite products.** For finitely many local data `(G i, θ i, p i, H i,
j i)` with continuous `θ i` and two-sided Haar measures `mG i` and `mG' i`, if `φ i` and `f i`
match stably for every `i`, then `x ↦ ∏ φ i (x i)` and `u ↦ ∏ f i (u i)` match stably for the
product data, the product base point, the product systems of representatives and the product
measures. -/
theorem isStableFibreMatching_pi {θ : ∀ i, G i →* G i} {p : ∀ i, G i} {j : ∀ i, H i →* G i}
    (hθc : ∀ i, Continuous (θ i)) (hθ : ∀ i c, θ i (θ i c) = c) (hp : ∀ i, θ i (p i) = p i)
    (hC : ∀ i, ∀ c d : G i, Commute c (p i) → Commute d (p i) → Commute c d)
    (hj : ∀ i, IsEmbedding (j i)) (hrange : ∀ i, ∀ c, θ i c = c → ∃ u, j i u = c)
    (hjθ : ∀ i u, θ i (j i u) = j i u)
    {y₀ : ∀ i, G i} (hy₀ : ∀ i, y₀ i ∈ twistedNormFibre (θ i) (p i))
    (rD : ∀ i, ConjugacyRepresentatives (θ i) (twistedNormFibre (θ i) (p i)))
    (rU : ∀ i, ConjugacyRepresentatives (MonoidHom.id (H i)) (conjugateStableSet (j i) (p i)))
    (gU : ∀ i, Fin (rU i).count → G i)
    (hgU : ∀ i l, j i ((rU i).rep l : H i) = (gU i l)⁻¹ * p i * gU i l)
    (mG : ∀ i, Measure (G i)) [∀ i, (mG i).IsHaarMeasure] [∀ i, (mG i).IsMulRightInvariant]
    (mG' : ∀ i, Measure (H i)) [∀ i, (mG' i).IsHaarMeasure] [∀ i, (mG' i).IsMulRightInvariant]
    (φ : ∀ i, G i → ℂ) (f : ∀ i, H i → ℂ)
    (h : ∀ i, IsStableFibreMatching (hθ i) (hp i) (hC i) (hj i) (hrange i) (hjθ i) (hy₀ i)
      (rD i) (rU i) (gU i) (hgU i) (mG i) (mG' i) (φ i) (f i)) :
    IsStableFibreMatching (piTwist_involutive hθ) (piTwist_fix hp) (pi_commute_of_commute hC)
      (isEmbedding_piMapHom hj) (pi_range_of_range hrange) (piMapHom_fixed hjθ)
      ((mem_twistedNormFibre_piTwist θ p y₀).2 hy₀) (piFibreRepresentatives θ p rD)
      (piStableRepresentatives j p rU) (fun l i => gU i (finPiFinEquiv.symm l i))
      (piStableRepresentatives_conj j p rU gU hgU) (Measure.pi mG) (Measure.pi mG')
      (fun x => ∏ i, φ i (x i)) (fun u => ∏ i, f i (u i)) := by
  classical
  intro mC _ _ ν ν' hν hν'
  have hY₀ := (mem_twistedNormFibre_piTwist θ p y₀).2 hy₀
  have _ : ∀ i, (mG i).Regular := fun i =>
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have _ : ∀ i, (mG' i).Regular := fun i =>
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  -- Haar measures on the factor centralizers at the base point
  have hZcl : ∀ i, IsClosed (twistedCentralizer (θ i) (y₀ i) : Set (G i)) := fun i =>
    isClosed_twistedCentralizer (θ i) (hθc i) (y₀ i)
  have _ : ∀ i, LocallyCompactSpace (twistedCentralizer (θ i) (y₀ i)) := fun i =>
    (hZcl i).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hcomm₀ : ∀ i (a b : twistedCentralizer (θ i) (y₀ i)), Commute a b := fun i =>
    commute_of_mem_twistedCentralizer_fibre (hθ i) (hp i) (hC i) (hy₀ i)
  obtain ⟨mC₀, hmC₀⟩ : ∃ mC₀ : ∀ i, Measure (twistedCentralizer (θ i) (y₀ i)),
      ∀ i, (mC₀ i).IsHaarMeasure := ⟨fun _ => Measure.haar, fun _ => inferInstance⟩
  have hmC₀R : ∀ i, (mC₀ i).IsMulRightInvariant := fun i =>
    isMulRightInvariant_of_commute _ (hcomm₀ i)
  have _ : ∀ i, (mC₀ i).Regular := fun i => regular_of_isClosed_subgroup (hZcl i) _
  -- the product measure at the base point, and the scale of `mC`
  have hex₀ : ∀ i, ∃ ν₀ : Measure (LeftQuotient (twistedCentralizer (θ i) (y₀ i))),
      IsCompatible _ (mG i) (mC₀ i) ν₀ := fun i =>
    compatibleMeasureExists _ (hZcl i) (mG i) (mC₀ i)
  choose ν₀ hν₀ using hex₀
  obtain ⟨M₀, -, hM₀f, hM₀o, hR₀, -, -, hB₀⟩ :=
    piOrbitalProductConclusion_holds m θ hθc y₀ mG mC₀ ν₀ hν₀
  have hY₀cl : IsClosed (twistedCentralizer (piTwist θ) y₀ : Set (∀ i, G i)) :=
    isClosed_twistedCentralizer (piTwist θ) (continuous_piTwist θ hθc) y₀
  have _ : LocallyCompactSpace (twistedCentralizer (piTwist θ) y₀) :=
    hY₀cl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨c, hc0, hc⟩ := exists_eq_smul_of_isMulRightInvariant M₀ mC
  have hB₀' : ∀ B : ∀ i, Set (twistedCentralizer (θ i) (y₀ i)), (∀ i, MeasurableSet (B i)) →
      M₀ {x | ∀ i, centralizerComponent (θ := θ) (fun _ _ => rfl) x i ∈ B i} =
        ∏ i, mC₀ i (B i) := hB₀
  -- factor quotient measures on the division side
  have hZD : ∀ i (k : Fin (rD i).count), twistedCentralizer (θ i) ((rD i).rep k : G i) =
      twistedCentralizer (θ i) (y₀ i) := fun i k =>
    twistedCentralizer_eq_of_mem_twistedNormFibre (hθ i) (hp i) (hC i) ((rD i).rep k).2 (hy₀ i)
  have _ : ∀ i k, (transportOrbitSubgroupMeasure (hZD i k) (mC₀ i)).Regular := fun i k =>
    transportOrbitSubgroupMeasure_regular _ _
  have hexD : ∀ i (k : Fin (rD i).count),
      ∃ ν₁ : Measure (LeftQuotient (twistedCentralizer (θ i) ((rD i).rep k : G i))),
        IsCompatible _ (mG i) (transportOrbitSubgroupMeasure (hZD i k) (mC₀ i)) ν₁ :=
    fun i k => compatibleMeasureExists _ (isClosed_twistedCentralizer (θ i) (hθc i) _) (mG i) _
  choose νD hνD using hexD
  -- factor quotient measures on the unitary side
  let Φ : ∀ i (l : Fin (rU i).count), twistedCentralizer (θ i) (y₀ i) ≃ₜ*
      twistedCentralizer (MonoidHom.id (H i)) ((rU i).rep l : H i) := fun i l =>
    fibreCentralizerConjEquiv (hθ i) (hp i) (hC i) (hy₀ i) (hj i) (hrange i) (hjθ i) (hgU i l)
  have hmCU : ∀ i l, (Measure.map (Φ i l) (mC₀ i)).IsHaarMeasure := fun _ _ => inferInstance
  have _ : ∀ i l, (Measure.map (Φ i l) (mC₀ i)).Regular := fun i l =>
    regular_of_isClosed_subgroup
      (isClosed_twistedCentralizer (MonoidHom.id (H i)) continuous_id _) _
  have hexU : ∀ i (l : Fin (rU i).count),
      ∃ ν₁ : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id (H i)) ((rU i).rep l : H i))),
        IsCompatible _ (mG' i) (Measure.map (Φ i l) (mC₀ i)) ν₁ := fun i l =>
    compatibleMeasureExists _ (isClosed_twistedCentralizer (MonoidHom.id (H i)) continuous_id _)
      (mG' i) _
  choose νU hνU using hexU
  -- the factor matchings
  have hfac : ∀ i, ∑ k, twistedOrbitalIntegral (θ i) ((rD i).rep k : G i) (νD i k) (φ i) =
      ∑ l, twistedOrbitalIntegral (MonoidHom.id (H i)) ((rU i).rep l : H i) (νU i l) (f i) :=
    fun i => h i (mC₀ i) (νD i) (νU i) (hνD i) (hνU i)
  -- the division side, one product representative at a time
  have hD : ∀ k, (c : ℝ) • twistedOrbitalIntegral (piTwist θ)
      ((piFibreRepresentatives θ p rD).rep k : ∀ i, G i) (ν k) (fun x => ∏ i, φ i (x i)) =
      ∏ i, twistedOrbitalIntegral (θ i) ((rD i).rep (finPiFinEquiv.symm k i) : G i)
        (νD i (finPiFinEquiv.symm k i)) (φ i) := by
    intro k
    have hZk := twistedCentralizer_eq_of_mem_twistedNormFibre (piTwist_involutive hθ)
      (piTwist_fix hp) (pi_commute_of_commute hC) ((piFibreRepresentatives θ p rD).rep k).2 hY₀
    have _ := hR₀
    refine smul_twistedOrbitalIntegral_pi (θ := θ) (fun _ _ => rfl) hθc
      (fun i => commute_of_mem_twistedCentralizer_fibre (hθ i) (hp i) (hC i)
        ((rD i).rep (finPiFinEquiv.symm k i)).2) mG
      (fun i => transportOrbitSubgroupMeasure (hZD i (finPiFinEquiv.symm k i)) (mC₀ i))
      (fun i => transportOrbitSubgroupMeasure_isHaarMeasure _ _)
      (fun i => transportOrbitSubgroupMeasure_isMulRightInvariant _ _)
      (fun i => νD i (finPiFinEquiv.symm k i)) (fun i => hνD i _)
      (transportOrbitSubgroupMeasure hZk M₀)
      (transportOrbitSubgroupMeasure_isMulRightInvariant _ _) ?_ c (ν k) ?_ φ
    · intro B hB
      simp only [transportOrbitSubgroupMeasure_eq_map]
      exact centralizerBox_map (fun _ _ => rfl) (fun _ _ => rfl) mC₀ hB₀' _
        measurable_subtype_coe.subtype_mk _ (fun _ => measurable_subtype_coe.subtype_mk)
        (fun _ _ => rfl) B hB
    · refine isCompatible_of_measure_eq ?_ (hν k)
      rw [hc, transportOrbitSubgroupMeasure_smul]
  -- the unitary side, one product representative at a time
  have hU : ∀ l, (c : ℝ) • twistedOrbitalIntegral (MonoidHom.id (∀ i, H i))
      ((piStableRepresentatives j p rU).rep l : ∀ i, H i) (ν' l) (fun u => ∏ i, f i (u i)) =
      ∏ i, twistedOrbitalIntegral (MonoidHom.id (H i))
        ((rU i).rep (finPiFinEquiv.symm l i) : H i) (νU i (finPiFinEquiv.symm l i)) (f i) := by
    intro l
    let ΦP := fibreCentralizerConjEquiv (piTwist_involutive hθ) (piTwist_fix hp)
      (pi_commute_of_commute hC) hY₀ (isEmbedding_piMapHom hj) (pi_range_of_range hrange)
      (piMapHom_fixed hjθ) (piStableRepresentatives_conj j p rU gU hgU l)
    have _ := hR₀
    refine smul_twistedOrbitalIntegral_pi (θ := fun i => MonoidHom.id (H i)) (fun _ _ => rfl)
      (fun _ => continuous_id)
      (fun i => commute_of_mem_centralizer_conjugateStable (hθ i) (hp i) (hC i) (hj i)
        (hrange i) (hjθ i) (hy₀ i) (hgU i (finPiFinEquiv.symm l i))) mG'
      (fun i => Measure.map (Φ i (finPiFinEquiv.symm l i)) (mC₀ i)) (fun i => hmCU i _)
      (fun i => QuotientIntegration.isMulRightInvariant_map _ _)
      (fun i => νU i (finPiFinEquiv.symm l i)) (fun i => hνU i _)
      (Measure.map ΦP M₀) (QuotientIntegration.isMulRightInvariant_map _ _) ?_ c (ν' l) ?_ f
    · intro B hB
      refine centralizerBox_map (fun _ _ => rfl) (fun _ _ => rfl) mC₀ hB₀' ΦP
        ΦP.continuous.measurable (fun i => Φ i (finPiFinEquiv.symm l i))
        (fun i => (Φ i _).continuous.measurable) ?_ B hB
      intro x i
      apply Subtype.ext
      apply (hj i).injective
      have h1 := congrFun (fibreCentralizerConjEquiv_apply (piTwist_involutive hθ)
        (piTwist_fix hp) (pi_commute_of_commute hC) hY₀ (isEmbedding_piMapHom hj)
        (pi_range_of_range hrange) (piMapHom_fixed hjθ)
        (piStableRepresentatives_conj j p rU gU hgU l) x) i
      have h2 := fibreCentralizerConjEquiv_apply (hθ i) (hp i) (hC i) (hy₀ i) (hj i) (hrange i)
        (hjθ i) (hgU i (finPiFinEquiv.symm l i)) (centralizerComponent (θ := θ)
          (fun _ _ => rfl) x i)
      exact h1.trans h2.symm
    · refine isCompatible_of_measure_eq ?_ (hν' l)
      rw [hc, MeasureTheory.Measure.map_smul]
      exact ΦP.continuous.measurable.aemeasurable
  -- assembling
  have hc' : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hc0
  apply smul_right_injective ℂ hc'
  simp only [Finset.smul_sum]
  change ∑ k, (c : ℝ) • twistedOrbitalIntegral (piTwist θ)
      ((piFibreRepresentatives θ p rD).rep k : ∀ i, G i) (ν k) (fun x => ∏ i, φ i (x i)) =
    ∑ l, (c : ℝ) • twistedOrbitalIntegral (MonoidHom.id (∀ i, H i))
      ((piStableRepresentatives j p rU).rep l : ∀ i, H i) (ν' l) (fun u => ∏ i, f i (u i))
  simp only [hD, hU]
  exact (sum_prod_finPiFinEquiv fun i k => twistedOrbitalIntegral (θ i) ((rD i).rep k : G i)
      (νD i k) (φ i)).trans ((Finset.prod_congr rfl fun i _ => hfac i).trans
    (sum_prod_finPiFinEquiv fun i l => twistedOrbitalIntegral (MonoidHom.id (H i))
      ((rU i).rep l : H i) (νU i l) (f i)).symm)

end Main

end Langlands.Shimura.HarrisClozel
