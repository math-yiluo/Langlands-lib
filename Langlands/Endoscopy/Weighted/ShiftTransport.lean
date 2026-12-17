import Langlands.Endoscopy.Weighted.OrbitalGerm
import Langlands.Endoscopy.Weighted.ShiftCentralizer
import Langlands.Endoscopy.Weighted.LogGerm.TwistPullback
import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent
import Langlands.Endoscopy.TwistedSpaceChart
import Mathlib.GroupTheory.Index
import Mathlib.Topology.LocallyConstant.Basic

/-! # Orbital quotients, local support and central translation -/

noncomputable section
open Filter Topology
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted

universe u v w t r s

variable {A B : Tests.{u,v}} {C : Type w} {Y : Type t}

/-- Regular indices near a class, in the topology of semisimple invariants. -/
def classFilter {X : Type*} [TopologicalSpace C] (inv : X → C) (c : C) : Filter X :=
  comap inv (𝓝 c)

/-- The semisimple invariant of every nonzero term is the image of the stable invariant. -/
def MatchedInvariants (m : Matching A B) (p : A.Index → Y) (q : B.Index → C) (d : C → Y) : Prop :=
  ∀ j : m.regular, ∀ i ∈ (m.coeff j).support, p i = d (q j.val)

/-- Even when the corresponding geometric class has no rational points, all the
terms of nearby rows have nearby semisimple invariant. -/
theorem rowsNear_of_invariants [TopologicalSpace C] [TopologicalSpace Y]
    {m : Matching A B} {p : A.Index → Y} {q : B.Index → C} {d : C → Y}
    (hm : MatchedInvariants m p q d) (hd : Continuous d) (c : C) :
    RowsNear m (classFilter p (d c)) (classFilter q c) := by
  intro U hU
  obtain ⟨V, hV, hsub⟩ := mem_comap.mp hU
  have h : d ⁻¹' V ∈ 𝓝 c := hd.continuousAt hV
  filter_upwards [preimage_mem_comap (m := q) h] with j hj hreg i hi
  apply hsub
  change p i ∈ V
  rw [hm ⟨j, hreg⟩ i hi]
  exact hj

/-- An open basis for these filters gives local detection from dense detection. -/
theorem detects_of_invariants [TopologicalSpace C] [TopologicalSpace B.Index]
    (hD : DenseDetectionStatement.{u,v}) (m : Matching A B) {q : B.Index → C}
    (hq : Continuous q) (he : ∀ f : B.Q, Continuous fun j => B.eval j f)
    (hr : Dense m.regular) (c : C) : Detects B (classFilter q c) m.regular := by
  refine hD B (classFilter q c) ?_ he m.regular hr
  intro U hU
  obtain ⟨V, hV, hsub⟩ := mem_comap.mp hU
  obtain ⟨W, hWV, hW, hc⟩ := mem_nhds_iff.mp hV
  exact ⟨q ⁻¹' W, preimage_mem_comap (hW.mem_nhds hc), hW.preimage hq,
    (Set.preimage_mono hWV).trans hsub⟩

/-- Raw test translation and its action on the chosen orbital representatives.
The nonzero factors allow for changing a representative in a twisted orbit. -/
structure OrbitalTranslation (A : Tests.{u,v}) where
  test : A.Test →ₗ[ℂ] A.Test
  index : Equiv.Perm A.Index
  factor : A.Index → ℂˣ
  orbital : ∀ i f, A.orbital i (test f) = (factor i : ℂ) * A.orbital (index i) f

namespace OrbitalTranslation

variable (a : OrbitalTranslation A)

/-- Descent of raw test translation in the fixed Haar frame. -/
def onTests : A.Q →ₗ[ℂ] A.Q := A.kernel.liftQ (A.classOf.comp a.test) (by
  intro f hf
  change A.classOf (a.test f) = 0
  rw [← LinearMap.mem_ker, A.ker_classOf, Tests.kernel, Submodule.mem_iInf]
  rw [Tests.kernel, Submodule.mem_iInf] at hf
  intro i
  rw [LinearMap.mem_ker, a.orbital, show A.orbital (a.index i) f = 0 from hf _, mul_zero])

/-- Translation of a distribution is the transpose of pullback on test functions. -/
def onDist : Dist A →ₗ[ℂ] Dist A := a.onTests.dualMap

theorem eval_onTests (i : A.Index) (f : A.Q) :
    A.eval i (a.onTests f) = (a.factor i : ℂ) * A.eval (a.index i) f := by
  obtain ⟨g, rfl⟩ := A.kernel.mkQ_surjective f
  exact a.orbital i g

theorem onTests_withMeasure (f : A.Test) (μ : A.haar.Line) :
    a.onTests (A.withMeasure f μ) = A.withMeasure (a.test f) μ := by
  rw [Tests.withMeasure, Tests.withMeasure, map_smul]
  rfl

/-- The image of the local dual lies in the local dual at the translated class. -/
theorem onDist_local [TopologicalSpace C] {p : A.Index → C} {σ : C → C}
    (hs : Continuous σ) (hp : ∀ i, p (a.index i) = σ (p i)) (c : C)
    {δ : Dist A} (hδ : δ ∈ geometricAt A (classFilter p c)) :
    a.onDist δ ∈ geometricAt A (classFilter p (σ c)) := by
  rw [geometricAt, Submodule.mem_dualAnnihilator] at hδ ⊢
  intro f hf
  apply hδ (a.onTests f)
  change ∀ᶠ i in classFilter p c, A.eval i (a.onTests f) = 0
  change ∀ᶠ i in classFilter p (σ c), A.eval i f = 0 at hf
  obtain ⟨U, hU, hsub⟩ := mem_comap.mp hf
  have h : σ ⁻¹' U ∈ 𝓝 c := hs.continuousAt hU
  filter_upwards [preimage_mem_comap (m := p) h] with i hi
  have hi' : p (a.index i) ∈ U := by rw [hp]; exact hi
  rw [a.eval_onTests, show A.eval (a.index i) f = 0 from hsub hi', mul_zero]

end OrbitalTranslation

/-- The row law with the representative factors on both sides. The common
character accounts for a possible auxiliary central character. -/
def TranslatedRows (m : Matching A B) (a : OrbitalTranslation A) (b : OrbitalTranslation B)
    (χ : ℂˣ) : Prop :=
  ∀ j : m.regular, ∃ hj : b.index j.val ∈ m.regular, ∀ i,
    (b.factor j.val : ℂ) * m.coeff ⟨b.index j.val, hj⟩ (a.index i) =
      (χ : ℂ) * m.coeff j i * (a.factor i : ℂ)

/-- With trivial common multiplier, the two transposes commute on the entire dual. -/
theorem TranslatedRows.dualMap [TopologicalSpace B.Index]
    {m : Matching A B} {a : OrbitalTranslation A} {b : OrbitalTranslation B}
    (h : TranslatedRows m a b 1) (hd : Dense m.regular)
    (he : ∀ f : B.Q, Continuous fun j => B.eval j f)
    {T : A.Q →ₗ[ℂ] B.Q} (hT : m.IsTransfer T) (δ : Dist B) :
    T.dualMap (b.onDist δ) = a.onDist (T.dualMap δ) := by
  apply LinearMap.ext
  intro x
  change δ (b.onTests (T x)) = δ (T (a.onTests x))
  congr 1
  apply (orbitalQuotient B).2
  suffices (fun j => B.eval j (b.onTests (T x))) = (fun j => B.eval j (T (a.onTests x))) from
    congrFun this
  apply Continuous.ext_on hd (he _) (he _)
  intro j hj
  obtain ⟨f, rfl⟩ := A.kernel.mkQ_surjective x
  obtain ⟨hj', hc⟩ := h ⟨j, hj⟩
  change B.eval j (b.onTests (T (A.classOf f))) = B.eval j (T (A.classOf (a.test f)))
  rw [b.eval_onTests, hT f ⟨_, hj'⟩, hT (a.test f) ⟨j, hj⟩]
  simp only [Matching.row, Finsupp.linearCombination_apply, Finsupp.sum,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  simp only [Units.val_one, one_mul] at hc
  symm
  apply Finset.sum_equiv a.index
  · intro i
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    constructor
    · intro hi
      have hn := mul_ne_zero hi (a.factor i).ne_zero
      rw [← hc i] at hn
      exact (mul_ne_zero_iff.mp hn).2
    · intro hi
      have hn := mul_ne_zero (b.factor j).ne_zero hi
      rw [hc i] at hn
      exact (mul_ne_zero_iff.mp hn).1
  · intro i _
    rw [a.orbital, ← mul_assoc, ← mul_assoc, hc i]

/-- Near one transfer commutes with the shifts. For a fixed geometric distribution
the translated support becomes equisingular in general position. -/
def GeometricShifts {F : Type r} [Field F] [TopologicalSpace F] {I J : Type} [Fintype I]
    (S : Finset (I → ℤ)) (D : J → I → ℤ) (T : A.Q →ₗ[ℂ] B.Q)
    (L' : C → Filter B.Index) (equi : C → Prop) (shift : Torus F I → Dist A →ₗ[ℂ] Dist A)
    (shift' : Torus F J → Dist B →ₗ[ℂ] Dist B) : Prop :=
  (∀ᶠ x in 𝓝 1, ∀ δ : Dist B,
    T.dualMap (shift' (torusMap D x) δ) = shift x (T.dualMap δ)) ∧
  ∀ δ ∈ geometric B L', ∀ᶠ x in 𝓝 (1 : Torus F I), (∀ α ∈ S, eval α x ≠ 1) →
    shift' (torusMap D x) δ ∈ geometric B (fun c : {c // equi c} => L' c.val)

theorem GeometricShifts.eventually {F : Type r} [Field F] [TopologicalSpace F]
    {I J : Type} [Fintype I] {S : Finset (I → ℤ)} {D : J → I → ℤ} {T : A.Q →ₗ[ℂ] B.Q}
    {L' : C → Filter B.Index} {equi : C → Prop} {shift : Torus F I → Dist A →ₗ[ℂ] Dist A}
    {shift' : Torus F J → Dist B →ₗ[ℂ] Dist B}
    (h : GeometricShifts S D T L' equi shift shift') {δ : Dist B} (hδ : δ ∈ geometric B L') :
    ∀ᶠ x in 𝓝 (1 : Torus F I), (∀ α ∈ S, eval α x ≠ 1) →
      shift' (torusMap D x) δ ∈ geometric B (fun c : {c // equi c} => L' c.val) ∧
      T.dualMap (shift' (torusMap D x) δ) = shift x (T.dualMap δ) := by
  filter_upwards [h.1, h.2 δ hδ] with x hcomm hgeo hx
  exact ⟨hgeo hx, hcomm δ⟩

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme

/-- Passage from translated regular rows and weight spaces to stable geometric
distributions, on each pair of corresponding semisimple supports. -/
def ShiftTransportStatement : Prop :=
  DenseDetectionStatement.{u,v} → ShiftCentralizerStatement.{r,s,w} →
  ∀ (A B : Tests.{u,v}) (m : Matching A B) (T : A.Q →ₗ[ℂ] B.Q), m.IsTransfer T →
  ∀ [TopologicalSpace B.Index], Dense m.regular →
    (∀ f : B.Q, Continuous fun j => B.eval j f) →
  ∀ (C : Type w) (Y : Type t) [TopologicalSpace C] [TopologicalSpace Y]
    (p : A.Index → Y) (q : B.Index → C) (d : C → Y), Continuous q → Continuous d →
    MatchedInvariants m p q d →
  ∀ (F : Type r) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I J : Type) [Fintype I] [Fintype J]
    (S : Finset (I → ℤ)) (D : J → I → ℤ) (a : Torus F I → OrbitalTranslation A)
    (b : Torus F J → OrbitalTranslation B) (σ : Torus F J → C → C)
    (χ : Torus F I →* ℂˣ), IsLocallyConstant χ →
    (∀ᶠ x in 𝓝 1, TranslatedRows m (a x) (b (torusMap D x)) (χ x)) →
    (∀ x, Continuous (σ x)) → (∀ x j, q ((b x).index j) = σ x (q j)) →
  ∀ (K : Type s) [Field K] [CharZero K] (emb : F →+* K)
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (M : SubgroupFunctor G), M.IsClosedRepresentable →
    ∀ (y : C → (G ≅ G)) (z : Torus F I → (G ≅ G)), ShiftWeights emb M y z S →
    ShiftRepresentatives M y z (fun x => σ (torusMap D x)) →
    (∀ c, RowsNear m (classFilter p (d c)) (classFilter q c) ∧
      Detects B (classFilter q c) m.regular) ∧
    GeometricShifts S D T (classFilter q) (fun c => Equisingular M (y c))
      (fun x => (a x).onDist) (fun x => (b x).onDist)

section Unramified

variable {G H X Z : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {P : TwistedSpace G X} {Q : TwistedSpace H Z}

/-- A character trivial on the chosen open subgroup and its extension to the twisted space. -/
structure UnramifiedLift (P : TwistedSpace G X) where
  K : Subgroup G
  open_one : (K : Set G) ∈ 𝓝 (1 : G)
  char : G →* ℂˣ
  trivial : ∀ g ∈ K, char g = 1
  lift : X → ℂˣ
  left : ∀ g x, lift (P.left g x) = char g * lift x

omit [TopologicalSpace G] in
/-- Simultaneous translation by a central element does not change the twist. -/
theorem ad_central_left (P : TwistedSpace G X) (x : X) {z : G} (hz : z ∈ Subgroup.center G) :
    P.ad (P.left z x) = P.ad x := by
  rw [P.ad_left]
  ext g
  change z * P.ad x g * z⁻¹ = P.ad x g
  rw [← Subgroup.mem_center_iff.mp hz _, mul_inv_cancel_right]

/-- A presentation of the zero-extended row coefficient in a fixed diagram.
The root factors and inverse pairing are evaluated on the adjoint parameter.
`neutral` gives the rational points of the connected centralizer. -/
structure UnramifiedCoefficient (P : TwistedSpace G X) (Q : TwistedSpace H Z)
    (D : Type*) (ω : G →* ℂˣ) where
  source : UnramifiedLift P
  target : UnramifiedLift Q
  diagram : D → Z → X → Prop
  adjointFactor : D → (G ≃* G) → ℂˣ
  neutral : (G ≃* G) → Subgroup G
  scale : ℂˣ
  value : Z → X → ℂ
  index_spec : ∀ d δ γ, diagram d δ γ → neutral (P.ad γ) ≤ P.centralizer γ ∧
    (neutral (P.ad γ)).relIndex (P.centralizer γ) ≠ 0
  formula : ∀ d δ γ, diagram d δ γ → value δ γ =
    (scale : ℂ) * (adjointFactor d (P.ad γ) : ℂ) * (source.lift γ : ℂ) /
      (target.lift δ : ℂ) * (((neutral (P.ad γ)).relIndex (P.centralizer γ) : ℂ)⁻¹)
  off : ∀ δ γ, (¬ ∃ d, diagram d δ γ) → value δ γ = 0
  conjugate : ∀ δ γ g, value δ (P.conj g γ) = (ω g : ℂ) * value δ γ

variable {D : Type*} {ω : G →* ℂˣ} (U : UnramifiedCoefficient P Q D ω)

/-- The nonzero terms are exactly the pairs admitting diagrams. -/
theorem UnramifiedCoefficient.value_ne_zero_iff (δ : Z) (γ : X) :
    U.value δ γ ≠ 0 ↔ ∃ d, U.diagram d δ γ := by
  refine ⟨fun h => Classical.byContradiction fun h' => h (U.off _ _ h'), ?_⟩
  rintro ⟨d, h⟩
  rw [U.formula d _ _ h]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero U.scale.ne_zero
    (U.adjointFactor d (P.ad γ)).ne_zero) (U.source.lift γ).ne_zero)
    (U.target.lift δ).ne_zero) (inv_ne_zero (Nat.cast_ne_zero.mpr (U.index_spec _ _ _ h).2))

/-- A comparison of invariants for diagrams gives the support condition on matching rows. -/
theorem UnramifiedCoefficient.matchedInvariants
    (m : Matching A B) (p : A.Index → X) (q : B.Index → Z)
    (hval : ∀ j : m.regular, ∀ i, m.coeff j i = U.value (q j.val) (p i))
    (s : A.Index → Y) (t : B.Index → C) (d : C → Y)
    (hd : ∀ j : m.regular, ∀ i k, U.diagram k (q j.val) (p i) → s i = d (t j.val)) :
    MatchedInvariants m s t d := by
  intro j i hi
  rw [Finsupp.mem_support_iff, hval, U.value_ne_zero_iff] at hi
  obtain ⟨k, hk⟩ := hi
  exact hd j i k hk

/-- For corresponding compact central shifts the determinant, full centralizer,
index, adjoint factors and both extended characters give the same coefficient. -/
theorem UnramifiedCoefficient.central {z : G} {z' : H} (hz : z ∈ Subgroup.center G)
    (hk : z ∈ U.source.K) (hk' : z' ∈ U.target.K) (δ : Z) (γ : X)
    (hd : ∀ d, U.diagram d (Q.left z' δ) (P.left z γ) ↔ U.diagram d δ γ) :
    U.value (Q.left z' δ) (P.left z γ) = U.value δ γ := by
  by_cases h : ∃ d, U.diagram d δ γ
  · obtain ⟨d, h⟩ := h
    have he := ad_central_left P γ hz
    have hc : P.centralizer (P.left z γ) = P.centralizer γ := by
      ext g
      rw [P.mem_centralizer_iff_ad_eq, P.mem_centralizer_iff_ad_eq, he]
    rw [U.formula d _ _ ((hd d).mpr h), U.formula d _ _ h, he, hc,
      U.source.left, U.target.left, U.source.trivial _ hk, U.target.trivial _ hk', one_mul, one_mul]
  · rw [U.off _ _ (by rintro ⟨d, h'⟩; exact h ⟨d, (hd d).mp h'⟩), U.off _ _ h]

variable {R : Type*} [Group R] [TopologicalSpace R]

/-- A sufficient condition for the near-one row law. Use full regular points
on the stable side, allowing a change of rational representative on the source. -/
theorem UnramifiedCoefficient.translatedRows
    (m : Matching A B) (p : A.Index → X) (q : B.Index → Z)
    (hval : ∀ j : m.regular, ∀ i, m.coeff j i = U.value (q j.val) (p i))
    (a : R → OrbitalTranslation A) (b : R → OrbitalTranslation B)
    (z : R →* G) (z' : R →* H) (hz : Continuous z) (hz' : Continuous z')
    (hc : ∀ x, z x ∈ Subgroup.center G)
    (hd : ∀ x d δ γ, U.diagram d (Q.left (z' x) δ) (P.left (z x) γ) ↔ U.diagram d δ γ)
    (ha : ∀ x i, ∃ g, p ((a x).index i) = P.conj g (P.left (z x) (p i)) ∧
      (a x).factor i = ω g)
    (hb : ∀ x (j : m.regular), (b x).index j.val ∈ m.regular ∧
      q ((b x).index j.val) = Q.left (z' x) (q j.val) ∧ (b x).factor j.val = 1) :
    ∀ᶠ x in 𝓝 1, TranslatedRows m (a x) (b x) 1 := by
  have hK : ∀ᶠ x in 𝓝 1, z x ∈ U.source.K :=
    hz.continuousAt (by rw [map_one]; exact U.source.open_one)
  have hK' : ∀ᶠ x in 𝓝 1, z' x ∈ U.target.K :=
    hz'.continuousAt (by rw [map_one]; exact U.target.open_one)
  filter_upwards [hK, hK'] with x hx hx' j
  obtain ⟨hj, hq, hf⟩ := hb x j
  refine ⟨hj, fun i => ?_⟩
  obtain ⟨g, hp, hg⟩ := ha x i
  rw [hval, hval, hp, hg, hf, hq, U.conjugate, U.central (hc x) hx hx' _ _ (hd x · _ _),
    Units.val_one, one_mul, one_mul, mul_comm]

end Unramified

end Langlands.Endoscopy.Weighted
