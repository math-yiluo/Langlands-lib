import Langlands.Global.AdelicSelfWeylParameters
import Langlands.Global.AdelicRelativeSpectralTransformLift
import Langlands.Global.AdelicRelativeWavePacketAssociationReduction
import Langlands.Global.LocalWavePacketMainTermWeylSets
import Langlands.Global.ImaginaryIntertwiningExistenceProof

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions

local notation "X₁" => (Fin 1 → ℝ)

/-- The two coordinate actions on the relative spectral line. -/
def lineAction : Bool → X₁ → X₁
  | false => id
  | true => Neg.neg

theorem measurePreserving_lineAction (b : Bool) :
    MeasurePreserving (lineAction b) volume volume := by
  cases b
  · exact MeasurePreserving.id _
  · exact Measure.measurePreserving_neg _

private theorem line_sign {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] V) (E : X₁ →ₗ[ℝ] V) (hE : Function.Injective E)
    (hL : ∃ k : ℕ, 0 < k ∧ L ^ k = 1) (hs : ∀ x, ∃ y, L (E x) = E y) :
    (∀ x, L (E x) = E x) ∨ ∀ x, L (E x) = E (-x) := by
  obtain ⟨k, hk, hpow⟩ := hL
  have hline (x : X₁) : E x = x 0 • E 1 := by
    rw [← map_smul]
    congr 1
    funext j
    rw [Subsingleton.elim j 0]
    simp
  obtain ⟨y, hy⟩ := hs 1
  rw [hline y] at hy
  have hp (j : ℕ) : (L ^ j) (E 1) = y 0 ^ j • E 1 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hy, smul_smul, pow_succ]
  have he : y 0 ^ k = 1 := by
    have h := hp k
    rw [hpow, Module.End.one_apply, ← map_smul] at h
    have := congrFun (hE h) 0
    simpa using this.symm
  rcases (pow_eq_one_iff_of_ne_zero hk.ne').mp he with he | ⟨he, _⟩
  · left
    intro x
    rw [hline x, map_smul, hy, he, one_smul]
  · right
    intro x
    rw [map_neg, hline x, map_smul, hy, he, neg_one_smul, smul_neg]

variable {F : Type} [Field F] [NumberField F]
  {G P M : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {l : M ⟶ P} {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  (hG : IsConnectedReductive G) {π : P ⟶ M} (hπ : l ≫ π = 𝟙 M)
  (er : X₁ ≃ₗ[ℝ] relativeParameterSpace (F := F) p)

local notation "W₀" => (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
local notation "Λ" => RealCharacterParameter F P

include r hπ in
theorem selfWeyl_sign {w : W₀} {c : M ⟶ M} (hw : IsWeylConjugation p l p l w c) :
    (∀ x, realWeylParameter l c π (er x) = (er x : Λ)) ∨
    (∀ x, realWeylParameter l c π (er x) = (er (-x) : Λ)) := by
  let E := (relativeParameterSpace (F := F) p).subtype.comp er.toLinearMap
  apply line_sign (realWeylParameter l c π) E
    (Subtype.val_injective.comp er.injective) (exists_pow_realWeylParameter_eq_one r hπ hw)
  obtain ⟨e, he⟩ := exists_relativeWeylParameter_linearEquiv r r hπ hw
  intro x
  refine ⟨er.symm (e (er x)), ?_⟩
  change realWeylParameter l c π (er x) = (er (er.symm (e (er x))) : Λ)
  rw [LinearEquiv.apply_symm_apply, he]

include r hπ hG in
theorem weylParameter_eq_of_line_eq {w w' : W₀} {c c' : M ⟶ M}
    (hw : IsWeylConjugation p l p l w c) (hw' : IsWeylConjugation p l p l w' c')
    (h : ∀ x, realWeylParameter l c π (er x) = realWeylParameter l c' π (er x)) :
    weylParameter l c π = weylParameter l c' π := by
  apply weylParameter_eq_of_realWeylParameter_eq
  refine LinearMap.ext fun z => ?_
  obtain ⟨⟨x, y⟩, rfl⟩ := (relativeAmbientParameterEquiv r hG).surjective z
  obtain ⟨t, rfl⟩ := er.surjective x
  rw [relativeAmbientParameterEquiv_apply, map_add, map_add, h,
    realWeylParameter_realCharacterParameterPullback r.isCompatible.levi hπ hw,
    realWeylParameter_realCharacterParameterPullback r.isCompatible.levi hπ hw']

include r hπ hG in
/-- Any nonidentity self-Weyl parameter, together with the identity, gives a complete
list on a relative line, in coordinates acting by the two signs. -/
theorem lineWeylEnumeration {w : W₀} {c : M ⟶ M} (hw : IsWeylConjugation p l p l w c)
    (hne : weylParameter l c π ≠ weylParameter l (𝟙 M) π) :
    let rep : Bool → W₀ := fun b => cond b w 1
    let conj : Bool → (M ⟶ M) := fun b => cond b c (𝟙 M)
    (∀ b, IsWeylConjugation p l p l (rep b) (conj b)) ∧
    Function.Injective (fun b => weylParameter l (conj b) π) ∧
    (∀ s ∈ weylParameterSet p l p l π, ∃ b, weylParameter l (conj b) π = s) ∧
    ∀ b y, (er (lineAction b y) : Λ) = realWeylParameter l (conj b) π (er y) := by
  have hid : IsWeylConjugation p l p l (1 : W₀) (𝟙 M) := isWeylConjugation_one
  have hfix (x : X₁) : realWeylParameter l (𝟙 M) π (er x) = (er x : Λ) := by
    rw [realWeylParameter_id r hπ, LinearMap.id_apply]
  have hneg := (selfWeyl_sign r hπ er hw).resolve_left fun h => hne
    (weylParameter_eq_of_line_eq r hG hπ er hw hid fun x => (h x).trans (hfix x).symm)
  refine ⟨fun b => ?_, ?_, ?_, ?_⟩
  · cases b
    · exact hid
    · exact hw
  · intro b b' he
    cases b <;> cases b'
    · rfl
    · exact (hne he.symm).elim
    · exact (hne he).elim
    · rfl
  · rintro s ⟨w', c', hw', rfl⟩
    rcases selfWeyl_sign r hπ er hw' with h | h
    · exact ⟨false, weylParameter_eq_of_line_eq r hG hπ er hid hw' fun x => (hfix x).trans (h x).symm⟩
    · exact ⟨true, weylParameter_eq_of_line_eq r hG hπ er hw hw' fun x => (hneg x).trans (h x).symm⟩
  · intro b y
    cases b
    · exact (hfix y).symm
    · exact (hneg y).symm

section Operators
variable {U : GroupScheme (Spec (CommRingCat.of F))} [IsAffine U.X.left]
  [LocallyOfFiniteType P.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {iU : U ⟶ P} [IsClosedImmersion (iU ≫ p).hom.hom.left]
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs) (μM : Measure (AdelicGroupPoints F M))
  [μM.IsHaarMeasure] {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P)
  (β : (Fin n → ℝ) → ℝ)

attribute [local irreducible] inducedHilbertSpace

include hG hπ in
/-- The imaginary-axis operators needed for a self-Weyl enumeration exist in
any full parameter chart, using the same inducing measure and weight at both ends. -/
theorem exists_selfImaginaryOperators (hu : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hi : IsIso (subgroupMultiplication l iU)) (hr : IsClosedSubgroup rho)
    (hk : IsMaximalCompactSubgroup F G K) (hμ : IsIwasawaCompatibleMeasure K hK.isCompact p iU l μM)
    (hb : Continuous β ∧ HasCompactSupport β ∧ (∀ y, 0 ≤ β y) ∧ ∫ y, β y = 1)
    {T : Type} (w : T → W₀) (c : T → (M ⟶ M)) (hw : ∀ t, IsWeylConjugation p l p l (w t) (c t)) :
    ∃ Mop : T → (Fin n → ℝ) →
        inducedHilbertSpace K hK.isCompact rho hs hc p iU l μM e β →L[ℂ]
        inducedHilbertSpace K hK.isCompact rho hs hc p iU l μM e β,
      ∀ t, IsImaginaryIntertwiningOperator hK hK rho hs hc iU l a r hA hT iU l π
        (w t) (c t) μM μM e e β β (Mop t) := by
  choose Mop hMop using fun t => imaginaryIntertwiningExistence F G P M U P M U A A
    p iU l a r hA hT π p iU l a r hA hT π hG hu hu hi hi hπ hπ K hK hK rho hs hc hk hr
    μM μM hμ hμ e e β β hb hb (w t) (c t) (hw t) (measurePreserving_realWeylParameter r hπ (hw t) e)
  exact ⟨Mop, hMop⟩

end Operators
end Langlands.KazhdanPatterson.RankTwoMoments
