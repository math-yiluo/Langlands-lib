import Langlands.Covering.KazhdanPatterson.KPTraceCoverData
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationFinitePlace
import Langlands.Representation.Unitary.Basic

/-! # Local components of the genuine discrete spectrum -/

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Global NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl)

attribute [local instance] trivialCoefficientAction

/-- An irreducible local representation occurring by an intertwiner in the genuine
subspace inherits the scalar action and a positive invariant form. -/
theorem genuine_of_kpIsotypic {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {r : ℕ} {A : Type} [CommGroup A]
    {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A}
    {σ : RationalGL K r →* D.cocycle.Extension}
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}
    {ε : A →* ℂˣ} {V : Submodule ℂ (Lp ℂ 2 ν)} (hV : V ≤ kpGenuineL2 ν hν ε)
    {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ G W} {j : G →* D.cocycle.Extension}
    (hi : τ.IsIrreducible) (his : IsKPL2RightTranslationIsotypic ν hν τ j V) :
    IsUnitarizable τ ∧ ∀ g a, j g = inl D.cocycle a → ∀ x, τ g x = (ε a : ℂ) • x := by
  obtain ⟨T, ⟨hTV, hT⟩, hne⟩ := his.1
  let R : Representation ℂ G (Lp ℂ 2 ν) := (kpL2RightAction ν hν).comp j
  let f : τ.IntertwiningMap R := ⟨T, fun g => LinearMap.ext (hT g)⟩
  have hf : Function.Injective f :=
    (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right fun he =>
      hne (congrArg Representation.IntertwiningMap.toLinearMap he)
  constructor
  · have hu : IsUnitarizable R :=
      ⟨{ toInnerProductCore := InnerProductSpace.toCore
         invariant := fun g x y => (kpL2RightTranslate ν hν (j g)).inner_map_map x y }⟩
    exact hu.of_injective f hf
  · intro g a ha x
    apply hf
    change T (τ g x) = T ((ε a : ℂ) • x)
    rw [hT, ha, map_smul]
    exact hV (hTV x) a

/-- Local irreducible constituents supplied by trace comparison are unitarizable
and genuine for the prescribed finite-place coefficient character. -/
def KPTraceIsotypicStatement : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)
    (v : HeightOneSpectrum (𝓞 K)),
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      {hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν}
      {V : Submodule ℂ (Lp ℂ 2 ν)}, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val V →
    ∀ {W : Type} [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension W),
      IsKPL2RightTranslationIsotypic ν hν τ
        (kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs) V →
      τ.IsIrreducible → IsUnitarizable τ ∧
        ∀ a x, τ (inl _ a) x = ((kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property).val a : ℂ) • x

theorem kpTraceIsotypic : KPTraceIsotypicStatement := by
  intro K _ _ n _ hζ r c C v
  let := C.topology
  intro ν hν V hV W _ _ τ his hi
  obtain ⟨hu, hg⟩ := genuine_of_kpIsotypic hV.1 hi his
  refine ⟨hu, fun a => hg (inl _ a) ((kpFinitePlaceCoefficientEquiv hζ v).symm a) ?_⟩
  have he : kpFinitePlaceTwistedCoverEquiv hζ v c C.hc C.ρ (inl _ a) = inl _ a := by
    apply NormalizedTwoCocycle.Extension.ext
    · exact mul_one a
    · rfl
  rw [kpFinitePlaceTwistedAdelicEmbedding, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    he, WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding_inl]

end Langlands.KazhdanPatterson
