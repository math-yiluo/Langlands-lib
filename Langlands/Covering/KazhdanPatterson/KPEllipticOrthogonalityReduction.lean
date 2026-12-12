import Langlands.Covering.KazhdanPatterson.KPCharacterLocalIntegrabilityStatement
import Langlands.Covering.KazhdanPatterson.KPEllipticTorusCharacterIntegrability

/-! # The torus integrands in covered elliptic orthogonality -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands Filter MeasureTheory _root_.Topology
open NormalizedTwoCocycle.Extension (inl projection projection_surjective)
open scoped Classical

attribute [local instance] Langlands.trivialCoefficientAction

universe u uE uV uW

/-- The family of quotient products indexed by the elliptic tori of `S`. -/
def ellipticTorusCharacterProducts
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {r : ℕ}
    {E : Type uE} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [T2Space E] [LocallyCompactSpace E] [TotallyDisconnectedSpace E]
    (p : E →* GeneralLinear r F) (hp : Function.Surjective p) (S : Set (WeylTorus F r))
    {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ E V} {π : Representation ℂ E W}
    {hρ : IsAdmissible ρ} {hπ : IsAdmissible π}
    (cρ : UnitaryCentralCharacter ρ) (cπ : UnitaryCentralCharacter π)
    (hc : cρ.character = cπ.character) (Θρ Θπ : E → ℂ)
    (hΘρ : ∀ t, IsRegularElliptic (p t) → HasCharacterValue ρ hρ t (Θρ t))
    (hΘπ : ∀ t, IsRegularElliptic (p t) → HasCharacterValue π hπ t (Θπ t)) :
    ∀ T : {T : S // ∃ g, IsRegularElliptic g ∧ glCentralizer g = T.val.val},
      let L := T.val.val.val.comap p
      (L ⧸ (Subgroup.center E).subgroupOf L) → ℂ :=
  fun T => ellipticTorusCharacterProduct p hp T.val.val cρ cπ hc Θρ Θπ hΘρ hΘπ

/-- Local regular character bounds give the integrable good-regular character products
on the finitely many elliptic torus quotients. -/
theorem kpEllipticTorusClauses_of_characterLocalIntegrability
    (hLocal : KPCharacterLocalIntegrabilityStatement)
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (r : ℕ) (hr : 0 < r) (c : ℤ)
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) :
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
    let L : WeylTorus F r → Subgroup G.Extension := fun T => T.val.comap (projection G)
    let Q : WeylTorus F r → Type := fun T =>
      L T ⧸ (Subgroup.center G.Extension).subgroupOf (L T)
    letI : ∀ T, MeasurableSpace (Q T) := fun _ => borel _
    haveI : ∀ T, BorelSpace (Q T) := fun _ => ⟨rfl⟩
    let IsElliptic : WeylTorus F r → Prop := fun T =>
      ∃ g, IsRegularElliptic g ∧ glCentralizer g = T.val
    ∀ (S : Set (WeylTorus F r)), WeylTorus.IsRepresentativeSet S →
    ∀ (ν : ∀ T : S, Measure (Q T.val)), (∀ T : S, (ν T).IsHaarMeasure) →
    ∀ {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ G.Extension V) (π : Representation ℂ G.Extension W)
      (hρ : IsAdmissible ρ) (hπ : IsAdmissible π),
      ρ.IsIrreducible → π.IsIrreducible →
      (∀ a v, ρ (inl G a) v = (ε.val a : ℂ) • v) →
    ∀ (cρ : UnitaryCentralCharacter ρ) (cπ : UnitaryCentralCharacter π)
      (hcent : cρ.character = cπ.character) (Θρ Θπ : G.Extension → ℂ)
      (hΘρ : ∀ g, IsRegularElliptic (projection G g) → HasCharacterValue ρ hρ g (Θρ g))
      (hΘπ : ∀ g, IsRegularElliptic (projection G g) → HasCharacterValue π hπ g (Θπ g)),
      let p := ellipticTorusCharacterProducts (projection G) (projection_surjective G)
        S cρ cπ hcent Θρ Θπ hΘρ hΘπ
      {T : S | IsElliptic T.val}.Finite ∧
      (∀ (T : {T : S // IsElliptic T.val}) (t : L T.val.val),
        p T (QuotientGroup.mk t) =
          if IsRegularSemisimple (projection G t.val) ∧ IsGoodCoverElement (projection G) t.val
          then (T.val.val.integrationWeight ⟨projection G t.val, t.property⟩ : ℂ) *
            Θρ t.val * star (Θπ t.val)
          else 0) ∧
      (∀ T : {T : S // IsElliptic T.val}, Integrable (p T) (ν T.val)) := by
  intro G D ε
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  dsimp only
  intro S hS ν hν V W _ _ _ _ ρ π hρ hπ hirρ hirπ hgenρ cρ cπ hcent Θρ Θπ hΘρ hΘπ
  have hLocal' := hLocal F n hζ hn hA H hH r hr c hc ψ hψ D
  have localBound {U : Type} [AddCommGroup U] [Module ℂ U]
      (τ : Representation ℂ G.Extension U) (hτ : IsAdmissible τ) (hirτ : τ.IsIrreducible)
      (Θ : G.Extension → ℂ)
      (hΘ : ∀ g, IsRegularElliptic (projection G g) → HasCharacterValue τ hτ g (Θ g)) :
      LocallyBoundedEllipticCharacter (projection G) Θ := by
    obtain ⟨Θ', _, hval', hb'⟩ := hLocal' U τ hτ hirτ
    intro x
    obtain ⟨N, hN, B, hB⟩ := hb' x
    refine ⟨B, (show ∀ᶠ y in 𝓝 x, y ∈ N from hN).mono ?_⟩
    intro y hy hell
    rw [(hΘ y hell).unique (hval' y hell.1)]
    exact hB y hy hell.1
  refine ⟨finite_elliptic_torus_representatives hS, ?_, ?_⟩
  · intro T t
    exact ellipticTorusCharacterProduct_mk_good_regular hr T.val.val T.property ε hgenρ
      cρ cπ hcent Θρ Θπ hΘρ hΘπ t
  · intro T
    let L := T.val.val.val.comap (projection G)
    let Q := L ⧸ (Subgroup.center G.Extension).subgroupOf L
    let : MeasurableSpace Q := borel Q
    have : BorelSpace Q := ⟨rfl⟩
    have := hν T.val
    exact integrable_ellipticTorusCharacterProduct_of_local_bounds G D hn hA hr
      T.val.val T.property (ν T.val) cρ cπ hcent Θρ Θπ hΘρ hΘπ
      (localBound ρ hρ hirρ Θρ hΘρ) (localBound π hπ hirπ Θπ hΘπ)

end Langlands.KazhdanPatterson
