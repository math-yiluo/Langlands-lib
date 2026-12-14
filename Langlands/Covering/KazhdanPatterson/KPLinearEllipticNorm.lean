import Langlands.Covering.KazhdanPatterson.KPEllipticOrthogonalityProof
import Langlands.Covering.KazhdanPatterson.KPSteinbergFamilyExtension
import Langlands.Covering.KazhdanPatterson.KPDegreeOneLiftExistence

/-! # The linear elliptic character norm on torus quotients -/

namespace Langlands.KazhdanPatterson

open MeasureTheory JacquetLanglands BaseChange
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical

attribute [local instance] trivialCoefficientAction

private theorem subgroup_quotient {X Y : Type} [Group X] [Group Y]
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ* Y) (T : Subgroup Y) :
    let L := T.comap e.toMonoidHom
    let Z := (Subgroup.center X).subgroupOf L
    let W := (Subgroup.center Y).subgroupOf T
    ∃ f : (T ⧸ W) ≃ₜ* (L ⧸ Z), ∀ t : T, ∃ l : L,
      e l.val = t.val ∧ f (QuotientGroup.mk t) = QuotientGroup.mk l := by
  intro L Z W
  let j : L ≃ₜ* T :=
    { toFun := fun l => ⟨e l.val, l.property⟩
      invFun := fun t => ⟨e.symm t.val, show e (e.symm t.val) ∈ T by simp⟩
      left_inv := fun l => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun t => Subtype.ext (e.apply_symm_apply _)
      map_mul' := fun a b => Subtype.ext (map_mul e a.val b.val)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have he : Z.map j.toMulEquiv = W := by
    ext t
    constructor
    · rintro ⟨l, hl, rfl⟩
      change e l.val ∈ Subgroup.center Y
      rw [← Subgroup.map_center_eq e.toMulEquiv]
      exact ⟨l.val, hl, rfl⟩
    · intro ht
      refine ⟨j.symm t, ?_, j.apply_symm_apply t⟩
      change e.symm t.val ∈ Subgroup.center X
      rw [← Subgroup.map_center_eq e.symm.toMulEquiv]
      exact ⟨t.val, ht, rfl⟩
  let q : (L ⧸ Z) ≃ₜ* (T ⧸ W) :=
    { toMulEquiv := QuotientGroup.congr Z W j.toMulEquiv he
      continuous_toFun := (QuotientGroup.isQuotientMap_mk Z).continuous_iff.mpr
        (QuotientGroup.continuous_mk.comp j.continuous)
      continuous_invFun := (QuotientGroup.isQuotientMap_mk W).continuous_iff.mpr
        (QuotientGroup.continuous_mk.comp j.symm.continuous) }
  exact ⟨q.symm, fun t => ⟨j.symm t, e.apply_symm_apply t.val, rfl⟩⟩

private theorem norm_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Group X] [Group Y] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) (e : X ≃ₜ* Y) (p : Y → ℂ) :
    ((μ Set.univ).toReal : ℂ)⁻¹ * (∫ x, p (e x) ∂μ) =
      (((μ.map e) Set.univ).toReal : ℂ)⁻¹ * ∫ y, p y ∂(μ.map e) := by
  rw [Measure.map_apply (show Measurable e from e.continuous.measurable) MeasurableSet.univ, Set.preimage_univ]
  exact congrArg (((μ Set.univ).toReal : ℂ)⁻¹ * ·)
    (integral_map_equiv e.toHomeomorph.toMeasurableEquiv p).symm

/-- The diagonal linear elliptic pairing has norm one for any choices of
Haar measure on the quotients of the rational Weyl tori by scalars. -/
def KPLinearEllipticNormStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (r : ℕ), 0 < r →
    letI := LocalFieldTopology.generalLinear_t2Space F r
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    let Q : WeylTorus F r → Type := fun T =>
      T.val ⧸ (Subgroup.center (GeneralLinear r F)).subgroupOf T.val
    letI : ∀ T, MeasurableSpace (Q T) := fun _ => borel _
    haveI : ∀ T, BorelSpace (Q T) := fun _ => ⟨rfl⟩
    let ell : WeylTorus F r → Prop := fun T => ∃ g, IsRegularElliptic g ∧ glCentralizer g = T.val
    ∀ (S : Set (WeylTorus F r)), WeylTorus.IsRepresentativeSet S →
    ∀ (μ : ∀ T : S, Measure (Q T.val)), (∀ T : S, (μ T).IsHaarMeasure) →
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GeneralLinear r F) V)
      (hs : IsSquareIntegrable π), π.IsIrreducible →
    ∀ Θ : GeneralLinear r F → ℂ,
      (∀ g, IsRegularElliptic g → HasCharacterValue π hs.isAdmissible g (Θ g)) →
      ∃ a : ∀ T : {T : S // ell T.val}, Q T.val.val → ℂ,
        (∀ (T : {T : S // ell T.val}) (t : T.val.val.val), IsRegularSemisimple t.val →
          a T (QuotientGroup.mk t) = (T.val.val.integrationWeight t : ℂ) * (‖Θ t.val‖ : ℂ) ^ 2) ∧
        (∀ T : {T : S // ell T.val}, Integrable (a T) (μ T.val)) ∧
        ∑' T : {T : S // ell T.val},
          (((μ T.val) Set.univ).toReal : ℂ)⁻¹ * ∫ q, a T q ∂μ T.val = 1

set_option maxHeartbeats 800000 in
theorem kpLinearEllipticNorm : KPLinearEllipticNormStatement := by
  intro F _ _ _ _ _ r hr
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  intro Q
  let : ∀ T, MeasurableSpace (Q T) := fun _ => borel _
  have : ∀ T, BorelSpace (Q T) := fun _ => ⟨rfl⟩
  intro ell S hS μ hμ V _ _ π hs hi Θ hΘ
  have hζ : (primitiveRoots 1 F).Nonempty := by simp
  have hn : ((1 : ℕ) : F) ≠ 0 := by simp
  have hA (a : rootsOfUnity 1 F) : a ^ 1 = 1 := Subsingleton.elim _ _
  let H := KTheory.hilbertNormResiduePairing hζ
  have hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹ :=
    Or.inl rfl
  obtain ⟨hc, ψ, hψ⟩ := exists_kpSteinbergKernelData hζ hH r
  let G := (steinbergKPCocycle hc ψ 1 hn hA H 0).pointwiseMul (determinantTwist H 0)
  let D : LocalSplitData (projection G) := (nonempty_kpLocalSplitData hn hA H 0 hc ψ hψ).some
  let ε : FaithfulCoefficientCharacter (rootsOfUnity 1 F) := ⟨1, fun _ _ _ => Subsingleton.elim _ _⟩
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let e := orderOneCoverEquiv G D
  let L : WeylTorus F r → Subgroup G.Extension := fun T => T.val.comap (projection G)
  let R : WeylTorus F r → Type := fun T => L T ⧸ (Subgroup.center G.Extension).subgroupOf (L T)
  let : ∀ T, MeasurableSpace (R T) := fun _ => borel _
  have : ∀ T, BorelSpace (R T) := fun _ => ⟨rfl⟩
  have he (T : WeylTorus F r) : ∃ f : Q T ≃ₜ* R T, ∀ t : T.val, ∃ l : L T,
      projection G l.val = t.val ∧ f (QuotientGroup.mk t) = QuotientGroup.mk l :=
    subgroup_quotient e T.val
  choose f hf using he
  let ν : ∀ T : S, Measure (R T.val) := fun T => (μ T).map (f T.val)
  have hν (T : S) : (ν T).IsHaarMeasure := by
    have := hμ T
    exact (f T.val).isHaarMeasure_map (μ T)
  let Z := G.Extension ⧸ Subgroup.center G.Extension
  let : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  have : IsClosed (Subgroup.center G.Extension : Set G.Extension) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  let m : Measure Z := Measure.haar
  have : m.IsHaarMeasure := by unfold m; infer_instance
  let := centralQuotientMeasurableSpace F r
  have := centralQuotientBorelSpace F r
  have := (centralQuotientCongr e).isHaarMeasure_map m
  let ρ := π.comp e.toMonoidHom
  have hρ : IsSquareIntegrableModCenter ρ m :=
    isSquareIntegrableModCenter_comp_continuousMulEquiv π e m (hs _)
  have hirr := (isIrreducible_comp_continuousMulEquiv_iff π e).mpr hi
  have hg (a : rootsOfUnity 1 F) (v : V) : ρ (inl G a) v = (ε.val a : ℂ) • v := by
    rw [show a = 1 from Subsingleton.elim _ _, map_one, map_one, map_one]
    simp
  obtain ⟨χ, _⟩ := hρ.2
  have hv (g : G.Extension) (h : IsRegularElliptic (projection G g)) :
      HasCharacterValue ρ hρ.1 g (Θ (projection G g)) :=
    HasCharacterValue.comp_equiv e (hΘ _ h)
  obtain ⟨_, p, hp, hint, hsum⟩ := kpEllipticOrthogonality F 1 hζ hn hA H hH r hr 0 hc ψ hψ D ε
    m S hS ν hν ρ ρ hρ hρ hirr hirr hg hg χ χ rfl (Θ ∘ projection G) (Θ ∘ projection G) hv hv
  refine ⟨fun T q => p T (f T.val.val q), ?_, ?_, ?_⟩
  · intro T t ht
    obtain ⟨l, hl, hq⟩ := hf T.val.val t
    have hgood : IsGoodCoverElement (projection G) l.val := by
      intro y hy
      apply e.injective
      rw [map_mul, map_mul]
      exact hy
    have hreg : IsRegularSemisimple (projection G l.val) := hl.symm ▸ ht
    dsimp only
    rw [hq, hp, ite_eq_left ⟨hreg, hgood⟩, show (⟨projection G l.val, l.property⟩ : T.val.val.val) = t
      from Subtype.ext hl]
    simp [hl, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · intro T
    exact Integrable.comp_measurable (f := ⇑(f T.val.val)) (μ := μ T.val) (hint T) (f T.val.val).continuous.measurable
  · simp only [ite_eq_left (show Nonempty (Representation.Equiv ρ ρ) from ⟨Representation.Equiv.refl ρ⟩)] at hsum
    rw [← hsum]
    exact tsum_congr fun T => norm_map (μ T.val) (f T.val.val) (p T)

end Langlands.KazhdanPatterson
