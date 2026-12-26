import Langlands.Stabilization.Geometric.UnipotentCoefficientExtraction
import Langlands.Stabilization.Geometric.AdmissibleUnipotentIndependenceProof
import Langlands.Stabilization.Geometric.UnipotentComparison
import Langlands.Stabilization.Geometric.HeckeTests
import Langlands.Stabilization.Geometric.Descent.UnipotentCoordinates
import Langlands.Stabilization.Geometric.Descent.OrbitAdmissibility

/-! # Coefficient extraction from localization and admissible independence -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

section LinearAlgebra

/-- Two finite expansions with the same values over an independent family
have the same coefficients. -/
theorem indicator_eq_of_finsum_mem_eq {I X : Type*} {s s₁ s₂ : Set I} {v : I → X → ℂ}
    (hv : LinearIndepOn ℂ v s) {c₁ c₂ : I → ℂ}
    (h₁ : s₁ ∩ Function.support c₁ ⊆ s) (h₂ : s₂ ∩ Function.support c₂ ⊆ s)
    (f₁ : (s₁ ∩ Function.support c₁).Finite) (f₂ : (s₂ ∩ Function.support c₂).Finite)
    (h : ∀ x, ∑ᶠ i ∈ s₁, c₁ i * v i x = ∑ᶠ i ∈ s₂, c₂ i * v i x) (i : I) :
    s₁.indicator c₁ i = s₂.indicator c₂ i := by
  let t := f₁.toFinset ∪ f₂.toFinset
  have key (s' : Set I) (c : I → ℂ) (fc : (s' ∩ Function.support c).Finite)
      (hsub : fc.toFinset ⊆ t) (x : X) :
      ∑ᶠ i ∈ s', c i * v i x = ∑ i ∈ t, s'.indicator c i * v i x := by
    rw [finsum_mem_eq_sum_of_subset (fun i => c i * v i x) (t := fc.toFinset)
      (fun j hj => fc.mem_toFinset.mpr ⟨hj.1, left_ne_zero_of_mul hj.2⟩)
      (fun j hj => (fc.mem_toFinset.mp hj).1)]
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Set.indicator_of_mem (fc.mem_toFinset.mp hj).1]
    · intro j _ hj
      rw [Set.indicator_apply]
      split_ifs with hjs
      · by_cases hc : c j = 0
        · rw [hc, zero_mul]
        · exact absurd (fc.mem_toFinset.mpr ⟨hjs, hc⟩) hj
      · rw [zero_mul]
  have hrel : ∑ i ∈ t, (s₁.indicator c₁ i - s₂.indicator c₂ i) • v i = 0 := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib]
    rw [← key s₁ c₁ f₁ Finset.subset_union_left x, ← key s₂ c₂ f₂ Finset.subset_union_right x,
      h x, sub_self]
  have hts : (t : Set I) ⊆ s := by
    intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact h₁ (f₁.mem_toFinset.mp hj)
    · exact h₂ (f₂.mem_toFinset.mp hj)
  by_cases hi : i ∈ t
  · exact sub_eq_zero.mp (linearIndepOn_iff'.mp hv t _ hts hrel i hi)
  · have e₁ : s₁.indicator c₁ i = 0 := by
      rw [Set.indicator_apply]
      split_ifs with his
      · by_contra hne
        exact hi (Finset.mem_union_left _ (f₁.mem_toFinset.mpr ⟨his, hne⟩))
      · rfl
    have e₂ : s₂.indicator c₂ i = 0 := by
      rw [Set.indicator_apply]
      split_ifs with his
      · by_contra hne
        exact hi (Finset.mem_union_right _ (f₂.mem_toFinset.mpr ⟨his, hne⟩))
      · rfl
    rw [e₁, e₂]

/-- A family indexed by translates and labels is independent once a cut isolates
any one translate without changing it there, and an inverse translation carries
the evaluations at that translate to an independent family. -/
theorem linearIndependent_prod_of_cut {Y A X : Type*} {φ : Y × A → X → ℂ} {ψ : A → X → ℂ}
    (hψ : LinearIndependent ℂ ψ)
    (cut : ∀ (z : Y) (f : X), ∃ g : X, (∀ a, φ (z, a) g = φ (z, a) f) ∧
      ∀ y, y ≠ z → ∀ a, φ (y, a) g = 0)
    (shift : ∀ (z : Y) (f : X), ∃ g : X, ∀ a, φ (z, a) g = ψ a f) :
    LinearIndependent ℂ φ := by
  rw [linearIndependent_iff']
  intro t c hc x₀ hx₀
  obtain ⟨z₀, a₀⟩ := x₀
  have hrel : ∀ f : X, ∑ x ∈ t, (if x.1 = z₀ then c x else 0) * ψ x.2 f = 0 := by
    intro f
    obtain ⟨g, hg⟩ := shift z₀ f
    obtain ⟨g', hg₁, hg₂⟩ := cut z₀ g
    have h := congrFun hc g'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun x _ => ?_
    obtain ⟨y, a⟩ := x
    by_cases hy : y = z₀
    · subst hy
      rw [ite_eq_left rfl, hg₁, hg]
    · rw [ite_eq_right hy, hg₂ y hy, zero_mul, mul_zero]
  have hgroup : ∑ a ∈ t.image Prod.snd,
      (∑ x ∈ t with x.2 = a, if x.1 = z₀ then c x else 0) • ψ a = 0 := by
    funext f
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finset.sum_mul]
    refine Eq.trans ?_ (hrel f)
    rw [← Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem Prod.snd hx)
      (fun x => (if x.1 = z₀ then c x else 0) * ψ x.2 f)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  have h0 := linearIndependent_iff'.mp hψ _ _ hgroup a₀ (Finset.mem_image_of_mem Prod.snd hx₀)
  rw [Finset.sum_eq_single_of_mem (s := t.filter (fun x => x.2 = a₀)) (z₀, a₀)
    (Finset.mem_filter.mpr ⟨hx₀, rfl⟩), ite_eq_left rfl] at h0
  · exact h0
  · rintro ⟨y, a⟩ hx hne
    have ha : a = a₀ := (Finset.mem_filter.mp hx).2
    by_cases hy : y = z₀
    · exact absurd (by rw [hy, ha]) hne
    · rw [ite_eq_right hy]

end LinearAlgebra

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S}

/-! ### The unipotent part -/

namespace DistributionBasis

variable (D : DistributionBasis ζ S T)

theorem Γunip_subset_range {p : ζ.Part S} (hp : ζ.IsUnipotentPart S p) :
    D.Γunip ⊆ Set.range (Sigma.mk p) := by
  rintro ⟨q, i⟩ h
  have e : q = p := ((D.mem_Γunip_iff_part _).mp h).unique hp
  subst e
  exact ⟨i, rfl⟩

theorem finite_Γunip_inter_support (c : ∀ p, D.gamma p →₀ ℂ) :
    (D.Γunip ∩ Function.support (fun α : D.Γ => c α.1 α.2)).Finite := by
  rcases D.Γunip.eq_empty_or_nonempty with h | ⟨α, hα⟩
  · rw [h, Set.empty_inter]
    exact Set.finite_empty
  · have hp := (D.mem_Γunip_iff_part α).mp hα
    refine ((c α.1).support.finite_toSet.image (Sigma.mk α.1)).subset ?_
    rintro ⟨q, i⟩ ⟨hq, hi⟩
    have e : q = α.1 := ((D.mem_Γunip_iff_part _).mp hq).unique hp
    subst e
    exact ⟨i, Finsupp.mem_support_iff.mpr hi, rfl⟩

theorem finite_ΔEunip_inter_support (c : ∀ p, D.delta p →₀ ℂ) :
    (D.ΔEunip ∩ Function.support (fun β : D.ΔE => c β.1 β.2)).Finite := by
  rcases D.ΔEunip.eq_empty_or_nonempty with h | ⟨β, hβ⟩
  · rw [h, Set.empty_inter]
    exact Set.finite_empty
  · have hp : ζ.IsUnipotentPart S β.1 := hβ
    refine ((c β.1).support.finite_toSet.image (Sigma.mk β.1)).subset ?_
    rintro ⟨q, i⟩ ⟨hq, hi⟩
    have e : q = β.1 := GlobalCentralTorus.Character.IsUnipotentPart.unique hq hp
    subst e
    exact ⟨i, Finsupp.mem_support_iff.mpr hi, rfl⟩

/-- Independence of the invariant unipotent evaluations on a space of tests,
from independence of the basis of the unipotent part. -/
theorem linearIndepOn_Γunip {X : Type*} (ev : X → T.space)
    (h : ∀ p, (∀ i : D.gamma p, (⟨p, i⟩ : D.Γ) ∈ D.Γunip) →
      LinearIndependent ℂ (fun i : D.gamma p => fun f : X => (D.A p i).val (ev f))) :
    LinearIndepOn ℂ (fun α (f : X) => D.invariant α (ev f)) D.Γunip := by
  rcases D.Γunip.eq_empty_or_nonempty with he | ⟨α, hα⟩
  · rw [he]
    exact linearIndepOn_empty ℂ _
  · have hp := (D.mem_Γunip_iff_part α).mp hα
    have hunip : ∀ i : D.gamma α.1, (⟨α.1, i⟩ : D.Γ) ∈ D.Γunip :=
      fun i => (D.mem_Γunip_iff_part _).mpr hp
    have hr := (linearIndepOn_range_iff (sigma_mk_injective (i := α.1))
      (fun α (f : X) => D.invariant α (ev f))).mpr (h α.1 hunip)
    exact hr.mono (D.Γunip_subset_range hp)

/-- Independence of the unstable extended unipotent evaluations on a space of
tests, from independence outside the stable indices of the unipotent part. -/
theorem linearIndepOn_ΔEunip_diff {X : Type*} (ev : X → T.space)
    (h : ∀ p, (∀ i : D.gamma p, (⟨p, i⟩ : D.Γ) ∈ D.Γunip) →
      LinearIndependent ℂ (fun i : {i : D.delta p // (⟨p, i⟩ : D.ΔE) ∉ D.Δ} =>
        fun f : X => (D.B p i.val).val (ev f))) :
    LinearIndepOn ℂ (fun β (f : X) => D.endoscopic β (ev f)) (D.ΔEunip \ D.Δ) := by
  rcases (D.ΔEunip \ D.Δ).eq_empty_or_nonempty with he | ⟨β, hβ⟩
  · rw [he]
    exact linearIndepOn_empty ℂ _
  · have hp : ζ.IsUnipotentPart S β.1 := hβ.1
    have hunip : ∀ i : D.gamma β.1, (⟨β.1, i⟩ : D.Γ) ∈ D.Γunip :=
      fun i => (D.mem_Γunip_iff_part _).mpr hp
    let e : {i : D.delta β.1 // (⟨β.1, i⟩ : D.ΔE) ∉ D.Δ} → D.ΔE := fun i => ⟨β.1, i.val⟩
    have he : Function.Injective e := fun a b hab => Subtype.ext (sigma_mk_injective hab)
    have hr := (linearIndepOn_range_iff he
      (fun β (f : X) => D.endoscopic β (ev f))).mpr (h β.1 hunip)
    refine hr.mono ?_
    rintro ⟨q, i⟩ ⟨hq, hnot⟩
    have e' : q = β.1 := GlobalCentralTorus.Character.IsUnipotentPart.unique hq hp
    subst e'
    exact ⟨⟨i, hnot⟩, rfl⟩

end DistributionBasis

/-! ### Central translation of tests -/

namespace GlobalCentre

variable (Q : GlobalCentre G)

/-- The image of a rational central element in a local component is central there. -/
theorem atComponent_mem_center (v : Place F) (j : (G.localGroup v).Index)
    (z : rationalPoints Q.Z.toGrp) :
    Q.atComponent v j z ∈
      (Langlands.GroupScheme.center ((G.localGroup v).component j).G).carrier
        (Over.mk (𝟙 _)) := by
  change (Q.localCentre v).onPoints j (Q.rationalAt v z) ∈ _
  rw [← ((Q.localCentre v).represents j).2]
  exact ⟨_, rfl⟩

/-- Central translation does not change the generalized Weyl polynomials. -/
theorem weylTuple_translatePoint (z : rationalPoints Q.Z.toGrp) (x : G.Points S) :
    G.weylTuple S (Q.translatePoint S z x) = G.weylTuple S x := by
  funext v
  change (weylPolynomial ((G.localGroup v.val).component (x.1 v)).reductive
      (Q.atComponent v.val (x.1 v) z * x.2 v)).map _ =
    (weylPolynomial ((G.localGroup v.val).component (x.1 v)).reductive (x.2 v)).map _
  rw [weylPolynomial_mul_central _ (Q.atComponent_mem_center v.val (x.1 v) z)]

variable {Q} (hT : Q.TranslationInvariant Z S T.space)

/-- Central translation preserves admissible support. -/
theorem translateTest_mem_adm (z : Q.boundedOutside S) {f : T.space} (hf : f ∈ T.adm) :
    Q.translateTest T hT z f ∈ T.adm := by
  let _ := GeometricTests.domainTopology Z S
  have hf' : Admissible F S (G.weylTuple S '' T.support f) := hf
  change Admissible F S (G.weylTuple S '' T.support (Q.translateTest T hT z f))
  refine Admissible.mono hf' ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hc : Continuous (Q.translateDomain Z S z) :=
    GeometricTests.continuous_translateDomain S Q z
  have hx' : Q.translateDomain Z S z x ∈ closure (Function.support f.val) :=
    hc.closure_preimage_subset _ hx
  exact ⟨_, ⟨_, hx', rfl⟩, Q.weylTuple_translatePoint z.val (GeometricTests.forgetHeight Z S x)⟩

theorem translateTest_translateTest_inv (z : Q.boundedOutside S) (f : T.space) :
    Q.translateTest T hT z (Q.translateTest T hT z⁻¹ f) = f := by
  apply Subtype.ext
  funext x
  rw [translateTest_apply, translateTest_apply, ← translateDomain_mul, inv_mul_cancel,
    translateDomain_one]

theorem classTranslate_one (hζ : Q.TrivialOnTorusKernel Z S ζ) (f : T.space) :
    Q.classTranslate T hT 1 f = f := by
  have h := Q.classTranslate_mk T hT hζ 1 f
  rw [QuotientGroup.mk_one] at h
  rw [h]
  apply Subtype.ext
  funext x
  rw [translateTest_apply, translateDomain_one]

end GlobalCentre

theorem GeometricTests.mem_adm_of_support_subset {f g : T.space} (hsub : T.support g ⊆ T.support f)
    (hf : f ∈ T.adm) : g ∈ T.adm :=
  Admissible.mono (show Admissible F S (G.weylTuple S '' T.support f) from hf)
    (Set.image_mono hsub)

/-! ### The empty unramified product -/

namespace GlobalCentralTorus.UnramifiedProduct

variable [DecidableEq (Place F)] (D : DistributionBasis ζ S T)
    (C : CoefficientFamilies.{u,v,w,r} D)

variable (Q : GlobalCentre G) (hT : Q.TranslationInvariant Z S T.space)

theorem translateUnipotentForm_emptyUnit (z : Q.BoundedQuotient Z S) (f : T.space) :
    (emptyIndexed D).translateUnipotentForm C Q hT (emptyUnit D) z f =
      ∑ᶠ α ∈ D.ΓellUnip, C.aEll α * D.invariant α (Q.classTranslate T hT z f) :=
  finsum_mem_congr rfl fun α hα => by rw [aUnipS_emptyUnit D C α hα]

theorem translateEndoscopicUnipotentForm_emptyUnit (z : Q.BoundedQuotient Z S) (f : T.space) :
    (emptyIndexed D).translateEndoscopicUnipotentForm C Q hT C (emptyUnit D) z f =
      ∑ᶠ α ∈ C.ΓEunip, C.aEndEll α * D.invariant α (Q.classTranslate T hT z f) :=
  finsum_mem_congr rfl fun α hα => by rw [aEndUnipS_emptyUnit D C α hα]

theorem translateStableUnipotentForm_emptyUnit (h : G.toMultipleGroup.IsQuasiSplit)
    (z : Q.BoundedQuotient Z S) (f : T.space) :
    (emptyIndexed D).translateStableUnipotentForm C Q hT C h (emptyUnit D) z f =
      ∑ᶠ β ∈ C.ΔEunip, C.bEll h β * D.endoscopic β (Q.classTranslate T hT z f) :=
  finsum_mem_congr rfl fun β hβ => by rw [bUnipS_emptyUnit D C h β hβ]

end GlobalCentralTorus.UnramifiedProduct

/-! ### Consequences of localization -/

theorem finite_support_of_forall_notMem {Y : Type*} (s : Finset Y) {E : Y → ℂ}
    (h : ∀ y ∉ s, E y = 0) : (Function.support E).Finite :=
  s.finite_toSet.subset fun y hy => by_contra fun hn => hy (h y hn)

theorem CoefficientFamilies.ΔEunip_diff_subset {D : DistributionBasis ζ S T}
    (C : CoefficientFamilies.{u,v,w,r} D) : C.ΔEunip \ C.Δunip ⊆ D.ΔEunip \ D.Δ :=
  fun _ ⟨⟨hE, hU⟩, hn⟩ => ⟨hU, fun hΔ => hn ⟨⟨hE, hΔ⟩, hU⟩⟩

theorem GlobalCentre.classTranslate_translateTest_inv {Q : GlobalCentre G}
    (hT : Q.TranslationInvariant Z S T.space) (z : Q.BoundedQuotient Z S) (f : T.space) :
    Q.classTranslate T hT z (Q.translateTest T hT (Quotient.out z)⁻¹ f) = f :=
  GlobalCentre.translateTest_translateTest_inv hT _ f

section Localization

variable {D : DistributionBasis ζ S T} {Q : GlobalCentre G}
    {hT : Q.TranslationInvariant Z S T.space} {q : FinitePlace F} {hq : Sum.inr q ∈ S}
    {hcompact : T.CompactModTorus} {hcut : T.StableCutoffs ⟨Sum.inr q, hq⟩}

theorem UnipotentLocalizationStatement.weylCutoffs
    (hloc : UnipotentLocalizationStatement F G Z ζ S T D Q hT q hq hcompact hcut) :
    T.WeylCutoffs ⟨Sum.inr q, hq⟩ := by
  obtain ⟨h, -, -⟩ := hloc
  exact h

theorem UnipotentLocalizationStatement.fibreKernels
    (hloc : UnipotentLocalizationStatement F G Z ζ S T D Q hT q hq hcompact hcut) :
    D.StableOrbitalKernels ⟨Sum.inr q, hq⟩ → D.StableFibreKernels ⟨Sum.inr q, hq⟩ := by
  obtain ⟨-, h, -⟩ := hloc
  exact h

theorem UnipotentLocalizationStatement.invariant_independent
    (hloc : UnipotentLocalizationStatement F G Z ζ S T D Q hT q hq hcompact hcut) :
    LinearIndepOn ℂ (fun α (f : ↥T.adm) => D.invariant α f.val) D.Γunip :=
  D.linearIndepOn_Γunip Subtype.val fun p hunip =>
    (admissibleUnipotentIndependence F G Z ζ S T D q hq hcompact hloc.weylCutoffs p hunip).2.1

theorem UnipotentLocalizationStatement.unstable_independent
    (hloc : UnipotentLocalizationStatement F G Z ζ S T D Q hT q hq hcompact hcut)
    (hspan : D.StableSpan) (hker : D.StableOrbitalKernels ⟨Sum.inr q, hq⟩) :
    LinearIndepOn ℂ (fun β (f : ↥(T.adm ⊓ D.stablyNull)) => D.endoscopic β f.val)
      (D.ΔEunip \ D.Δ) :=
  D.linearIndepOn_ΔEunip_diff Subtype.val fun p hunip =>
    (admissibleUnipotentIndependence F G Z ζ S T D q hq hcompact hloc.weylCutoffs p hunip).2.2
      hspan (hloc.fibreKernels hker)

/-- Only finitely many translates of a test meet the unipotent evaluations. -/
theorem UnipotentLocalizationStatement.vanish
    (hloc : UnipotentLocalizationStatement F G Z ζ S T D Q hT q hq hcompact hcut)
    (f : T.space) :
    ∃ s : Finset (Q.BoundedQuotient Z S), ∀ y ∉ s,
      (∀ α ∈ D.Γunip, D.invariant α (Q.classTranslate T hT y f) = 0) ∧
      (∀ β ∈ D.ΔEunip, D.endoscopic β (Q.classTranslate T hT y f) = 0) := by
  obtain ⟨-, -, hproj⟩ := hloc
  obtain ⟨s, hs, -⟩ := hproj f
  exact ⟨s, hs f subset_rfl⟩

/-- A cut of a test isolating one translate for the unipotent evaluations. -/
theorem UnipotentLocalizationStatement.cut
    (hloc : UnipotentLocalizationStatement F G Z ζ S T D Q hT q hq hcompact hcut)
    (f : T.space) (z : Q.BoundedQuotient Z S) :
    ∃ g : T.space, T.support g ⊆ T.support f ∧
      (D.StableOrbitalKernels ⟨Sum.inr q, hq⟩ → f ∈ D.stablyNull → g ∈ D.stablyNull) ∧
      (∀ α ∈ D.Γunip, D.invariant α (Q.classTranslate T hT z g) =
        D.invariant α (Q.classTranslate T hT z f)) ∧
      (∀ β ∈ D.ΔEunip, D.endoscopic β (Q.classTranslate T hT z g) =
        D.endoscopic β (Q.classTranslate T hT z f)) ∧
      ∀ y, y ≠ z → (∀ α ∈ D.Γunip, D.invariant α (Q.classTranslate T hT y g) = 0) ∧
        (∀ β ∈ D.ΔEunip, D.endoscopic β (Q.classTranslate T hT y g) = 0) := by
  obtain ⟨-, -, hproj⟩ := hloc
  obtain ⟨-, -, hcutz⟩ := hproj f
  obtain ⟨-, -, g, -, hsub, hsn, hv⟩ := hcutz z
  refine ⟨g, hsub, hsn, fun α hα => ?_, fun β hβ => ?_,
    fun y hy => ⟨fun α hα => ?_, fun β hβ => ?_⟩⟩
  · rw [(hv z).1 α hα, ite_eq_left rfl]
  · rw [(hv z).2 β hβ, ite_eq_left rfl]
  · rw [(hv y).1 α hα, ite_eq_right hy]
  · rw [(hv y).2 β hβ, ite_eq_right hy]

end Localization

/-! ### The extraction -/

section Extraction

open GlobalCentralTorus.UnramifiedProduct

variable [DecidableEq (Place F)] {D : DistributionBasis ζ S T}
    (C : CoefficientFamilies.{u,v,w,r} D) {Q : GlobalCentre G}
    {hT : Q.TranslationInvariant Z S T.space} {q : FinitePlace F} {hq : Sum.inr q ∈ S}
    {hcompact : T.CompactModTorus} {hcut : T.StableCutoffs ⟨Sum.inr q, hq⟩}

theorem extraction_finite
    (hloc : UnipotentLocalizationStatement F G Z ζ S T D Q hT q hq hcompact hcut)
    (f : T.space) :
    (Function.support fun z =>
      (emptyIndexed D).translateEndoscopicUnipotentForm C Q hT C (emptyUnit D) z f -
        (emptyIndexed D).translateUnipotentForm C Q hT (emptyUnit D) z f).Finite := by
  obtain ⟨s, hs⟩ := hloc.vanish f
  refine finite_support_of_forall_notMem s fun y hy => ?_
  have h₁ : ∑ᶠ α ∈ C.ΓEunip, C.aEndEll α * D.invariant α (Q.classTranslate T hT y f) = 0 :=
    finsum_mem_eq_zero_of_forall_eq_zero fun α hα => by rw [(hs y hy).1 α hα.2, mul_zero]
  have h₂ : ∑ᶠ α ∈ D.ΓellUnip, C.aEll α * D.invariant α (Q.classTranslate T hT y f) = 0 :=
    finsum_mem_eq_zero_of_forall_eq_zero fun α hα => by rw [(hs y hy).1 α hα.2, mul_zero]
  show (emptyIndexed D).translateEndoscopicUnipotentForm C Q hT C (emptyUnit D) y f -
      (emptyIndexed D).translateUnipotentForm C Q hT (emptyUnit D) y f = 0
  rw [translateEndoscopicUnipotentForm_emptyUnit, translateUnipotentForm_emptyUnit, h₁, h₂,
    sub_zero]

theorem extraction_stable_finite (h : G.toMultipleGroup.IsQuasiSplit)
    (hloc : UnipotentLocalizationStatement F G Z ζ S T D Q hT q hq hcompact hcut)
    (f : T.space) :
    (Function.support fun z =>
      (emptyIndexed D).translateStableUnipotentForm C Q hT C h (emptyUnit D) z f).Finite := by
  obtain ⟨s, hs⟩ := hloc.vanish f
  refine finite_support_of_forall_notMem s fun y hy => ?_
  show (emptyIndexed D).translateStableUnipotentForm C Q hT C h (emptyUnit D) y f = 0
  rw [translateStableUnipotentForm_emptyUnit]
  exact finsum_mem_eq_zero_of_forall_eq_zero fun β hβ => by rw [(hs y hy).2 β hβ.2, mul_zero]

omit [DecidableEq (Place F)] in
theorem extraction_linearIndependent_invariant
    (hloc : UnipotentLocalizationStatement F G Z ζ S T D Q hT q hq hcompact hcut) :
    LinearIndependent ℂ (fun x : Q.BoundedQuotient Z S × ↥C.ΓEunip =>
      fun f : ↥T.adm => D.invariant x.2.val (Q.classTranslate T hT x.1 f.val)) := by
  refine linearIndependent_prod_of_cut
    (ψ := fun (a : ↥C.ΓEunip) (f : ↥T.adm) => D.invariant a.val f.val)
    (hloc.invariant_independent.mono fun _ h => h.2) ?_ ?_
  · intro z f
    obtain ⟨g, hsub, -, hz, -, hy⟩ := hloc.cut f.val z
    exact ⟨⟨g, GeometricTests.mem_adm_of_support_subset hsub f.prop⟩,
      fun a => hz a.val a.prop.2, fun y hne a => (hy y hne).1 a.val a.prop.2⟩
  · intro z f
    refine ⟨⟨Q.translateTest T hT (Quotient.out z)⁻¹ f.val,
      GlobalCentre.translateTest_mem_adm hT _ f.prop⟩, fun a => ?_⟩
    show D.invariant a.val
      (Q.classTranslate T hT z (Q.translateTest T hT (Quotient.out z)⁻¹ f.val)) = _
    rw [GlobalCentre.classTranslate_translateTest_inv]

theorem extraction_elliptic (hζ : Q.TrivialOnTorusKernel Z S ζ)
    (hloc : UnipotentLocalizationStatement F G Z ζ S T D Q hT q hq hcompact hcut)
    (hell : C.EllipticInputs)
    (hsum : ∀ f ∈ T.adm, (∑ᶠ z,
      ((emptyIndexed D).translateEndoscopicUnipotentForm C Q hT C (emptyUnit D) z f -
        (emptyIndexed D).translateUnipotentForm C Q hT (emptyUnit D) z f)) = 0) :
    ∀ α ∈ C.ΓEunip, C.aEndEll α = C.aEll α := by
  intro α hα
  have hv := hloc.invariant_independent
  have hrel : ∀ f : ↥T.adm, ∑ᶠ α ∈ C.ΓEunip, C.aEndEll α * D.invariant α f.val =
      ∑ᶠ α ∈ D.ΓellUnip, C.aEll α * D.invariant α f.val := by
    intro f
    obtain ⟨g, hsub, -, h1, -, hy⟩ := hloc.cut f.val 1
    have hg := hsum g (GeometricTests.mem_adm_of_support_subset hsub f.prop)
    rw [finsum_eq_single _ 1 fun y hne => ?_] at hg
    · rw [translateEndoscopicUnipotentForm_emptyUnit, translateUnipotentForm_emptyUnit,
        sub_eq_zero] at hg
      have e1 : ∀ α ∈ D.Γunip,
          D.invariant α (Q.classTranslate T hT 1 g) = D.invariant α f.val := fun α hα' => by
        rw [h1 α hα', GlobalCentre.classTranslate_one hT hζ]
      calc ∑ᶠ α ∈ C.ΓEunip, C.aEndEll α * D.invariant α f.val
          = ∑ᶠ α ∈ C.ΓEunip, C.aEndEll α * D.invariant α (Q.classTranslate T hT 1 g) :=
            finsum_mem_congr rfl fun α hα' => by rw [e1 α hα'.2]
        _ = ∑ᶠ α ∈ D.ΓellUnip, C.aEll α * D.invariant α (Q.classTranslate T hT 1 g) := hg
        _ = ∑ᶠ α ∈ D.ΓellUnip, C.aEll α * D.invariant α f.val :=
            finsum_mem_congr rfl fun α hα' => by rw [e1 α hα'.2]
    · rw [translateEndoscopicUnipotentForm_emptyUnit, translateUnipotentForm_emptyUnit]
      have h₁ : ∑ᶠ α ∈ C.ΓEunip, C.aEndEll α * D.invariant α (Q.classTranslate T hT y g) = 0 :=
        finsum_mem_eq_zero_of_forall_eq_zero fun α hα' => by
          rw [(hy y hne).1 α hα'.2, mul_zero]
      have h₂ : ∑ᶠ α ∈ D.ΓellUnip, C.aEll α * D.invariant α (Q.classTranslate T hT y g) = 0 :=
        finsum_mem_eq_zero_of_forall_eq_zero fun α hα' => by
          rw [(hy y hne).1 α hα'.2, mul_zero]
      rw [h₁, h₂, sub_zero]
  have key := indicator_eq_of_finsum_mem_eq hv (s₁ := C.ΓEunip) (c₁ := C.aEndEll)
    (s₂ := D.ΓellUnip) (c₂ := C.aEll) (fun _ hx => hx.1.2) (fun _ hx => hx.1.2)
    ((D.finite_Γunip_inter_support (C.endoscopicCoordinates .elliptic)).subset
      fun _ hx => ⟨hx.1.2, hx.2⟩)
    ((D.finite_Γunip_inter_support (C.invariant .elliptic)).subset fun _ hx => ⟨hx.1.2, hx.2⟩)
    hrel α
  rw [Set.indicator_of_mem hα] at key
  rw [key]
  by_cases h : α ∈ D.ΓellUnip
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]
    by_contra hne
    exact h ⟨(hell.1 α (Ne.symm hne)).1, hα.2⟩

omit [DecidableEq (Place F)] in
theorem extraction_linearIndependent_endoscopic (hζ : Q.TrivialOnTorusKernel Z S ζ)
    (hloc : UnipotentLocalizationStatement F G Z ζ S T D Q hT q hq hcompact hcut)
    (hspan : D.StableSpan) (hker : D.StableOrbitalKernels ⟨Sum.inr q, hq⟩)
    (hτ : ∀ z, ∀ f ∈ D.stablyNull, Q.classTranslate T hT z f ∈ D.stablyNull) :
    LinearIndependent ℂ (fun x : Q.BoundedQuotient Z S × ↥(C.ΔEunip \ C.Δunip) =>
      fun f : ↥(T.adm ⊓ D.stablyNull) => D.endoscopic x.2.val (Q.classTranslate T hT x.1 f.val)) := by
  have hψ := hloc.unstable_independent hspan hker
  refine linearIndependent_prod_of_cut
    (ψ := fun (b : ↥(C.ΔEunip \ C.Δunip)) (f : ↥(T.adm ⊓ D.stablyNull)) =>
      D.endoscopic b.val f.val)
    (hψ.mono C.ΔEunip_diff_subset) ?_ ?_
  · intro z f
    obtain ⟨g, hsub, hsn, -, hz, hy⟩ := hloc.cut f.val z
    have hf := Submodule.mem_inf.mp f.prop
    exact ⟨⟨g, Submodule.mem_inf.mpr
        ⟨GeometricTests.mem_adm_of_support_subset hsub hf.1, hsn hker hf.2⟩⟩,
      fun b => hz b.val b.prop.1.2, fun y hne b => (hy y hne).2 b.val b.prop.1.2⟩
  · intro z f
    have hf := Submodule.mem_inf.mp f.prop
    have hsn : Q.translateTest T hT (Quotient.out z)⁻¹ f.val ∈ D.stablyNull := by
      rw [← Q.classTranslate_mk T hT hζ]
      exact hτ _ _ hf.2
    refine ⟨⟨Q.translateTest T hT (Quotient.out z)⁻¹ f.val, Submodule.mem_inf.mpr
      ⟨GlobalCentre.translateTest_mem_adm hT _ hf.1, hsn⟩⟩, fun b => ?_⟩
    show D.endoscopic b.val
      (Q.classTranslate T hT z (Q.translateTest T hT (Quotient.out z)⁻¹ f.val)) = _
    rw [GlobalCentre.classTranslate_translateTest_inv]

theorem extraction_stable_vanish (hζ : Q.TrivialOnTorusKernel Z S ζ)
    (hloc : UnipotentLocalizationStatement F G Z ζ S T D Q hT q hq hcompact hcut)
    (h : G.toMultipleGroup.IsQuasiSplit)
    (hspan : D.StableSpan) (hker : D.StableOrbitalKernels ⟨Sum.inr q, hq⟩)
    (hsum : ∀ f ∈ T.adm ⊓ D.stablyNull, (∑ᶠ z,
      (emptyIndexed D).translateStableUnipotentForm C Q hT C h (emptyUnit D) z f) = 0) :
    ∀ β ∈ C.ΔEunip, β ∉ C.Δunip → C.bEll h β = 0 := by
  intro β hβ hn
  have hψ := hloc.unstable_independent hspan hker
  have hrel : ∀ f : ↥(T.adm ⊓ D.stablyNull),
      ∑ᶠ β ∈ C.ΔEunip \ D.Δ, C.bEll h β * D.endoscopic β f.val =
        ∑ᶠ β ∈ (∅ : Set D.ΔE), C.bEll h β * D.endoscopic β f.val := by
    intro f
    rw [finsum_mem_empty]
    have hf := Submodule.mem_inf.mp f.prop
    obtain ⟨g, hsub, hsn, -, h1, hy⟩ := hloc.cut f.val 1
    have hg := hsum g (Submodule.mem_inf.mpr
      ⟨GeometricTests.mem_adm_of_support_subset hsub hf.1, hsn hker hf.2⟩)
    rw [finsum_eq_single _ 1 fun y hne => ?_] at hg
    · rw [translateStableUnipotentForm_emptyUnit] at hg
      rw [finsum_mem_inter_support_eq' _ (C.ΔEunip \ D.Δ) C.ΔEunip ?_, ← hg]
      · exact finsum_mem_congr rfl fun β hβ' => by
          rw [h1 β hβ'.2, GlobalCentre.classTranslate_one hT hζ]
      · intro β' hβ'
        refine ⟨fun h' => h'.1, fun h' => ⟨h', fun hΔ => hβ' ?_⟩⟩
        show C.bEll h β' * D.endoscopic β' f.val = 0
        rw [LinearMap.mem_ker.mp (hΔ hf.2), mul_zero]
    · rw [translateStableUnipotentForm_emptyUnit]
      exact finsum_mem_eq_zero_of_forall_eq_zero fun β' hβ' => by
        rw [(hy y hne).2 β' hβ'.2, mul_zero]
  have hβ' : β ∈ C.ΔEunip \ D.Δ := ⟨hβ, fun hΔ => hn ⟨⟨hβ.1, hΔ⟩, hβ.2⟩⟩
  have key := indicator_eq_of_finsum_mem_eq hψ (s₁ := C.ΔEunip \ D.Δ) (c₁ := C.bEll h)
    (s₂ := ∅) (c₂ := C.bEll h) (fun _ hx => ⟨hx.1.1.2, hx.1.2⟩)
    (by rw [Set.empty_inter]; exact Set.empty_subset _)
    ((D.finite_ΔEunip_inter_support (C.residualCoordinates .elliptic)).subset
      fun _ hx => ⟨hx.1.1.2, hx.2⟩)
    (by rw [Set.empty_inter]; exact Set.finite_empty) hrel β
  rw [Set.indicator_of_mem hβ'] at key
  simpa using key

/-- The coefficient extraction follows from the localization of the unipotent
evaluations and from their independence on admissible tests. -/
theorem unipotentCoefficientExtraction_of_localization (hζ : Q.TrivialOnTorusKernel Z S ζ)
    (hloc : UnipotentLocalizationStatement F G Z ζ S T D Q hT q hq hcompact hcut) :
    UnipotentCoefficientExtractionStatement F G Z ζ S T D C Q hT hζ q hq hcompact hcut := by
  unfold UnipotentCoefficientExtractionStatement
  intro τ I u₀ E
  exact ⟨aUnipS_emptyUnit D C, aEndUnipS_emptyUnit D C,
    extraction_finite C hloc, extraction_linearIndependent_invariant C hloc,
    extraction_elliptic C hζ hloc,
    fun h => ⟨bUnipS_emptyUnit D C h, extraction_stable_finite C h hloc,
      fun hspan hker => ⟨extraction_linearIndependent_endoscopic C hζ hloc hspan hker,
        extraction_stable_vanish C hζ hloc h hspan hker⟩⟩⟩

end Extraction

end Langlands.Stabilization.Geometric
