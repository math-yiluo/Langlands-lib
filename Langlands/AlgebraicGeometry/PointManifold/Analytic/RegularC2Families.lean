import Langlands.AlgebraicGeometry.PointManifold.SmoothSchemeTangent
import Langlands.AlgebraicGeometry.PointManifold.Analytic.RegularCharts
import Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Pullback_isAffineOpen_and_exists_algEquiv_tensor_sections_fst_preimage_inf_snd_preimage
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Twice differentiable families of complex points of schemes -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.MonoidalCategory Set Filter Topology
open _root_.AlgebraicGeometry
open scoped ContDiff TensorProduct

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology

attribute [local instance] rationalSchemeTopology

variable {X Y : Over (Spec (CommRingCat.of ℂ))}
variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T]

/-! ## Local values -/

theorem localValue_zero (U : X.left.Opens) (p : RationalPoint ℂ X) :
    localValue X U 0 p = 0 := by
  by_cases hp : p.left (IsLocalRing.closedPoint ℂ) ∈ U
  · rw [localValue_of_mem _ hp, map_zero, map_zero]
  · rw [localValue_of_notMem _ hp]

theorem localValue_pow (U : X.left.Opens) (a : Γ(X.left, U)) (n : ℕ)
    {p : RationalPoint ℂ X} (hp : p.left (IsLocalRing.closedPoint ℂ) ∈ U) :
    localValue X U (a ^ n) p = localValue X U a p ^ n := by
  rw [localValue_of_mem _ hp, localValue_of_mem _ hp, map_pow, map_pow]

/-- Local values are compatible with restriction to smaller opens. -/
theorem localValue_res {U V : X.left.Opens} (hVU : V ≤ U) (a : Γ(X.left, U))
    {p : RationalPoint ℂ X} (hp : p.left (IsLocalRing.closedPoint ℂ) ∈ V) :
    localValue X V (X.left.presheaf.map (homOfLE hVU).op a) p = localValue X U a p := by
  rw [localValue_of_mem _ hp, localValue_of_mem _ (hVU hp), X.left.presheaf.germ_res_apply]

/-- Local values of pullbacks along a morphism, restricted to a smaller open. -/
theorem localValue_appLE (f : X ⟶ Y) {U : Y.left.Opens} {W : X.left.Opens}
    (e : W ≤ f.left ⁻¹ᵁ U) (a : Γ(Y.left, U)) {p : RationalPoint ℂ X}
    (hp : p.left (IsLocalRing.closedPoint ℂ) ∈ W) :
    localValue X W (f.left.appLE U W e a) p = localValue Y U a (p ≫ f) := by
  rw [localValue_comp, ← localValue_res e _ hp]
  rfl

/-- A local function does not vanish on its basic open. -/
theorem localValue_ne_zero {U : X.left.Opens} (h : Γ(X.left, U)) {p : RationalPoint ℂ X}
    (hp : p.left (IsLocalRing.closedPoint ℂ) ∈ X.left.basicOpen h) :
    localValue X U h p ≠ 0 := by
  have hpU : p.left (IsLocalRing.closedPoint ℂ) ∈ U := X.left.basicOpen_le h hp
  rw [localValue_of_mem _ hpU]
  exact ((X.left.mem_basicOpen h _ hpU).1 hp).map (Picard.pointEval X p) |>.ne_zero

/-- On an affine scheme, the local value of a global function is its regular evaluation. -/
theorem localValue_top_eq [IsAffine X.left] (a : Γ(X.left, ⊤)) (p : RationalPoint ℂ X) :
    localValue X ⊤ a p = Analytic.regularEvaluation (rationalPointEquiv ℂ X p) a := by
  rw [localValue_of_mem a (show p.left (IsLocalRing.closedPoint ℂ) ∈ (⊤ : X.left.Opens) from
    trivial), pointEval_germ_eq_appLE]
  have h := congrArg (fun φ : AffineCoordinateRing ℂ X →+* ℂ => φ a)
    (Analytic.regularEvaluation_eq_pullback (rationalPointEquiv ℂ X p))
  refine Eq.trans ?_ h.symm
  rw [rationalPointEquiv_left]
  rfl

/-! ## The point topology of affine schemes -/

theorem continuous_rationalPointEquiv [IsAffine X.left] :
    Continuous (rationalPointEquiv ℂ X) := by
  have h : @Continuous _ _ (rationalPointTopology ℂ X) _ (rationalPointEquiv ℂ X) :=
    continuous_induced_dom
  rwa [rationalPointTopology_eq_rationalSchemeTopology] at h

theorem isInducing_regularEvaluation [IsAffine X.left] :
    IsInducing (fun (p : RationalPoint ℂ X) (a : AffineCoordinateRing ℂ X) =>
      Analytic.regularEvaluation (rationalPointEquiv ℂ X p) a) := by
  rw [← rationalPointTopology_eq_rationalSchemeTopology]
  let _ : TopologicalSpace (RationalPoint ℂ X) := rationalPointTopology ℂ X
  have h1 : IsInducing (rationalPointEquiv ℂ X) := ⟨rfl⟩
  have h2 := (affineSchemePointHomeomorph ℂ X ℂ).isInducing
  have h3 := (AlgPoint.isEmbedding_evaluation (R := ℂ) (A := AffineCoordinateRing ℂ X)
    (S := ℂ)).isInducing
  exact h3.comp (h2.comp h1)

theorem continuousAt_iff_regularEvaluation [IsAffine X.left] {Z : Type*} [TopologicalSpace Z]
    {f : Z → RationalPoint ℂ X} {z₀ : Z} :
    ContinuousAt f z₀ ↔ ∀ a : AffineCoordinateRing ℂ X,
      ContinuousAt (fun z => Analytic.regularEvaluation (rationalPointEquiv ℂ X (f z)) a) z₀ := by
  rw [isInducing_regularEvaluation.continuousAt_iff, continuousAt_pi]
  rfl

/-- Points lying in an open subscheme form an open set. -/
theorem isOpen_setOf_mem (U : X.left.Opens) :
    IsOpen {p : RationalPoint ℂ X | p.left (IsLocalRing.closedPoint ℂ) ∈ U} := by
  have : IsOpenImmersion (openOverι ℂ X U).left := inferInstanceAs (IsOpenImmersion U.ι)
  have h := isOpenEmbedding_rationalSchemePointMap ℂ (openOverι ℂ X U)
  convert h.isOpen_range using 1
  ext p
  constructor
  · intro hp
    obtain ⟨q, hq⟩ := exists_rationalPoint_lift U p hp
    exact ⟨q, hq⟩
  · rintro ⟨q, rfl⟩
    exact mem_of_openOverι U q

/-! ## Regular `C²` families -/

/-- A family `y` of complex points of `X`, indexed by a complex normed space, is *regular `C²`
at `t₀`* if it is continuous at `t₀` and the values along `y` of every local regular function
defined at `y t₀` are twice complex differentiable at `t₀`. -/
def RegularC2At (y : T → RationalPoint ℂ X) (t₀ : T) : Prop :=
  ContinuousAt y t₀ ∧ ∀ (U : X.left.Opens) (a : Γ(X.left, U)),
    (y t₀).left (IsLocalRing.closedPoint ℂ) ∈ U →
      ContDiffAt ℂ 2 (fun t => localValue X U a (y t)) t₀

namespace RegularC2At

variable {y y' : T → RationalPoint ℂ X} {t₀ : T}

theorem continuousAt (hy : RegularC2At y t₀) : ContinuousAt y t₀ := hy.1

theorem contDiffAt (hy : RegularC2At y t₀) {U : X.left.Opens} (a : Γ(X.left, U))
    (hU : (y t₀).left (IsLocalRing.closedPoint ℂ) ∈ U) :
    ContDiffAt ℂ 2 (fun t => localValue X U a (y t)) t₀ :=
  hy.2 U a hU

theorem eventually_mem (hy : RegularC2At y t₀) {U : X.left.Opens}
    (hU : (y t₀).left (IsLocalRing.closedPoint ℂ) ∈ U) :
    ∀ᶠ t in 𝓝 t₀, (y t).left (IsLocalRing.closedPoint ℂ) ∈ U :=
  hy.1.preimage_mem_nhds ((isOpen_setOf_mem U).mem_nhds hU)

theorem congr (hy : RegularC2At y t₀) (h : y =ᶠ[𝓝 t₀] y') : RegularC2At y' t₀ := by
  have h0 : y t₀ = y' t₀ := h.eq_of_nhds
  refine ⟨hy.1.congr h, fun U a hU => ?_⟩
  rw [← h0] at hU
  exact (hy.2 U a hU).congr_of_eventuallyEq (h.mono fun t ht => by
    show localValue X U a (y' t) = localValue X U a (y t)
    rw [ht])

theorem comp_hom (hy : RegularC2At y t₀) (g : X ⟶ Y) : RegularC2At (fun t => y t ≫ g) t₀ := by
  refine ⟨(continuous_rationalSchemePointMap ℂ g).continuousAt.comp hy.1, fun U a hU => ?_⟩
  simp only [localValue_comp]
  exact hy.2 _ _ hU

theorem comp_contDiffAt {T' : Type*} [NormedAddCommGroup T'] [NormedSpace ℂ T']
    {g : T' → T} {s₀ : T'} (hy : RegularC2At y (g s₀)) (hg : ContDiffAt ℂ 2 g s₀) :
    RegularC2At (fun s => y (g s)) s₀ :=
  ⟨hy.1.comp hg.continuousAt, fun U a hU => (hy.2 U a hU).comp s₀ hg⟩

end RegularC2At

theorem regularC2At_const (p : RationalPoint ℂ X) (t₀ : T) :
    RegularC2At (fun _ : T => p) t₀ :=
  ⟨continuousAt_const, fun _ _ _ => contDiffAt_const⟩

/-- On an affine scheme it suffices to test global functions. -/
theorem regularC2At_of_isAffine [IsAffine X.left] {y : T → RationalPoint ℂ X} {t₀ : T}
    (h : ∀ a : Γ(X.left, ⊤), ContDiffAt ℂ 2 (fun t => localValue X ⊤ a (y t)) t₀) :
    RegularC2At y t₀ := by
  have hcont : ContinuousAt y t₀ := by
    rw [continuousAt_iff_regularEvaluation]
    intro a
    have := (h a).continuousAt
    simpa only [localValue_top_eq] using this
  refine ⟨hcont, fun U a hU => ?_⟩
  obtain ⟨f, hfU, hf⟩ := (isAffineOpen_top X.left).exists_basicOpen_le
    (V := U) ⟨_, hU⟩ trivial
  have := (isAffineOpen_top X.left).isLocalization_basicOpen f
  obtain ⟨⟨c, ⟨_, n, rfl⟩⟩, hc⟩ := IsLocalization.surj (Submonoid.powers f)
    (X.left.presheaf.map (homOfLE hfU).op a)
  have hval : ∀ p : RationalPoint ℂ X, p.left (IsLocalRing.closedPoint ℂ) ∈ X.left.basicOpen f →
      localValue X U a p = localValue X ⊤ c p / localValue X ⊤ f p ^ n := by
    intro p hp
    have hne : localValue X ⊤ f p ^ n ≠ 0 := pow_ne_zero _ (localValue_ne_zero f hp)
    rw [eq_div_iff hne]
    have e := congrArg (fun z => localValue X (X.left.basicOpen f) z p) hc
    simp only [localValue_mul] at e
    have e1 : algebraMap Γ(X.left, ⊤) Γ(X.left, X.left.basicOpen f) c =
        X.left.presheaf.map (homOfLE (X.left.basicOpen_le f)).op c := rfl
    have e2 : algebraMap Γ(X.left, ⊤) Γ(X.left, X.left.basicOpen f) (f ^ n) =
        X.left.presheaf.map (homOfLE (X.left.basicOpen_le f)).op (f ^ n) := rfl
    rw [e1, e2, localValue_res, localValue_res, localValue_res, localValue_pow ⊤ f n (p := p) trivial] at e
    · exact e
    all_goals exact hp
  have hf' : (y t₀).left (IsLocalRing.closedPoint ℂ) ∈ X.left.basicOpen f := hf
  have hev : ∀ᶠ t in 𝓝 t₀, (y t).left (IsLocalRing.closedPoint ℂ) ∈ X.left.basicOpen f :=
    hcont.preimage_mem_nhds ((isOpen_setOf_mem (X := X) (X.left.basicOpen f)).mem_nhds hf')
  refine (((h c).div ((h f).pow n) (pow_ne_zero _ (localValue_ne_zero f hf')))).congr_of_eventuallyEq
    ?_
  filter_upwards [hev] with t ht
  exact hval _ ht

/-- Lifting a family to an affine open subscheme. -/
theorem regularC2At_openOver {U : X.left.Opens} (hU : IsAffineOpen U)
    {y : T → RationalPoint ℂ X} {z : T → RationalPoint ℂ (openOver ℂ X U)} {t₀ : T}
    (hz : ∀ᶠ t in 𝓝 t₀, z t ≫ openOverι ℂ X U = y t)
    (h : ∀ a : Γ(X.left, U), ContDiffAt ℂ 2 (fun t => localValue X U a (y t)) t₀) :
    RegularC2At z t₀ := by
  have : IsAffine (openOver ℂ X U).left := hU
  apply regularC2At_of_isAffine
  intro b
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (U.ι.appLE U ⊤ U.ι_preimage_self.ge)).2 b
  refine (h a).congr_of_eventuallyEq ?_
  filter_upwards [hz] with t ht
  rw [localValue_top_eq, ← ht, localValue_openOver U U le_rfl a (z t)]

/-- The criterion on an affine open neighbourhood: it suffices to test the functions on it. -/
theorem regularC2At_of_isAffineOpen {U : X.left.Opens} (hU : IsAffineOpen U)
    {y : T → RationalPoint ℂ X} {t₀ : T}
    (hmem : ∀ᶠ t in 𝓝 t₀, (y t).left (IsLocalRing.closedPoint ℂ) ∈ U)
    (h : ∀ a : Γ(X.left, U), ContDiffAt ℂ 2 (fun t => localValue X U a (y t)) t₀) :
    RegularC2At y t₀ := by
  classical
  have h₀ : (y t₀).left (IsLocalRing.closedPoint ℂ) ∈ U := hmem.self_of_nhds
  let z : T → RationalPoint ℂ (openOver ℂ X U) := fun t =>
    if ht : (y t).left (IsLocalRing.closedPoint ℂ) ∈ U then
      (exists_rationalPoint_lift U (y t) ht).choose
    else (exists_rationalPoint_lift U (y t₀) h₀).choose
  have hz : ∀ᶠ t in 𝓝 t₀, z t ≫ openOverι ℂ X U = y t := by
    filter_upwards [hmem] with t ht
    simp only [z, ht, ↓reduceDIte]
    exact (exists_rationalPoint_lift U (y t) ht).choose_spec
  exact ((regularC2At_openOver hU hz h).comp_hom (openOverι ℂ X U)).congr hz

/-- Regularity can be tested after a closed immersion. -/
theorem RegularC2At.of_comp_closedImmersion (i : X ⟶ Y) [IsClosedImmersion i.left]
    {z : T → RationalPoint ℂ X} {t₀ : T} (hz : RegularC2At (fun t => z t ≫ i) t₀) :
    RegularC2At z t₀ := by
  obtain ⟨V, hV, hmem, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (x := (z t₀ ≫ i).left (IsLocalRing.closedPoint ℂ)) trivial
  refine regularC2At_of_isAffineOpen (hV.preimage i.left)
    ((hz.eventually_mem hmem).mono fun t ht => ht) fun a => ?_
  obtain ⟨c, rfl⟩ := i.left.app_surjective V hV a
  have := hz.2 V c hmem
  simpa only [localValue_comp] using this

/-! ## Pairs of families -/

section Pairs

variable {X₁ X₂ : Over (Spec (CommRingCat.of ℂ))}

/-- Pairing two regular families into the product over `ℂ`. -/
theorem RegularC2At.prodLift {x₁ : T → RationalPoint ℂ X₁} {x₂ : T → RationalPoint ℂ X₂}
    {t₀ : T} (h₁ : RegularC2At x₁ t₀) (h₂ : RegularC2At x₂ t₀) :
    RegularC2At (fun t => lift (x₁ t) (x₂ t)) t₀ := by
  obtain ⟨U₁, hU₁, hm₁, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (x := (x₁ t₀).left (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨U₂, hU₂, hm₂, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (x := (x₂ t₀).left (IsLocalRing.closedPoint ℂ)) trivial
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom X₁.hom U₁
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom X₂.hom U₂
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom (pullback.fst X₁.hom X₂.hom ≫ X₁.hom)
    (pullback.fst X₁.hom X₂.hom ⁻¹ᵁ U₁ ⊓ pullback.snd X₁.hom X₂.hom ⁻¹ᵁ U₂)
  obtain ⟨hW, e, he⟩ :=
    Scheme.Pullback.isAffineOpen_and_exists_algEquiv_tensor_sections_fst_preimage_inf_snd_preimage
      X₁.hom X₂.hom U₁ hU₁ U₂ hU₂
  have hmem1 : ∀ t, (x₁ t).left (IsLocalRing.closedPoint ℂ) ∈ U₁ →
      (lift (x₁ t) (x₂ t)).left (IsLocalRing.closedPoint ℂ) ∈
        pullback.fst X₁.hom X₂.hom ⁻¹ᵁ U₁ := by
    intro t ht
    change ((lift (x₁ t) (x₂ t) ≫ fst X₁ X₂).left) (IsLocalRing.closedPoint ℂ) ∈ U₁
    rw [lift_fst]
    exact ht
  have hmem2 : ∀ t, (x₂ t).left (IsLocalRing.closedPoint ℂ) ∈ U₂ →
      (lift (x₁ t) (x₂ t)).left (IsLocalRing.closedPoint ℂ) ∈
        pullback.snd X₁.hom X₂.hom ⁻¹ᵁ U₂ := by
    intro t ht
    change ((lift (x₁ t) (x₂ t) ≫ snd X₁ X₂).left) (IsLocalRing.closedPoint ℂ) ∈ U₂
    rw [lift_snd]
    exact ht
  have hev : ∀ᶠ t in 𝓝 t₀, (x₁ t).left (IsLocalRing.closedPoint ℂ) ∈ U₁ ∧
      (x₂ t).left (IsLocalRing.closedPoint ℂ) ∈ U₂ :=
    (h₁.eventually_mem hm₁).and (h₂.eventually_mem hm₂)
  have hevW : ∀ᶠ t in 𝓝 t₀, (lift (x₁ t) (x₂ t)).left (IsLocalRing.closedPoint ℂ) ∈
      pullback.fst X₁.hom X₂.hom ⁻¹ᵁ U₁ ⊓ pullback.snd X₁.hom X₂.hom ⁻¹ᵁ U₂ :=
    hev.mono fun t ht => TopologicalSpace.Opens.mem_inf.2 ⟨hmem1 t ht.1, hmem2 t ht.2⟩
  refine regularC2At_of_isAffineOpen hW hevW fun c => ?_
  obtain ⟨u, rfl⟩ := e.surjective c
  induction u with
  | tmul a b =>
    rw [he]
    refine ((h₁.2 U₁ a hm₁).mul (h₂.2 U₂ b hm₂)).congr_of_eventuallyEq ?_
    filter_upwards [hevW] with t hW'
    rw [localValue_mul]
    have k1 := localValue_appLE (fst X₁ X₂) (U := U₁)
      (W := pullback.fst X₁.hom X₂.hom ⁻¹ᵁ U₁ ⊓ pullback.snd X₁.hom X₂.hom ⁻¹ᵁ U₂)
      inf_le_left a hW'
    have k2 := localValue_appLE (snd X₁ X₂) (U := U₂)
      (W := pullback.fst X₁.hom X₂.hom ⁻¹ᵁ U₁ ⊓ pullback.snd X₁.hom X₂.hom ⁻¹ᵁ U₂)
      inf_le_right b hW'
    rw [lift_fst] at k1
    rw [lift_snd] at k2
    exact congrArg₂ (· * ·) k1 k2
  | add u v hu hv =>
    rw [map_add]
    exact (hu.add hv).congr_of_eventuallyEq
      (Eventually.of_forall fun t => localValue_add _ _ _ _)

variable {B : Over (Spec (CommRingCat.of ℂ))} (u₁ : X₁ ⟶ B) (u₂ : X₂ ⟶ B)

/-- The fibre product of `X₁` and `X₂` over `B`, as a scheme over `ℂ`. -/
abbrev fiberProd : Over (Spec (CommRingCat.of ℂ)) :=
  Over.mk (pullback.fst u₁.left u₂.left ≫ X₁.hom)

theorem fiberProd_condition :
    pullback.fst u₁.left u₂.left ≫ X₁.hom = pullback.snd u₁.left u₂.left ≫ X₂.hom := by
  rw [← Over.w u₁, ← Over.w u₂, pullback.condition_assoc]

/-- The comparison map from the fibre product over `B` to the product over `ℂ`. -/
def fiberProdι : fiberProd u₁ u₂ ⟶ X₁ ⊗ X₂ :=
  Over.homMk (pullback.lift (pullback.fst u₁.left u₂.left) (pullback.snd u₁.left u₂.left)
    (fiberProd_condition u₁ u₂)) (by
      change pullback.lift _ _ _ ≫ pullback.fst X₁.hom X₂.hom ≫ X₁.hom = _
      rw [pullback.lift_fst_assoc]
      rfl)

instance [IsSeparated B.hom] : IsClosedImmersion (fiberProdι u₁ u₂).left := by
  have h₁ : u₁.left ≫ B.hom = X₁.hom := Over.w u₁
  have h₂ : u₂.left ≫ B.hom = X₂.hom := Over.w u₂
  have e : (fiberProdι u₁ u₂).left =
      pullback.mapDesc u₁.left u₂.left B.hom ≫ (pullback.congrHom h₁ h₂).hom := by
    apply pullback.hom_ext
    · change pullback.lift _ _ _ ≫ pullback.fst _ _ = _
      simp [pullback.mapDesc]
    · change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
      simp [pullback.mapDesc]
  rw [e]
  infer_instance

variable {u₁ u₂}

/-- The point of the fibre product given by two points with the same image in `B`. -/
def fiberPair (x₁ : RationalPoint ℂ X₁) (x₂ : RationalPoint ℂ X₂) (h : x₁ ≫ u₁ = x₂ ≫ u₂) :
    RationalPoint ℂ (fiberProd u₁ u₂) :=
  Over.homMk (pullback.lift x₁.left x₂.left (by
      have := congrArg CommaMorphism.left h
      simpa only [Over.comp_left] using this)) (by
    change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ X₁.hom = 𝟙 _
    rw [pullback.lift_fst_assoc]
    exact Over.w x₁)

@[simp] theorem fiberPair_left (x₁ : RationalPoint ℂ X₁) (x₂ : RationalPoint ℂ X₂)
    (h : x₁ ≫ u₁ = x₂ ≫ u₂) :
    (fiberPair x₁ x₂ h).left = pullback.lift x₁.left x₂.left (by
      have := congrArg CommaMorphism.left h
      simpa only [Over.comp_left] using this) := rfl

theorem fiberPair_fiberProdι (x₁ : RationalPoint ℂ X₁) (x₂ : RationalPoint ℂ X₂)
    (h : x₁ ≫ u₁ = x₂ ≫ u₂) :
    fiberPair x₁ x₂ h ≫ fiberProdι u₁ u₂ = lift x₁ x₂ := by
  apply Over.OverMorphism.ext
  change pullback.lift _ _ _ ≫ pullback.lift _ _ _ = (lift x₁ x₂).left
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
    change _ = (lift x₁ x₂ ≫ fst X₁ X₂).left
    rw [lift_fst]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    change _ = (lift x₁ x₂ ≫ snd X₁ X₂).left
    rw [lift_snd]

/-- Pairing two regular families with the same image in a separated `B` into the fibre
product over `B`. -/
theorem RegularC2At.fiberPair [IsSeparated B.hom] {x₁ : T → RationalPoint ℂ X₁}
    {x₂ : T → RationalPoint ℂ X₂} {z : T → RationalPoint ℂ (fiberProd u₁ u₂)} {t₀ : T}
    (h₁ : RegularC2At x₁ t₀) (h₂ : RegularC2At x₂ t₀)
    (hz : ∀ᶠ t in 𝓝 t₀, ∃ h : x₁ t ≫ u₁ = x₂ t ≫ u₂, z t = PointManifold.fiberPair (x₁ t) (x₂ t) h) :
    RegularC2At z t₀ := by
  apply RegularC2At.of_comp_closedImmersion (fiberProdι u₁ u₂)
  refine (h₁.prodLift h₂).congr ?_
  filter_upwards [hz] with t ht
  obtain ⟨h, ht⟩ := ht
  rw [ht, fiberPair_fiberProdι]

end Pairs

/-! ## Regular charts -/

section Charts

variable [IsAffine X.left] {d : ℕ} (c : Analytic.RegularChart ℂ X d)

/-- The inverse of a regular chart is a regular `C²` family. -/
theorem regularC2At_chart_symm {v₀ : Fin d → ℂ} (hv : v₀ ∈ c.homeomorph.target) :
    RegularC2At (fun v => (rationalPointEquiv ℂ X).symm (c.homeomorph.symm v)) v₀ := by
  apply regularC2At_of_isAffine
  intro a
  have h := (c.contDiffOn_inverse_evaluation a).contDiffAt (c.homeomorph.open_target.mem_nhds hv)
  simp only [localValue_top_eq, Equiv.apply_symm_apply]
  exact h.of_le le_top

/-- A regular chart is `C²` along a regular `C²` family. -/
theorem RegularC2At.contDiffAt_chart {y : T → RationalPoint ℂ X} {t₀ : T}
    (hy : RegularC2At y t₀) (hs : rationalPointEquiv ℂ X (y t₀) ∈ c.homeomorph.source) :
    ContDiffAt ℂ 2 (fun t => c.homeomorph (rationalPointEquiv ℂ X (y t))) t₀ := by
  have hev : ∀ᶠ t in 𝓝 t₀, rationalPointEquiv ℂ X (y t) ∈ c.homeomorph.source :=
    (continuous_rationalPointEquiv.continuousAt.comp hy.1).preimage_mem_nhds
      (c.homeomorph.open_source.mem_nhds hs)
  refine contDiffAt_pi.2 fun i => ?_
  have hnum := hy.2 ⊤ (c.numerator i) trivial
  have hden := hy.2 ⊤ (c.denominator i) trivial
  simp only [localValue_top_eq] at hnum hden
  refine (hnum.div hden (c.denominator_ne_zero _ hs i)).congr_of_eventuallyEq ?_
  filter_upwards [hev] with t ht
  exact c.apply_eq _ ht i

end Charts

end Langlands.AlgebraicGeometry.PointManifold
