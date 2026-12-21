import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallSmooth
import Langlands.Representation.RealReductive.InductionCompactPicture

/-! # Pulling back a regular wall operator to the parameter space -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open Langlands.RealReductive Langlands.Archimedean
open Filter Function _root_.Topology
open scoped _root_.Topology

universe u v b c i

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,c} Q.zeroLeviSubgroup}
  {x ν : P.ComplexDual} {y μ : Q.ComplexDual}

section Pictures

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

private def move (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (x ν : P.ComplexDual) : P.normalizedInductionSpace σ x ≃ₗᵢ[ℂ] P.normalizedInductionSpace σ ν :=
  LinearIsometryEquiv.ofEq _ _ (P.normalizedInductionSpace_eq σ x ν)

private theorem move_embed (F : P.normalizedInductionSmooth σ x) :
    move σ x ν (P.normalizedInductionEmbed σ x F) =
      P.normalizedInductionEmbed σ ν (flatTransport σ x ν F) := by
  apply Subtype.ext
  rw [move, LinearIsometryEquiv.coe_ofEq_apply, embed_flatTransport]

theorem norm_flatTransport (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (x ν : P.ComplexDual) (F : P.normalizedInductionSmooth σ x) :
    ‖P.normalizedInductionEmbed σ ν (flatTransport σ x ν F)‖ =
      ‖P.normalizedInductionEmbed σ x F‖ := by
  rw [← move_embed, LinearIsometryEquiv.norm_map]

theorem picture_change {ν' : P.ComplexDual} {μ' : Q.ComplexDual}
    (D : (Ind P σ ν').IntertwiningMap (Ind Q τ μ')) (F : P.normalizedInductionSmooth σ x) :
    flatTransport τ μ y (inPicture ν μ D (flatTransport σ x ν F)) = inPicture x y D F := by
  simp only [inPicture_apply, flatTransport_trans]

theorem picture_eq_of_eq {ν' : P.ComplexDual} {μ' : Q.ComplexDual}
    {ν'' : P.ComplexDual} {μ'' : Q.ComplexDual}
    {D : (Ind P σ ν').IntertwiningMap (Ind Q τ μ')}
    {D' : (Ind P σ ν'').IntertwiningMap (Ind Q τ μ'')}
    (h : inPicture ν μ D = inPicture ν μ D') (x : P.ComplexDual) (y : Q.ComplexDual) :
    inPicture x y D = inPicture x y D' := by
  apply LinearMap.ext
  intro F
  rw [← picture_change (ν := ν) (μ := μ) D F, h, picture_change]

end Pictures

variable {E : Type i} {r : E → P.ComplexDual} {s : E → Q.ComplexDual} {π : E → ℂ}
  {J T : ∀ t, (Ind P σ (r t)).IntertwiningMap (Ind Q τ (s t))}
  {a : ℂ} {l : Filter ℂ} {p : ℂ → P.ComplexDual} {q : ℂ → Q.ComplexDual}
  {A D : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))}
  {c : ℂ → ℂ} {S : (Ind P σ (p a)).IntertwiningMap (Ind Q τ (q a))}

/-- Equality of the full and one-dimensional families in fixed pictures, on
all fibers of the coordinate above a set belonging to `l`. -/
def Along (π : E → ℂ) (l : Filter ℂ)
    (J : ∀ t, (Ind P σ (r t)).IntertwiningMap (Ind Q τ (s t)))
    (D : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))) : Prop :=
  ∀ᶠ z in l, ∀ t, π t = z → ∀ x y, inPicture x y (J t) = inPicture x y (D z)

theorem Along.of_picture (x : P.ComplexDual) (y : Q.ComplexDual)
    (h : ∀ᶠ z in l, ∀ t, π t = z → inPicture x y (J t) = inPicture x y (D z)) :
    Along π l J D :=
  h.mono fun _ hz t ht => picture_eq_of_eq (hz t ht)

theorem SpecialValue.analyticAt_picture (h : SpecialValue A c a S)
    (x : P.ComplexDual) (y : Q.ComplexDual) (F : P.normalizedInductionSmooth σ x)
    (L : Q.normalizedInductionSpace τ y →L[ℂ] ℂ) :
    AnalyticAt ℂ (pictureCoefficient x y (normalized A c a S) F L) a := by
  apply (h.analyticAt (flatTransport σ x (p a) F)
    (L.comp (move τ (q a) y).toContinuousLinearEquiv.toContinuousLinearMap)).congr
  apply Eventually.of_forall
  intro z
  change L (move τ (q a) y (Q.normalizedInductionEmbed τ (q a)
    (inPicture (p a) (q a) (normalized A c a S z) (flatTransport σ x (p a) F)))) = _
  rw [move_embed, picture_change]
  rfl

theorem Along.analyticAt [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ht : Along π (𝓝 a) T (normalized A c a S)) (h : SpecialValue A c a S) {t : E}
    (hπ : AnalyticAt ℂ π t) (ha : π t = a) (x : P.ComplexDual) (y : Q.ComplexDual)
    (F : P.normalizedInductionSmooth σ x) (L : Q.normalizedInductionSpace τ y →L[ℂ] ℂ) :
    AnalyticAt ℂ (pictureCoefficient x y T F L) t := by
  subst a
  apply ((h.analyticAt_picture x y F L).comp hπ).congr
  filter_upwards [hπ.continuousAt.tendsto.eventually ht] with w hw
  simp only [comp_apply, pictureCoefficient, hw w rfl x y]

theorem Along.isometry (ht : Along π (𝓝 a) T (normalized A c a S)) (h : SpecialValue A c a S)
    {t : E} (ha : π t = a) (F : P.normalizedInductionSmooth σ (r t)) :
    ‖Q.normalizedInductionEmbed τ (s t) (T t F)‖ =
      ‖P.normalizedInductionEmbed σ (r t) F‖ := by
  have he := (Filter.Eventually.self_of_nhds ht) t ha (r t) (s t)
  rw [normalized_same] at he
  rw [← inPicture_base, he, inPicture_apply, norm_flatTransport, h.2.2, norm_flatTransport]

theorem Along.inverse {T' : ∀ t, (Ind Q τ (s t)).IntertwiningMap (Ind P σ (r t))}
    {D' : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind P σ (p z))}
    (ht : Along π l T D) (ht' : Along π l T' D')
    (hi : ∀ᶠ z in l, LeftInverse (D' z) (D z) ∧ RightInverse (D' z) (D z)) :
    ∀ᶠ z in l, ∀ t, π t = z → LeftInverse (T' t) (T t) ∧ RightInverse (T' t) (T t) := by
  filter_upwards [ht, ht', hi] with z hz hz' h
  intro t he
  constructor
  · intro F
    rw [← inPicture_base (A := T t), ← inPicture_base (A := T' t), hz t he, hz' t he]
    simp only [inPicture_apply, flatTransport_trans, flatTransport_self, h.1 _]
  · intro F
    rw [← inPicture_base (A := T' t), ← inPicture_base (A := T t), hz t he, hz' t he]
    simp only [inPicture_apply, flatTransport_trans, flatTransport_self, h.2 _]

theorem Along.continuous (ht : Along π (𝓝 a) T (normalized A c a S)) (h : SpecialValue A c a S)
    (hσ : σ.IsUnitary) (hτ : τ.IsUnitary) {t : E} (ha : π t = a) :
    Continuous[P.smoothInductionTopology σ (r t), Q.smoothInductionTopology τ (s t)] (T t) :=
  continuous_smooth_isometry hσ hτ (T t).toLinearMap (ht.isometry h ha)

open scoped ComplexConjugate in
theorem isometry_on_approach {B : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind P σ (p z))}
    {m d : ℂ → ℂ}
    (hprod : ∀ᶠ z in l, ProductScalar (A z).toLinearMap (B z).toLinearMap (m z))
    (hn : ∀ᶠ z in l, c z * d z * m z = 1)
    (hadj : ∀ᶠ z in l, Paired (P.normalizedInductionEmbed σ (p z))
      (Q.normalizedInductionEmbed τ (q z)) (A z).toLinearMap (B z).toLinearMap)
    (hconj : ∀ᶠ z in l, d z = conj (c z)) :
    ∀ᶠ z in l, ∀ F, ‖Q.normalizedInductionEmbed τ (q z) (c z • A z F)‖ =
      ‖P.normalizedInductionEmbed σ (p z) F‖ := by
  filter_upwards [hprod, hn, hadj, hconj] with z hp hn' ha hd
  exact (ha.rescale hd).isometry (hp.rescale hn').1

private theorem tendsto_flatTransport (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (x ν : P.ComplexDual) {f : ℂ → P.normalizedInductionSmooth σ x}
    {F : P.normalizedInductionSmooth σ x} (hf : Tendsto
      (fun z => P.normalizedInductionEmbed σ x (f z)) l (𝓝 (P.normalizedInductionEmbed σ x F))) :
    Tendsto (fun z => P.normalizedInductionEmbed σ ν (flatTransport σ x ν (f z))) l
      (𝓝 (P.normalizedInductionEmbed σ ν (flatTransport σ x ν F))) := by
  simp only [← move_embed]
  exact ((move σ x ν).continuous.tendsto _).comp hf

attribute [local instance high] ParabolicPair.smoothInductionTopology

theorem SpecialValue.vary_picture (h : SpecialValue A c a S) (hl : l ≤ 𝓝[≠] a)
    (hi : ∀ᶠ z in l, ∀ F, ‖Q.normalizedInductionEmbed τ (q z) (c z • A z F)‖ =
      ‖P.normalizedInductionEmbed σ (p z) F‖)
    (x : P.ComplexDual) (y : Q.ComplexDual) (f : ℂ → P.normalizedInductionSmooth σ x)
    (F : P.normalizedInductionSmooth σ x) (hf : Tendsto
      (fun z => P.normalizedInductionEmbed σ x (f z)) l (𝓝 (P.normalizedInductionEmbed σ x F))) :
    Tendsto (fun z => Q.normalizedInductionEmbed τ y (inPicture x y (c z • A z) (f z))) l
      (𝓝 (Q.normalizedInductionEmbed τ y (inPicture x y S F))) := by
  have hi' : ∀ᶠ z in l, ∀ V,
      ‖embed τ (q a) (c z • inPicture (p a) (q a) (A z) V)‖ = ‖embed σ (p a) V‖ := by
    filter_upwards [hi] with z hz
    intro V
    change ‖Q.normalizedInductionEmbed τ (q a) (c z • inPicture (p a) (q a) (A z) V)‖ =
      ‖P.normalizedInductionEmbed σ (p a) V‖
    rw [inPicture_apply, ← map_smul, norm_flatTransport, hz, norm_flatTransport]
  have hg := h.1.vary (j := embed σ (p a)) hl hi'
    (u := fun z => flatTransport σ x (p a) (f z)) (v := flatTransport σ x (p a) F)
    (tendsto_flatTransport σ x (p a) hf)
  have hg' := tendsto_flatTransport τ (q a) y
    (f := fun z => c z • inPicture (p a) (q a) (A z) (flatTransport σ x (p a) (f z)))
    (F := S (flatTransport σ x (p a) F)) hg
  apply hg'.congr'
  exact Eventually.of_forall fun z => congrArg (Q.normalizedInductionEmbed τ y) (by
    rw [← inPicture_smul, picture_change])

/-- Lift the punctured transverse coordinate to every point of the central fiber. -/
def HasLifts (π : E → ℂ) (r : E → P.ComplexDual) (s : E → Q.ComplexDual)
    (l : Filter ℂ) (a : ℂ) : Prop :=
  ∀ t, π t = a → ∃ u : ℂ → E, (∀ᶠ z in l, π (u z) = z) ∧
    Tendsto (r ∘ u) l (𝓝 (r t)) ∧ Tendsto (s ∘ u) l (𝓝 (s t))

theorem hasLifts_linear [NormedAddCommGroup E] [NormedSpace ℂ E] (π : E →L[ℂ] ℂ)
    (v : E) (hv : π v = 1) (hr : Continuous r) (hs : Continuous s) (hl : l ≤ 𝓝[≠] a) :
    HasLifts π r s l a := by
  intro t ht
  let u : ℂ → E := fun z => t + (z - a) • v
  have hu : Tendsto u l (𝓝 t) := by
    have hc : Continuous u := continuous_const.add
      ((continuous_id.sub continuous_const).smul continuous_const)
    have he : u a = t := by simp [u]
    exact he ▸ (hc.tendsto a).mono_left (hl.trans nhdsWithin_le_nhds)
  refine ⟨u, Eventually.of_forall fun z => ?_, (hr.tendsto t).comp hu, (hs.tendsto t).comp hu⟩
  simp [u, ht, hv]

set_option maxHeartbeats 700000 in
/-- Extend the operator on an entire parameter fiber. Equality of the
unnormalized pictures is needed only off that fiber. -/
theorem SpecialValue.extend [l.NeBot] (h : SpecialValue A c a S) (hl : l ≤ 𝓝[≠] a)
    (hi : ∀ᶠ z in l, ∀ F, ‖Q.normalizedInductionEmbed τ (q z) (c z • A z F)‖ =
      ‖P.normalizedInductionEmbed σ (p z) F‖)
    (hu : HasLifts π r s l a) (hd : Along π (𝓝[≠] a) J A) :
    ∃ T : ∀ t, (Ind P σ (r t)).IntertwiningMap (Ind Q τ (s t)),
      (∀ t, π t ≠ a → T t = c (π t) • J t) ∧ Along π (𝓝 a) T (normalized A c a S) := by
  have hex (t : E) : ∃ W : (Ind P σ (r t)).IntertwiningMap (Ind Q τ (s t)),
      (π t ≠ a → W = c (π t) • J t) ∧ (π t = a → W.toLinearMap = inPicture (r t) (s t) S) := by
    by_cases ht : π t = a
    · obtain ⟨u, he, hr, hs⟩ := hu t ht
      have hW := intertwines_of_picture_limit hr hs (fun z => c z • J (u z))
        (inPicture (r t) (s t) S)
      have hw : ∀ g F, inPicture (r t) (s t) S (Ind P σ (r t) g F) =
          Ind Q τ (s t) g (inPicture (r t) (s t) S F) := by
        apply hW
        intro f F hf
        apply (h.vary_picture hl hi (r t) (s t) f F hf).congr'
        filter_upwards [he, Filter.Eventually.filter_mono hl hd] with z hz hz'
        rw [inPicture_smul, inPicture_smul, hz' (u z) hz]
      exact ⟨⟨_, fun g => LinearMap.ext (hw g)⟩, fun hne => (hne ht).elim, fun _ => rfl⟩
    exact ⟨_, fun _ => rfl, fun he => (ht he).elim⟩
  choose T hT hT' using hex
  refine ⟨T, hT, ?_⟩
  apply (eventually_nhdsWithin_iff.mp hd).mono
  intro z hz t ht x y
  by_cases he : z = a
  · rw [he, normalized_same]
    apply picture_eq_of_eq (ν := r t) (μ := s t)
    exact LinearMap.ext fun F => (inPicture_base _ F).trans
      (DFunLike.congr_fun (hT' t (ht.trans he)) F)
  rw [hT t (ht ▸ he), ht, normalized_ne _ he]
  exact LinearMap.ext fun F => by rw [inPicture_smul, inPicture_smul, hz he t ht]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
