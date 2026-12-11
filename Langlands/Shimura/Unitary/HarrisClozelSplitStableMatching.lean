import Langlands.Shimura.Unitary.HarrisClozelAbstractStableMatching
import Langlands.Shimura.Unitary.HarrisClozelSplitOrbital

/-! # Stable matching for the exchange twist

On `G × H` with the exchange twist `(a, b) ↦ (e b, e⁻¹ a)` of an isomorphism `e : H ≃ₜ* G`, the
fixed points are the graph of `e⁻¹`. For a point `p = (p₁, e⁻¹ p₁)` whose centralizer in `G` is
commutative and whose conjugacy orbit is closed, the tensor `φ ⊗ ψ` and the convolution
`φ * (ψ ∘ e⁻¹)` match stably. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open Topology MeasureTheory MeasureTheory.Measure
open Langlands.TraceFormula Langlands.QuotientIntegration Langlands.Shimura.KottwitzLocal
open Langlands.BaseChange
open scoped NNReal ENNReal

namespace Langlands.Shimura.HarrisClozel

attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace subgroupBorelSpace' subgroupSecondCountable'

section Exchange

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  (e : H ≃ₜ* G)

/-- The exchange twist as an endomorphism of `G × H`. -/
abbrev exchangeTwistHom : G × H →* G × H :=
  MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv (exchangeTwist e))

/-- The graph `g ↦ (g, e⁻¹ g)` of `e⁻¹`, onto the fixed points of the exchange twist. -/
def exchangeGraph : G →* G × H :=
  (MonoidHom.id G).prod e.symm.toMulEquiv.toMonoidHom

@[simp] theorem exchangeGraph_apply (g : G) : exchangeGraph e g = (g, e.symm g) := rfl

theorem exchangeTwistHom_involutive (c : G × H) :
    exchangeTwistHom e (exchangeTwistHom e c) = c := by
  change exchangeTwist e (exchangeTwist e c) = c
  simp

theorem exchangeTwistHom_graph (g : G) : exchangeTwistHom e (exchangeGraph e g) = exchangeGraph e g := by
  change exchangeTwist e (g, e.symm g) = (g, e.symm g)
  simp

theorem exists_exchangeGraph_eq (c : G × H) (hc : exchangeTwistHom e c = c) :
    ∃ g, exchangeGraph e g = c :=
  ⟨c.1, Prod.ext rfl ((exchangeTwist_fixed_iff e c).1 hc).symm⟩

theorem isEmbedding_exchangeGraph : IsEmbedding (exchangeGraph e) :=
  isEmbedding_graph e.symm.continuous

/-- If the centralizer of `p₁` in `G` is commutative, so is the centralizer of `(p₁, e⁻¹ p₁)`. -/
theorem exchange_commute {p₁ : G} (hC : ∀ c d : G, Commute c p₁ → Commute d p₁ → Commute c d)
    (c d : G × H) (hc : Commute c (exchangeGraph e p₁)) (hd : Commute d (exchangeGraph e p₁)) :
    Commute c d := by
  have h2 : ∀ x : G × H, Commute x (exchangeGraph e p₁) → Commute (e x.2) p₁ := by
    intro x hx
    have h := (congrArg Prod.snd hx.eq)
    simp only [Prod.snd_mul, exchangeGraph_apply] at h
    have h' := congrArg e h
    simp only [map_mul, ContinuousMulEquiv.apply_symm_apply] at h'
    exact h'
  have h1 : ∀ x : G × H, Commute x (exchangeGraph e p₁) → Commute x.1 p₁ := by
    intro x hx
    have h := (congrArg Prod.fst hx.eq)
    simp only [Prod.fst_mul, exchangeGraph_apply] at h
    exact h
  have hc2 := (hC _ _ (h2 c hc) (h2 d hd)).eq
  refine Prod.ext (hC _ _ (h1 c hc) (h1 d hd)).eq ?_
  apply e.injective
  simp only [Prod.snd_mul, map_mul]
  exact hc2

/-- The base point `(1, e⁻¹ p₁)` of the fibre of `(p₁, e⁻¹ p₁)`. -/
theorem exchange_basePoint_mem (p₁ : G) :
    ((1 : G), e.symm p₁) ∈ twistedNormFibre (exchangeTwistHom e) (exchangeGraph e p₁) := by
  change ((1 : G), e.symm p₁) * exchangeTwist e ((1 : G), e.symm p₁) = (p₁, e.symm p₁)
  simp

/-- The fibre of `(p₁, e⁻¹ p₁)` is a single twisted class. -/
theorem exchange_isTwistedConjugate (p₁ : G) (y : G × H)
    (hy : y ∈ twistedNormFibre (exchangeTwistHom e) (exchangeGraph e p₁)) :
    IsTwistedConjugate ⊤ (exchangeTwistHom e) ((1 : G), e.symm p₁) y := by
  have hy' : y * exchangeTwist e y = (p₁, e.symm p₁) := hy
  have h1 : y.1 * e y.2 = p₁ := by
    have h := congrArg Prod.fst hy'
    simpa using h
  refine ⟨((1 : G), e.symm y.1), Subgroup.mem_top _, ?_⟩
  change ((1 : G), e.symm y.1)⁻¹ * ((1 : G), e.symm p₁) * exchangeTwist e ((1 : G), e.symm y.1) = y
  refine Prod.ext ?_ ?_
  · simp
  · simp only [Prod.snd_mul, Prod.snd_inv, exchangeTwist_apply, map_one, mul_one]
    apply e.injective
    simp only [map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply]
    rw [← h1]
    group

/-- Representatives of the twisted classes of the fibre: the base point alone. -/
def exchangeFibreRepresentatives (p₁ : G) :
    ConjugacyRepresentatives (exchangeTwistHom e)
      (twistedNormFibre (exchangeTwistHom e) (exchangeGraph e p₁)) where
  count := 1
  rep _ := ⟨((1 : G), e.symm p₁), exchange_basePoint_mem e p₁⟩
  covers y := ⟨0, exchange_isTwistedConjugate e p₁ y y.2⟩
  distinct i k _ := Subsingleton.elim i k

/-- The norm of the base point is `p₁`. -/
theorem exchangeNorm_basePoint (p₁ : G) : exchangeNorm e ((1 : G), e.symm p₁) = p₁ := by
  simp

theorem exchangeNorm_mem_conjugateStableSet (p₁ : G) :
    exchangeNorm e ((1 : G), e.symm p₁) ∈ conjugateStableSet (exchangeGraph e) (exchangeGraph e p₁) :=
  ⟨1, by rw [exchangeNorm_basePoint]; group⟩

/-- Representatives of the conjugacy classes of the stable set: the norm of the base point
alone. -/
def exchangeStableRepresentatives (p₁ : G) :
    ConjugacyRepresentatives (MonoidHom.id G)
      (conjugateStableSet (exchangeGraph e) (exchangeGraph e p₁)) where
  count := 1
  rep _ := ⟨exchangeNorm e ((1 : G), e.symm p₁), exchangeNorm_mem_conjugateStableSet e p₁⟩
  covers u := by
    obtain ⟨g, hg⟩ := u.2
    refine ⟨0, g.1, Subgroup.mem_top _, ?_⟩
    have h := congrArg Prod.fst hg
    simp only [exchangeGraph_apply, Prod.fst_mul, Prod.fst_inv] at h
    change g.1⁻¹ * exchangeNorm e ((1 : G), e.symm p₁) * g.1 = u
    rw [exchangeNorm_basePoint, h]
  distinct i k _ := Subsingleton.elim i k

theorem exchangeStableRepresentatives_conj (p₁ : G)
    (l : Fin (exchangeStableRepresentatives e p₁).count) :
    exchangeGraph e ((exchangeStableRepresentatives e p₁).rep l : G) =
      ((fun _ => (1 : G × H)) l)⁻¹ * exchangeGraph e p₁ * (fun _ => (1 : G × H)) l := by
  change exchangeGraph e (exchangeNorm e ((1 : G), e.symm p₁)) = 1⁻¹ * exchangeGraph e p₁ * 1
  rw [exchangeNorm_basePoint]
  group

section Integral

variable [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]

/-- **Stable matching at a split place.** Let `e : H ≃ₜ* G`, and let `p₁ ∈ G` have a commutative
centralizer and a closed conjugacy orbit. For a Haar measure `μ` on `G`, a Haar measure `ν` on
`H` carried to `μ` by `e`, and continuous compactly supported `φ` on `G` and `ψ` on `H`, the
tensor `(a, b) ↦ φ a ψ b` on `G × H` and the convolution `φ * (ψ ∘ e⁻¹)` on `G` match stably on
the fibre of `(p₁, e⁻¹ p₁)` for the exchange twist and the graph of `e⁻¹`, with the measures
`μ × ν` and `μ`, for every base point and all representatives. -/
theorem isStableFibreMatching_exchange {p₁ : G}
    (hC : ∀ c d : G, Commute c p₁ → Commute d p₁ → Commute c d)
    (hOrbit : IsClosedEmbedding (twistedOrbitFunction (MonoidHom.id G) p₁ id))
    {μ : Measure G} [μ.IsHaarMeasure] {ν : Measure H} [ν.IsHaarMeasure]
    (hμ : MeasurePreserving e ν μ)
    (φ : G → ℂ) (ψ : H → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    (hφc : HasCompactSupport φ) (hψc : HasCompactSupport ψ)
    {y₀ : G × H} (hy₀ : y₀ ∈ twistedNormFibre (exchangeTwistHom e) (exchangeGraph e p₁))
    (rD : ConjugacyRepresentatives (exchangeTwistHom e)
      (twistedNormFibre (exchangeTwistHom e) (exchangeGraph e p₁)))
    (rU : ConjugacyRepresentatives (MonoidHom.id G)
      (conjugateStableSet (exchangeGraph e) (exchangeGraph e p₁)))
    (gU : Fin rU.count → G × H)
    (hgU : ∀ l, exchangeGraph e (rU.rep l : G) = (gU l)⁻¹ * exchangeGraph e p₁ * gU l) :
    IsStableFibreMatching (exchangeTwistHom_involutive e) (exchangeTwistHom_graph e p₁)
      (exchange_commute e hC) (isEmbedding_exchangeGraph e) (exists_exchangeGraph_eq e)
      (exchangeTwistHom_graph e) hy₀ rD rU gU hgU (μ.prod ν) μ (fun x => φ x.1 * ψ x.2)
      (Hecke.convolutionIntegral μ φ (ψ ∘ e.symm)) := by
  refine IsStableFibreMatching.of_representatives (exchangeTwist e).continuous
    (hy₀ := exchange_basePoint_mem e p₁) (rD := exchangeFibreRepresentatives e p₁)
    (rU := exchangeStableRepresentatives e p₁) (gU := fun _ => 1)
    (hgU := exchangeStableRepresentatives_conj e p₁) ?_ hy₀ rD rU gU hgU
  intro mC _ _ ν₁ ν₁' hν hν'
  let y₁ : G × H := ((1 : G), e.symm p₁)
  let Φ := fibreCentralizerConjEquiv (exchangeTwistHom_involutive e) (exchangeTwistHom_graph e p₁)
    (exchange_commute e hC) (exchange_basePoint_mem e p₁) (isEmbedding_exchangeGraph e)
    (exists_exchangeGraph_eq e) (exchangeTwistHom_graph e)
    (exchangeStableRepresentatives_conj e p₁ ⟨0, Nat.zero_lt_one⟩)
  have hΦ : ∀ c, (Φ c : G) = (exchangeCentralizerEquiv e y₁ c : G) := by
    intro c
    have h := fibreCentralizerConjEquiv_apply (exchangeTwistHom_involutive e)
      (exchangeTwistHom_graph e p₁) (exchange_commute e hC) (exchange_basePoint_mem e p₁)
      (isEmbedding_exchangeGraph e) (exists_exchangeGraph_eq e) (exchangeTwistHom_graph e)
      (exchangeStableRepresentatives_conj e p₁ ⟨0, Nat.zero_lt_one⟩) c
    have h1 := congrArg Prod.fst h
    simp only [exchangeGraph_apply, inv_one, one_mul, mul_one] at h1
    exact h1
  have key : ∀ x : G, x⁻¹ * exchangeNorm e y₁ * x = exchangeNorm e y₁ → Commute x p₁ := by
    intro x hx
    rw [exchangeNorm_basePoint] at hx
    rw [Commute, SemiconjBy]
    conv_lhs => rw [← hx]
    group
  have hcomm : ∀ a b : twistedCentralizer (MonoidHom.id G) (exchangeNorm e y₁), Commute a b := by
    intro a b
    have ha := a.2
    have hb := b.2
    rw [mem_twistedCentralizer, MonoidHom.id_apply] at ha hb
    exact Subtype.ext (hC _ _ (key _ ha) (key _ hb)).eq
  have _ : (Measure.map Φ mC).IsHaarMeasure := Φ.isHaarMeasure_map mC
  have _ : (Measure.map Φ mC).IsMulRightInvariant :=
    ⟨fun g => by
      rw [show (fun x => x * g) = fun x => g * x from funext fun x => (hcomm x g).eq]
      exact map_mul_left_eq_self _ g⟩
  have hOrbit' : IsClosedEmbedding
      (twistedOrbitFunction (MonoidHom.id G) (exchangeNorm e y₁) id) := by
    rw [exchangeNorm_basePoint]
    exact hOrbit
  have hpres : MeasurePreserving (exchangeCentralizerEquiv e y₁) mC (Measure.map Φ mC) := by
    have hfun : (exchangeCentralizerEquiv e y₁ : _ → _) = Φ := funext fun c => Subtype.ext (hΦ c).symm
    rw [hfun]
    exact ⟨Φ.continuous.measurable, rfl⟩
  have hν0 : IsCompatible (twistedCentralizer (exchangeTwistHom e) y₁) (μ.prod ν) mC
      (ν₁ ⟨0, Nat.zero_lt_one⟩) := hν ⟨0, Nat.zero_lt_one⟩
  have h := exchangeTwistedOrbitalIntegral e y₁ hμ hν0
    (hν' ⟨0, Nat.zero_lt_one⟩) hpres hOrbit' φ ψ hφ hψ hφc hψc
  have hD1 : ∀ k : Fin (exchangeFibreRepresentatives e p₁).count, k = ⟨0, Nat.zero_lt_one⟩ :=
    fun k => Fin.ext (by have := k.2; change k.val < 1 at this; change k.val = 0; omega)
  have hU1 : ∀ l : Fin (exchangeStableRepresentatives e p₁).count, l = ⟨0, Nat.zero_lt_one⟩ :=
    fun l => Fin.ext (by have := l.2; change l.val < 1 at this; change l.val = 0; omega)
  rw [Fintype.sum_eq_single ⟨0, Nat.zero_lt_one⟩ (fun k hk => absurd (hD1 k) hk),
    Fintype.sum_eq_single ⟨0, Nat.zero_lt_one⟩ (fun l hl => absurd (hU1 l) hl)]
  exact h

end Integral

end Exchange

end Langlands.Shimura.HarrisClozel
