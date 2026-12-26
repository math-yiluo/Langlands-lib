import Langlands.Stabilization.Global.HeckeHypothesis
import Langlands.Stabilization.Global.HeckeRealization
import Langlands.Stabilization.Global.HeckeDescentProof

/-! # Twisted comparison on the nonzero transferred pairs -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 3000000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Endoscopy.Global Langlands.Endoscopy.TransferFactor.Global

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral HeckeRegroup HeckeOrigin HeckeRealization
open Spectral.AdelicTwist.Stability

universe r u v w

namespace HeckeTransferred

variable {F : Type} [Field F] [NumberField F]
  {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {SpecIndex : Type w}
  {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram SpecIndex}
  {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {d : SpecIndex → ℂ}
  {V : Finset (FinitePlace F)}

local notation "A" => AdelicGroupPoints F X.G

/-- Rationally trivial central action on the constituents with nonzero
coefficient, and a single ambient Satake parametrization for all data. -/
structure Alignment (X : HeckeStage F) [IsAffineHom X.G.X.hom]
    [LocallyOfFiniteType X.G.X.hom] {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)}
    {SpecIndex : Type w} {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram SpecIndex}
    (B : AdelicEndoscopicFamily.{v,w,v,w,0} S) (d : SpecIndex → ℂ) : Prop where
  ramified : ram ⊆ X.V
  target : ∀ j, (B.source j).rows.U = X.U
  central : ∀ i, d i ≠ 0 → ∃ ζ : Subgroup.center (AdelicGroupPoints F X.G) →ₜ* ℂˣ,
    (∀ z : Subgroup.center (AdelicGroupPoints F X.G),
      z.val ∈ AdelicGroupPoints.rationalSubgroup F X.G → ζ z = 1) ∧
    ∀ z : Subgroup.center (AdelicGroupPoints F X.G), ∀ x : (S.rep i).V,
      (S.rep i).rho z.val x = (ζ z : ℂ) • x

variable (H : Alignment X B d) (hs : B.SpectralIdentity d)
  {ν : CanonicalInfinitesimalCharacter F X.G T.smooth} {c : K.Character V}

private theorem vanishes {J : Type*} {a : J → ℂ} (h : ∀ j, a j = 0) :
    ∑' j, a j = 0 := by simp [h]

include H hs in
/-- If no ambient family realized the outside character, then every
summand in every transfer row contributing to this pair would be zero. -/
theorem realized (hV : X.V ⊆ V) (hp : S.part d V ν c ≠ 0) :
    ∃ p : X.U.Family V, AdelicLevels.Realizes c p := by
  by_contra hn
  apply hp
  rw [hs V (H.ramified.trans hV)]
  apply Finset.sum_eq_zero
  intro j _
  have hz : (B.source j).transferredPart V ν c = 0 := by
    funext i
    unfold DiscreteSource.transferredPart
    apply vanishes
    intro ν'
    apply vanishes
    intro c'
    split_ifs with ht
    · obtain ⟨_, p, _, h, _⟩ := ht.2
      have he : ∃ p : (B.source j).rows.U.Family V, AdelicLevels.Realizes c p := ⟨p, h⟩
      rw [H.target j] at he
      exact (hn he).elim
    · rfl
  rw [hz, smul_zero]

private theorem singleton {J : Type*} [Group J] (L : Subgroup J) (z : Subgroup.center J) :
    IsDoubleCosetTransversal L z.val {z.val} := by
  constructor
  · intro x hx
    exact ⟨1, L.one_mem, 1, L.one_mem, by simpa using Finset.mem_singleton.mp hx⟩
  · intro k hk l hl
    refine ⟨z.val, ⟨Finset.mem_singleton_self _, ?_⟩, fun y hy => Finset.mem_singleton.mp hy.1⟩
    rw [Subgroup.mem_center_iff.mp z.property k, mul_assoc, inv_mul_cancel_left]
    exact L.mul_mem hk hl

include H in
theorem compatible (C : X.TestChart T K) (hp : S.part d V ν c ≠ 0)
    {p : X.U.Family V} (hr : AdelicLevels.Realizes c p) : p.Compatible X.D := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
  change S.part d V ν c i ≠ 0 at hi
  have hc : (S.rep i).HasSphericalLabel K V c := by
    by_contra hh
    exact hi (Set.indicator_of_notMem
      (show i ∉ {j | (S.rep j).HasSphericalLabel K V c} from hh) _)
  have hd : d i ≠ 0 := by
    intro he
    apply hi
    simp [AdelicSpectrum.part, AdelicSpectrum.infinitesimalPart, Set.indicator, he]
  obtain ⟨ζ, hζ, hact⟩ := H.central i hd
  refine ⟨ζ, hζ, ?_, Eventually.of_forall ?_⟩
  · intro z
    have hz : z = 1 := Subtype.ext (Subgroup.mem_bot.mp (C.central ▸ z.property))
    subst z
    exact (map_one ζ).trans (map_one X.D.χ).symm
  intro v hv z
  let a : Subgroup.center A := ⟨_, ofPlace_mem_center z⟩
  refine ⟨a, (atOnePlace_eq_ofPlace z.val).symm, ?_⟩
  obtain ⟨x, hx, hfix⟩ := hc.1
  have h := HeckeConvolution.spherical_of_away hc.2
  rw [K.away_eq] at h
  have he := h _ (ofPlace_mem_away hv z.val) _ (singleton _ a) x hfix
  rw [Finset.sum_singleton] at he
  rw [← hr.single v hv z.val, AdelicLevels.localValue, atOnePlace_eq_ofPlace]
  exact smul_left_injective ℂ hx ((hact a x).symm.trans he)

def display (C : X.TestChart T K) (H : Alignment X B d) (hs : B.SpectralIdentity d)
    (V : Finset (FinitePlace F)) (hV : X.V ⊆ V) : Display (X := X) S d V where
  good := hV
  contains := H.ramified.trans hV
  pairs := {a | S.part d V a.1 a.2 ≠ 0}
  complete _ _ h := h
  family a := ⟨(realized H hs hV a.property).choose,
    compatible H C a.property (realized H hs hV a.property).choose_spec⟩
  satake a := (realized H hs hV a.property).choose_spec

/-- A display may add zero parts. Uniqueness on the common level still
identifies the pushforward to spherical families. -/
theorem regroup_display (D : ∀ W, X.V ⊆ W → Display (X := X) S d W)
    (e : X.D.space → T.Test) (N : AdelicSpectralNorms T) (t : ℝ)
    (I : X.D.space →ₗ[ℂ] ℂ) (R : X.U.LevelParts X.D) (hR : ExpandsAt X.V I R)
    (h : ∀ W (U : Display (X := X) S d W), ∃ Q, HeckeDisplayed.AtShell e N U t I Q)
    (U : Display (X := X) S d V) :
    ∃ Q, HeckeDisplayed.AtShell e N U t I Q ∧
      ∀ f, R V f = (Q f).mapDomain (family N U t) := by
  let D' (W) (hW : X.V ⊆ W) : Display (X := X) S d W :=
    if h : V = W then h ▸ U else D W hW
  obtain ⟨R', hR', eq⟩ := expands e N t I D' (fun W hW => h W (D' W hW))
  rw [hR.unique_level hR' U.good U.good]
  have hv : D' V U.good = U := by simp [D']
  rw [← hv]
  exact eq V U.good

/-- The comparison with selected operators applies on any larger display
with component estimates, including separately cancelling terms. -/
theorem all_displays (L : HeckeHypothesis.Laws.{r,u,v,w}) (E : HeckeRealization.Laws.{v,w})
    (D : ∀ W, X.V ⊆ W → Display (X := X) S d W)
    (C : X.TestChart T K) (M : AdelicDiscreteModel T) (r₀ : Label F X.G M.induction.hsmooth)
    (e : X.D.space → T.Test) (he : ∀ f, (e f).val = f.val)
    (N : AdelicSpectralNorms T) (hinv : ∀ z ∈ canonicalSubgroup F X.G, X.D.θ z = z⁻¹)
    (hM : M.Realizes K S N d)
    (I : ℝ → X.D.space →ₗ[ℂ] ℂ) (R : ℝ → X.U.LevelParts X.D)
    (hI : ∀ t f, I t f = piece S N d t (e f)) (hR : ∀ t, ExpandsAt X.V (I t) (R t))
    (U : Display (X := X) S d V) (t : ℝ) :
    ∃ Q, HeckeDisplayed.AtShell e N U t (I t) Q ∧
      (∀ f, R t V f = (Q f).mapDomain (family N U t)) ∧
      (Bounds (levi C M r₀) (joint C N U) →
        (levi C M r₀).AtRadius (joint C N U) t (I t)) := by
  obtain ⟨J, hJ, hQ⟩ := E.displayed E.bi E.shell E.convolution E.types L.trace.unit
    L.trace.finite L.trace.regroup C e he S N d hM.1
  have hj : J = I := funext fun s => LinearMap.ext fun f => (hJ s f).trans (hI s f).symm
  subst J
  obtain ⟨Q, hq, hv⟩ := regroup_display D e N t (I t) (R t) (hR t) (fun W U => hQ W U t) U
  exact ⟨Q, hq, hv, fun hb => at_radius e N U t (I t) C M r₀ L.fixed hb hq
    (value e N U t (I t) C M r₀ L.origin he hinv hM hq)⟩

end HeckeTransferred

open HeckeTransferred

/-- Obtain the twisted comparison from the spectral identity on pairs.
The discrete model supplies the radius forms. The nonzero transferred
pairs determine the displays for the initial trace estimates. -/
def HeckeTransferredStatement : Prop :=
  HeckeHypothesisStatement.{r,u,v,w} → HeckeRealizationStatement.{v,w} →
  HeckeHypothesis.Laws.{r,u,v,w} → HeckeRealization.Laws.{v,w} →
  ∀ {F : Type} [Field F] [NumberField F]
    {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {SpecIndex : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram SpecIndex}
    {Index : Type u} {D₀ : Diagram.{r,u} F Index} {D : HeckeDiagram D₀}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} (P : D.Twisted B)
    (C : X.TestChart T K) (M : AdelicDiscreteModel T) (r₀ : Label F X.G M.induction.hsmooth)
    (N : AdelicSpectralNorms T) (d : SpecIndex → ℂ) (ε : TorusRootNumbers F),
    HasArtinProduct ε → (∀ j, ∃ a : HeckeWhittaker.Data F, P.OrbitalCharts j (a.epsilon ε)) →
    (∀ z ∈ canonicalSubgroup F X.G, X.D.θ z = z⁻¹) →
    D.Inputs → P.system.Admissible → M.Realizes K S N d → B.Inputs N → PreservesSize B N →
    ∀ (H : Alignment X B d) (hs : B.SpectralIdentity d),
    (∀ V hV, Bounds (levi C M r₀) (joint C N (display C H hs V hV))) →
    Subsingleton M.A ∧ d = B.coefficients ∧ S.trace d = B.distribution ∧
    B.TraceIdentity M ∧ P.Transfers ∧ (∀ j, P.system.iota j = B.weight j) ∧
    ∃ (I : ℝ → X.D.space →ₗ[ℂ] ℂ) (R : ℝ → X.U.LevelParts X.D) (e : X.D.space ≃ T.Test),
      (∀ f, HeckeHypothesis.Evaluation B M N d I f (e f)) ∧
      (∀ t f, I t f = piece S N d t (e f)) ∧ (∀ t, ExpandsAt X.V (I t) (R t)) ∧
      AtLevels C M r₀ N S d I ∧ (∀ t, 0 ≤ t → P.Identity t (I t)) ∧
      P.system.Stabilizes I R P.forms ∧
      ∀ V (U : Display (X := X) S d V) (t : ℝ),
        ∃ Q, HeckeDisplayed.AtShell e N U t (I t) Q ∧
          (∀ f, R t V f = (Q f).mapDomain (family N U t)) ∧
          (Bounds (levi C M r₀) (joint C N U) →
            (levi C M r₀).AtRadius (joint C N U) t (I t))

end Langlands.Stabilization.Global
