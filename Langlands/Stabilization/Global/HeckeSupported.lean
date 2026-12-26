import Langlands.Stabilization.Global.HeckeConstituent
import Langlands.Stabilization.Global.HeckeTransferred
import Langlands.Stabilization.Global.HeckeAmbientProof
import Langlands.Stabilization.Global.HeckeCorollaryProof
import Langlands.Stabilization.Global.HeckeLevelsProof
import Langlands.Stabilization.Global.HeckeJointProof
import Langlands.Stabilization.Global.HeckeOriginProof
import Langlands.Stabilization.Global.HeckeTestChartProof
import Langlands.Stabilization.Spectral.AdelicUnitTestProof
import Langlands.Stabilization.Spectral.FixedRadiusProof

/-! # Twisted automorphic support on a display of joint spectral labels -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme
open Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.TraceFormula.NormOneLeviInduction
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Global.HeckeSupported
open HeckeSpectrum Spectral HeckeOrigin HeckeTransferred
open Spectral.AdelicTwist.Stability
universe u v w
variable {F : Type} [Field F] [NumberField F]

section Local
variable {G J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine J.X.left] {U : HeckeSpectrum F G} {U' : HeckeSpectrum F J}
  {p : FinitePlace F} {V : Finset (FinitePlace F)}

omit [IsAffine G.X.left] [IsAffine J.X.left] in
/-- Change the representative of the twisted element to account for the
coboundary in the definition of endoscopic data. -/
theorem twisted (E : FrobeniusEmbedding U' U p) {b a} (h : E.Matches b a) :
    TwistCompatible (U.L p) (U.omega p) a := by
  obtain ⟨x, _, y, _, hx, _, hy⟩ := h
  have hm : (y.val, frobenius) ∈ E.datum.group := hx ▸ x.property
  have hc := congrArg Prod.fst (E.datum.conj _ hm)
  change E.datum.s * y.val * E.datum.s⁻¹ = E.datum.cocycle frobenius * y.val at hc
  obtain ⟨z, hz, he⟩ := E.datum.cohomologous
  have ha := he (y.val, frobenius) y.property.1
  change E.datum.cocycle frobenius = E.a frobenius * (z * (y.val * z⁻¹ * y.val⁻¹)) at ha
  rw [ha, E.char_value, mul_inv_eq_iff_eq_mul] at hc
  have hcomm : z⁻¹ * (U.omega p).val = (U.omega p).val * z⁻¹ :=
    (Subgroup.mem_centralizer_iff.mp
      ((Subgroup.centralizer _).inv_mem hz.2) _ (U.omega p).property.1).symm
  refine ⟨y, hy, ⟨z⁻¹ * (E.datum.s * (U.L p).twist⁻¹),
    (U.L p).dual.mul_mem ((U.L p).dual.inv_mem hz.1) E.datum.s_mem⟩, ?_⟩
  change z⁻¹ * (E.datum.s * (U.L p).twist⁻¹) *
      ((U.L p).twist * y.val * (U.L p).twist⁻¹) =
    (U.omega p).val * y.val * (z⁻¹ * (E.datum.s * (U.L p).twist⁻¹))
  calc
    _ = z⁻¹ * (E.datum.s * y.val) * (U.L p).twist⁻¹ := by group
    _ = z⁻¹ * (U.omega p).val * z * y.val * z⁻¹ * E.datum.s * (U.L p).twist⁻¹ := by
      rw [hc]
      group
    _ = _ := by rw [hcomm]; group

theorem matches_twisted {D : HeckeData F G} {D' : HeckeData F J}
    {R : HeckeTransfer U' D' U D} {b : U'.Family V} {a : U.Family V}
    (h : MatchesOutside R b a) : a.Twisted :=
  Eventually.of_forall fun v hv => twisted _ (h.2 v hv fun hm => hv (h.1 hm))

theorem unique {K : AdelicLevels F G} {c : K.Character V} (hV : U.bad ⊆ V)
    {a b : U.Family V} (ha : AdelicLevels.Realizes c a) (hb : AdelicLevels.Realizes c b) :
    a = b := by
  have he : a.value = b.value := by
    funext p hp
    exact U.separates p (fun h => hp (hV h)) (funext fun g =>
      (ha.single p hp g).symm.trans (hb.single p hp g))
  cases a
  cases b
  exact congrArg (Family.mk _) he

end Local

variable {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
  {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
  {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {d : I → ℂ}
  {V : Finset (FinitePlace F)}

private theorem vanishes {J : Type*} {a : J → ℂ} (h : ∀ j, a j = 0) :
    ∑' j, a j = 0 := by simp [h]

theorem part_twisted (H : Alignment X B d) (hs : B.SpectralIdentity d) (hV : X.V ⊆ V)
    {ν : CanonicalInfinitesimalCharacter F X.G T.smooth} {c : K.Character V}
    {a : X.U.Family V} (ha : AdelicLevels.Realizes c a) (hp : S.part d V ν c ≠ 0) :
    a.Twisted := by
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
    · obtain ⟨_, p, _, h, hm⟩ := ht.2
      have he : ∃ b : (B.source j).rows.U.Family V, AdelicLevels.Realizes c b ∧ b.Twisted :=
        ⟨p, h, matches_twisted hm⟩
      rw [H.target j] at he
      obtain ⟨b, hb, htw⟩ := he
      exact (hn ((unique (X.good.trans hV) hb ha) ▸ htw)).elim
    · rfl
  rw [hz, smul_zero]

variable {E : Type} [Field E] [NumberField E] [Algebra F E] {A : CuspidalData.{u}}
  {n : ℕ} (Φ : HeckeParameter X E A n) (O : AutomorphicModel X.D)
  (C : X.TestChart T K) (M : AdelicDiscreteModel T) (r : Label F X.G M.induction.hsmooth)
  (N : AdelicSpectralNorms T)

/-- The archimedean dictionary on the irreducible spectrum. The weight
condition compares the two classifications at the level of a representation,
independently of the trace of any test. -/
def Weights (S : AdelicSpectrum.{v,w} T K ram I) (d : I → ℂ) : Prop :=
  ∃ ident : CanonicalInfinitesimalCharacter F X.G T.smooth ≃ (EnvelopingCenter E n →ₐ[ℂ] ℂ),
    ∀ i, d i ≠ 0 →
      (∀ wt, IsHighestWeightCharacter E n wt (ident (S.infinitesimal i)) →
        N.imaginarySize (S.infinitesimal i) = imaginaryInfinitesimalNorm E n wt) ∧
      ∀ V, X.V ⊆ V → ∀ (c : K.Character V) (a : X.U.CAAt X.D V),
        (S.rep i).HasSphericalLabel K V c → AdelicLevels.Realizes c a.val →
        ∀ ψ, Φ.c ψ = classOf a →
          IsHighestWeightCharacter E n (Φ.weight ψ) (ident (S.infinitesimal i))

theorem on_display (hc : HeckeConstituentStatement.{v,w})
    (hinv : ∀ z ∈ canonicalSubgroup F X.G, X.D.θ z = z⁻¹) (hM : M.Realizes K S N d)
    (H : Alignment X B d) (hs : B.SpectralIdentity d)
    (hO : ∀ i, d i ≠ 0 → HeckeConstituent.FromForms O (S.rep i))
    (hw : Weights Φ N S d) (U : Display (X := X) S d V) :
    (levi C M r).GLLabels Φ O (joint C N U) := by
  obtain ⟨e, he, _⟩ := (heckeTestChart heckeLevels adelicUnitTest X T K C).2
  obtain ⟨ident, hwt⟩ := hw
  refine ⟨ident, fun f (a : U.pairs) hne => ?_⟩
  let φ := e (includeLevel f)
  have heq := ((heckeOrigin C M r S N d hinv hM).2.1 V U f φ (he _)).1 a
  have ht : S.trace (S.part d V a.val.1 a.val.2) φ ≠ 0 := by
    exact fun h => hne (heq.trans ((hM.2 V U.contains _ _ φ).2.symm.trans h))
  obtain ⟨ha, i, hi, hν, hlabel, _⟩ := hc (X := X) S d O hO V U.contains _ _ _ _
    (U.satake a) (HeckeConvolution.left_fixed e he C.level f) ht
  have hp : S.part d V a.val.1 a.val.2 ≠ 0 := by
    intro h
    have h0 : S.part d V a.val.1 a.val.2 i = 0 := congrFun h i
    exact hi (by simpa [AdelicSpectrum.part, AdelicSpectrum.infinitesimalPart,
      Set.indicator, hν, hlabel] using h0)
  have htw := part_twisted H hs U.good (U.satake a) hp
  have hw' := hwt i hi
  rw [hν] at hw'
  exact ⟨⟨(U.family a).property, ha, htw⟩, hw'.1,
    hw'.2 V U.good a.val.2 (U.family a) hlabel (U.satake a)⟩

def Support (R : X.U.LevelParts X.D) (W : X.U.ClassParts X.D) (t : ℝ) : Prop :=
  AutomorphicAt X.V O R ∧
  (∀ V, X.V ⊆ V → ∀ f : X.Level V, ∀ a ∈ (R V f).support,
    ∃! ψ, Φ.t ψ = t ∧ Φ.c ψ = classOf a) ∧
  (∀ f : X.D.space, ∀ c ∈ (W f).support, ∃! ψ, Φ.t ψ = t ∧ Φ.c ψ = c) ∧
  (∀ c, ¬ Φ.Occurs t c → X.component id W c = 0)

theorem support (H : Alignment X B d) (hs : B.SpectralIdentity d) (hΦ : Φ.Classifies O)
    (hl : ∀ V (U : Display (X := X) S d V), (levi C M r).GLLabels Φ O (joint C N U))
    {L : X.D.space →ₗ[ℂ] ℂ} {R : X.U.LevelParts X.D} {W : X.U.ClassParts X.D} {t : ℝ}
    (hR : ExpandsAt X.V L R) (hW : Expands X.V L R W)
    (hr : ∀ V (U : Display (X := X) S d V), (levi C M r).AtRadius (joint C N U) t L) :
    Support Φ O R W t := by
  apply heckeAmbient fixedRadius heckeJoint heckeLevels Φ O (levi C M r) t L R W hΦ hR hW
  intro V hV
  let U := display C H hs V hV
  exact ⟨joint C N U, hr V U, hl V U⟩

end Langlands.Stabilization.Global.HeckeSupported

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral HeckeOrigin HeckeTransferred HeckeSupported
open Spectral.AdelicTwist.Stability
universe u v w r

/-- Joint support and a single possible automorphic level family for the
ambient parameter comparison, on the expansions of the same discrete model. -/
def HeckeSupportedStatement : Prop :=
  HeckeConstituentStatement.{v,w} →
  ∀ {F : Type} [Field F] [NumberField F]
    {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {d : I → ℂ}
    {E : Type} [Field E] [NumberField E] [Algebra F E] {A : CuspidalData.{u}}
    {n : ℕ} (Φ : HeckeParameter X E A n) (O : AutomorphicModel X.D)
    (C : X.TestChart T K) (M : AdelicDiscreteModel T) (r₀ : Label F X.G M.induction.hsmooth)
    (N : AdelicSpectralNorms T),
    (∀ z ∈ canonicalSubgroup F X.G, X.D.θ z = z⁻¹) → M.Realizes K S N d →
    Alignment X B d → B.SpectralIdentity d →
    (∀ i, d i ≠ 0 → HeckeConstituent.FromForms O (S.rep i)) → Weights Φ N S d →
    (∀ V (U : Display (X := X) S d V), (levi C M r₀).GLLabels Φ O (joint C N U)) ∧
    (Φ.Classifies O → ∀ {J : Type r} (P : HeckeSystem X J)
      (L : ℝ → X.D.space →ₗ[ℂ] ℂ) (R : ℝ → X.U.LevelParts X.D)
      (L' : ℝ → P.Forms) (W : ℝ → X.U.ClassParts X.D) (R' : ℝ → P.Levels) (W' : ℝ → P.Classes),
      P.Expansions L R L' W R' W' → (∀ t, 0 ≤ t → ExpandsAt X.V (L t) (R t)) →
      (∀ V (U : Display (X := X) S d V) t, 0 ≤ t →
        (levi C M r₀).AtRadius (joint C N U) t (L t)) →
      (∀ t, 0 ≤ t → Support Φ O (R t) (W t) t) ∧ Φ.Single O R W)

end Langlands.Stabilization.Global
