import Langlands.Endoscopy.EllipticSL2.MixedProductSampledConorm

/-! # Uniform conorm expansions from bounded finite subfamilies -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
open Cone
set_option autoImplicit false
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints Langlands.Stabilization.TwistedElliptic
open Centralizer GaloisH1 StableIndexCount OrbitalAverage

variable {K : Type} [Field K] [NumberField K] {I J H X : Type*}
  (r : I ↪ RealPlace K) {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}
  (U : Finset K) (V : Finset (Scalars S))
  [Fintype I] [DecidableEq I] [Fintype J] [Fintype H] [DecidableEq J]
  [∀ i, Fact (¬ IsSquare (radicands r d i))]
  [∀ v : S, Fact (¬ IsSquare (FiniteSheets.radicand v.val d))]
  {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0)
  (A : Measures hz) (π : H → J) (N : Choices d S)
  (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))
  {L : QuasiSplitChart K} {G : GroupScheme (Spec (CommRingCat.of K))}
  {τ : G ≅ G} {D : TwistedInnerForm τ L} {B : EllipticEndoscopy L}
  {ha : EndoscopicAutomorphismStatement.{0}}
  {m : B.Measures D ha} {f : X → Test G} {g : X → B.FunctionSpace D}
  {P : X × positiveTwistedCentre τ → Source I S →₀ ℂ}
  {Q : X × positiveTwistedCentre τ → Target r d S →₀ ℂ}

/-- On a finite subfamily, use one choice of masses per linked datum.
The choices for different finite subfamilies are independent. -/
def BoundedOn (W : Set (Coordinates S)) (m : B.Measures D ha)
    (f : X → Test G) (g : X → B.FunctionSpace D)
    (P : X × positiveTwistedCentre τ → Source I S →₀ ℂ)
    (Q : X × positiveTwistedCentre τ → Target r d S →₀ ℂ)
    (s : Finset (X × positiveTwistedCentre τ)) : Prop :=
  ∀ (T : AdmissibleTriple D) (q : B.M.FPoints D), T.A.Links B D T.point q →
    ∀ O : B.OrbitalData D q, ∃ (b b' : Row d W →₀ ℂ), ∃ p c,
      TraceSupport U V b p ∧ TargetTraceSupport U V π b' c ∧
      ∀ x ∈ s, T.pair.orbital (translate x.2 (f x.1)) =
        Finsupp.linearCombination ℂ (orbitalExpansion r b N a t μ dt hz A p) (P x) ∧
        O.orbital (shift B D (m.n x.2) (g x.1)) =
          Finsupp.linearCombination ℂ (expansion r π c b' z) (Q x)

omit [BorelSpace (SL(2, ℝ))] [∀ i, (μ i).IsHaarMeasure] in
theorem BoundedConorms.restrict (h : BoundedConorms r U V hz A π N a t μ dt W m f g P Q)
    (s : Finset (X × positiveTwistedCentre τ)) :
    BoundedOn r U V hz A π N a t μ dt W m f g P Q s := by
  intro T q link O
  obtain ⟨b, b', p, c, hb, hc, hf, hg⟩ := h T q link O
  exact ⟨b, b', p, c, hb, hc, fun x _ => ⟨hf x, hg x⟩⟩

variable [Nonempty I] [Fact (¬ IsSquare d)] (hW : IsOpen W)

include hW in
theorem Samples.target_eq {Y : Type*} {n : ℕ} {R : Fin n → Y}
    {P : Y → Source I S →₀ ℂ} {Q : Y → Target r d S →₀ ℂ}
    (hs : Samples r U V N a t μ dt hz A W P R)
    (he : ∀ x, RegularAgreement r N a t μ dt W (P x) (Q x))
    {b b' : Row d W →₀ ℂ} {c c' : H → LocalRow d W →₀ ℂ}
    (hc : TargetTraceSupport U V π b c) (hc' : TargetTraceSupport U V π b' c')
    (h : ∀ i, Finsupp.linearCombination ℂ (expansion r π c b z) (Q (R i)) =
      Finsupp.linearCombination ℂ (expansion r π c' b' z) (Q (R i))) :
    ∀ x, Finsupp.linearCombination ℂ (expansion r π c b z) (Q x) =
      Finsupp.linearCombination ℂ (expansion r π c' b' z) (Q x) := by
  obtain ⟨p, hp, _⟩ := existsUnique_calibratedOrbits r a t μ dt π c hz A
  have hb := hc.calibrated r U V a t μ dt hz A π hp
  have eq (x : Y) := (regularAgreement_iff_expansions r π c N a t μ dt hz A p hp
    hW (P x) (Q x)).mp (he x) b
  simp only [← eq] at h ⊢
  exact (Samples.compare_iff r U V N a t μ dt hz A π hW hs he hb hc').mpr h

variable (he : ∀ x, RegularAgreement r N a t μ dt W (P x) (Q x))

include hW he in
theorem Samples.glue {n : ℕ} {R : Fin n → X × positiveTwistedCentre τ}
    (hs : Samples r U V N a t μ dt hz A W P R)
    (s : Finset (X × positiveTwistedCentre τ)) (hr : ∀ i, R i ∈ s)
    (h : BoundedOn r U V hz A π N a t μ dt W m f g P Q s)
    (hx : ∀ x, ∃ s', s ⊆ s' ∧ x ∈ s' ∧ BoundedOn r U V hz A π N a t μ dt W m f g P Q s') :
    BoundedConorms r U V hz A π N a t μ dt W m f g P Q := by
  intro T q link O
  obtain ⟨b, b', p, c, hb, hc, h₀⟩ := h T q link O
  refine ⟨b, b', p, c, hb, hc, fun x => ?_, fun x => ?_⟩
  · obtain ⟨s', hsub, hmem, h'⟩ := hx x
    obtain ⟨d₁, _, p₁, _, hd₁, _, h₁⟩ := h' T q link O
    refine (h₁ x hmem).1.trans (hs d₁ b p₁ p hd₁ hb (fun i => ?_) x)
    exact (h₁ (R i) (hsub (hr i))).1.symm.trans (h₀ (R i) (hr i)).1
  · obtain ⟨s', hsub, hmem, h'⟩ := hx x
    obtain ⟨_, d₂, _, c₂, _, hd₂, h₂⟩ := h' T q link O
    refine (h₂ x hmem).2.trans
      (Samples.target_eq r U V hz A π N a t μ dt hW hs he hd₂ hc (fun i => ?_) x)
    exact (h₂ (R i) (hsub (hr i))).2.symm.trans (h₀ (R i) (hr i)).2

include hW he in
theorem boundedConorms_iff_finite :
    BoundedConorms r U V hz A π N a t μ dt W m f g P Q ↔
      ∀ s : Finset (X × positiveTwistedCentre τ),
        s.card ≤ U.card + Fintype.card J * (2 ^ Fintype.card I * V.card) + 1 →
        BoundedOn r U V hz A π N a t μ dt W m f g P Q s := by
  classical
  refine ⟨fun h s _ => h.restrict r U V hz A π N a t μ dt s, fun h => ?_⟩
  obtain ⟨n, hn, R, hs⟩ := exists_references r U V N a t μ dt hz A W P
  let s := Finset.univ.image R
  have hcard : s.card ≤ n :=
    Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
  refine Samples.glue r U V hz A π N a t μ dt hW he hs s
    (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) (h s (by omega)) ?_
  intro x
  refine ⟨insert x s, Finset.subset_insert _ _, Finset.mem_insert_self _ _, h _ ?_⟩
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hcard.trans hn) 1)

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
