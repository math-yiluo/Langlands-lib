import Langlands.Endoscopy.EllipticSL2.QuadraticDeterminantProbes

/-! # Finite comparisons for fixed tests at the rational conorms -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped MatrixGroups QuadraticAlgebra
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Endoscopy.TransferFactor.ArchCentral
open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints Langlands.Stabilization.TwistedElliptic
open Centralizer GaloisH1 StableIndexCount OrbitalAverage

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
open Cone
set_option autoImplicit false
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

namespace Mixed
section Linear
variable {X α β : Type*} {k : ℕ} {U : Fin k → X}
  {P : X → α →₀ ℂ} {Q : X → β →₀ ℂ}

private theorem linear_sub (A B : α → ℂ) (l : α →₀ ℂ) :
    Finsupp.linearCombination ℂ (A - B) l =
      Finsupp.linearCombination ℂ A l - Finsupp.linearCombination ℂ B l := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.sub_apply, smul_sub,
    Finset.sum_sub_distrib]

theorem FamilySamples.eq_left (hu : FamilySamples P Q U) {A B : α → ℂ}
    (h : ∀ i, Finsupp.linearCombination ℂ A (P (U i)) =
      Finsupp.linearCombination ℂ B (P (U i))) :
    ∀ x, Finsupp.linearCombination ℂ A (P x) = Finsupp.linearCombination ℂ B (P x) := by
  have he := hu (A - B) 0
  simp only [linear_sub, Finsupp.linearCombination_zero_apply, sub_eq_zero] at he
  exact he h

theorem FamilySamples.eq_right (hu : FamilySamples P Q U) {A B : β → ℂ}
    (h : ∀ i, Finsupp.linearCombination ℂ A (Q (U i)) =
      Finsupp.linearCombination ℂ B (Q (U i))) :
    ∀ x, Finsupp.linearCombination ℂ A (Q x) = Finsupp.linearCombination ℂ B (Q x) := by
  have he := hu 0 (A - B)
  simp only [linear_sub, Finsupp.linearCombination_zero_apply, eq_comm (a := (0 : ℂ)),
    sub_eq_zero] at he
  exact he h

end Linear
end Mixed

variable {K : Type} [Field K] [NumberField K] {I J H : Type*}
  {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}
  {L : QuasiSplitChart K} {G : GroupScheme (Spec (CommRingCat.of K))}
  {τ : G ≅ G} {D : TwistedInnerForm τ L} {B : EllipticEndoscopy L}
  {ha : EndoscopicAutomorphismStatement.{0}}
  {m : B.Measures D ha} {f : Test G} {g : B.FunctionSpace D}
  {k : ℕ} {U : Fin k → positiveTwistedCentre τ}

namespace Mixed
variable (r : I ↪ RealPlace K) {d : K}
  {P : positiveTwistedCentre τ → Source I S →₀ ℂ}
  {Q : positiveTwistedCentre τ → Target r d S →₀ ℂ}

/-- Linear representation on a set of translates, with independent forms on the two sides. -/
def LinearOn (m : B.Measures D ha) (f : Test G) (g : B.FunctionSpace D)
    (P : positiveTwistedCentre τ → Source I S →₀ ℂ)
    (Q : positiveTwistedCentre τ → Target r d S →₀ ℂ) (s : Set (positiveTwistedCentre τ)) : Prop :=
  ∀ (T : AdmissibleTriple D) (q : B.M.FPoints D), T.A.Links B D T.point q →
    ∀ R : B.OrbitalData D q, ∃ (F : Source I S → ℂ) (Z : Target r d S → ℂ),
      ∀ l ∈ s, T.pair.orbital (translate l f) = Finsupp.linearCombination ℂ F (P l) ∧
        R.orbital (shift B D (m.n l) g) = Finsupp.linearCombination ℂ Z (Q l)

variable [Fintype I] [DecidableEq I] [Fintype J] [Fintype H] [DecidableEq J]
  [∀ i, Fact (¬ IsSquare (radicands r d i))]
  [∀ w : S, Fact (¬ IsSquare (FiniteSheets.radicand w.val d))]
  {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0)
  (A : Measures hz) (π : H → J) (N : Choices d S)
  (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))

/-- A single calibrated decomposition at each linked orbital datum for the specified translates. -/
def ConormsOn (W : Set (Coordinates S)) (m : B.Measures D ha) (f : Test G) (g : B.FunctionSpace D)
    (P : positiveTwistedCentre τ → Source I S →₀ ℂ)
    (Q : positiveTwistedCentre τ → Target r d S →₀ ℂ) (s : Set (positiveTwistedCentre τ)) : Prop :=
  ∀ (T : AdmissibleTriple D) (q : B.M.FPoints D), T.A.Links B D T.point q →
    ∀ R : B.OrbitalData D q, ∃ (b : Row d W →₀ ℂ)
        (p : J → (I → Bool) → LocalRow d W →₀ ℂ) (c : H → LocalRow d W →₀ ℂ),
      CalibratedOrbits r a t μ dt π hz A p c ∧
      ∀ l ∈ s, T.pair.orbital (translate l f) =
        Finsupp.linearCombination ℂ (orbitalExpansion r b N a t μ dt hz A p) (P l) ∧
        R.orbital (shift B D (m.n l) g) =
          Finsupp.linearCombination ℂ (expansion r π c b z) (Q l)

theorem Conorms.on_set (h : Conorms r hz A π N a t μ dt W m f g P Q)
    (s : Set (positiveTwistedCentre τ)) : ConormsOn r hz A π N a t μ dt W m f g P Q s := by
  intro T q link R
  obtain ⟨b, p, c, hc, hf, hg⟩ := h T q link R
  exact ⟨b, p, c, hc, fun l _ => ⟨hf l, hg l⟩⟩

theorem ConormsOn.linear {s : Set (positiveTwistedCentre τ)}
    (h : ConormsOn r hz A π N a t μ dt W m f g P Q s) : LinearOn r m f g P Q s := by
  intro T q link R
  obtain ⟨b, p, c, _, he⟩ := h T q link R
  exact ⟨orbitalExpansion r b N a t μ dt hz A p, expansion r π c b z, he⟩

theorem FamilySamples.conorms_iff (hu : FamilySamples P Q U) :
    Conorms r hz A π N a t μ dt W m f g P Q ↔
      ConormsOn r hz A π N a t μ dt W m f g P Q (Set.range U) ∧
      ∀ l, LinearOn r m f g P Q (insert l (Set.range U)) := by
  refine ⟨fun h => ⟨h.on_set r hz A π N a t μ dt _, fun l =>
    (h.on_set r hz A π N a t μ dt (insert l (Set.range U))).linear r hz A π N a t μ dt⟩, ?_⟩
  rintro ⟨h, hx⟩ T q link R
  obtain ⟨b, p, c, hc, he⟩ := h T q link R
  refine ⟨b, p, c, hc, fun l => ?_, fun l => ?_⟩
  · obtain ⟨F, Z, hl⟩ := hx l T q link R
    refine (hl l (Set.mem_insert l _)).1.trans (hu.eq_left (fun i => ?_) l)
    have hi := Set.mem_range_self (f := U) i
    exact (hl (U i) (Set.mem_insert_of_mem l hi)).1.symm.trans (he (U i) hi).1
  · obtain ⟨F, Z, hl⟩ := hx l T q link R
    refine (hl l (Set.mem_insert l _)).2.trans (hu.eq_right (fun i => ?_) l)
    have hi := Set.mem_range_self (f := U) i
    exact (hl (U i) (Set.mem_insert_of_mem l hi)).2.symm.trans (he (U i) hi).2

theorem FamilySamples.conorms_iff_finite (hu : FamilySamples P Q U) :
    Conorms r hz A π N a t μ dt W m f g P Q ↔
      ∀ s : Finset (positiveTwistedCentre τ), s.card ≤ k + 1 →
        ConormsOn r hz A π N a t μ dt W m f g P Q s := by
  classical
  refine ⟨fun h s _ => h.on_set r hz A π N a t μ dt s, fun h => ?_⟩
  let s := Finset.univ.image U
  have hs : (s : Set (positiveTwistedCentre τ)) = Set.range U := by
    simp [s]
  have hk : s.card ≤ k := Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
  apply (hu.conorms_iff r hz A π N a t μ dt).mpr
  rw [← hs]
  refine ⟨h s (hk.trans (Nat.le_succ k)), fun l => ?_⟩
  rw [← Finset.coe_insert]
  exact (h (insert l s) ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hk 1))).linear
    r hz A π N a t μ dt

end Mixed

namespace Determinant
open Langlands.Stabilization.Elliptic Langlands.Stabilization.Elliptic.SL2
open scoped CategoryTheory.MonObj

variable {p : ∀ E : Quadratics K, Presentation E} {T : TraceIndex p}
  {dg : AdelicVolume K (SL2.group K)} {M : SL2.OrbitalData T dg} {E : Quadratics K}
  {r : I ↪ RealPlace K} [Fintype I] [Nonempty I] [DecidableEq I]
  [Fintype J] [Fintype H] [DecidableEq J]
  [∀ i, Fact (¬ IsSquare (radicands r (p E).d i))]
  [∀ w : S, Fact (¬ IsSquare (FiniteSheets.radicand w.val (p E).d))]
  {z : J → Points (radicands r (p E).d)} (hz : ∀ j i, (z j i).val.val.im = 0)
  (A : Measures hz) (π : H → J)
  {N : Mixed.Choices (p E).d S} {O : Mixed.Quotients N}
  {a t : I → ℝˣ} [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r (p E).d i))]
  {«μ» : I → Measure (SL(2, ℝ))} [∀ i, («μ» i).IsHaarMeasure]
  {dt : ∀ i, Measure (Torus (radicands r (p E).d i))}
  {P : positiveTwistedCentre τ → Mixed.Source I S →₀ ℂ}
  {Q : positiveTwistedCentre τ → Mixed.Target r (p E).d S →₀ ℂ}
  {n : ℕ} {V : Fin n → Row (p E).d W}
  (hW : IsOpen W) (hs : Grid E r (N := N) a t «μ» dt P Q U V)
  (Y : Probes M E r O a t «μ» dt P Q U V) (hy : ∀ i j, (Y i j).Matches)
  (hc : Mixed.ConormsOn r hz A π N a t «μ» dt W m f g P Q (Set.range U))
  (hl : ∀ l, Mixed.LinearOn r m f g P Q (insert l (Set.range U)))

include hW hs hy hc hl

theorem Grid.matchesTranslates : MatchesTranslates m f g := by
  let : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
  have h := (hs.1.conorms_iff r hz A π N a t «μ» dt).mpr ⟨hc, hl⟩
  exact Mixed.Conorms.matchesTranslates r hz A π N a t «μ» dt hW h ((hs.agreement_iff Y).mpr hy)

theorem Grid.averagedMatching (F : OrbitalAverage.Inputs.{0}) {hG : IsConnectedReductive G}
    (hτ : IsQuasiSemisimple τ 1) (hreg : SplitRegular τ) (M₀ : EllipticMeasures hG τ)
    (hf : IsTest hG f) (hg : B.TestFunction D g) :
    m.AveragedMatching M₀ g f :=
  averaged F hτ hreg M₀ m hf hg (hs.matchesTranslates hz A π hW Y hy hc hl)

end Determinant
end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
