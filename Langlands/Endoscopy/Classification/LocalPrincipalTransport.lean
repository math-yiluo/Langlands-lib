import Langlands.Endoscopy.Classification.LocalPrincipalCosets

/-! # Conjugating elements on deep cosets for principal transfer -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory HarmonicAnalysis TwistedAubert Aubert.ActualCutComplex BaseChange Filter
open scoped Classical
universe u v w i g r o a b d

namespace PrincipalCuts
variable {G : LocalGroup.{g}} {M : LocalGroup.{b}} {θ : MulAut G.X} {τ : MulAut M.X}

/-- The rational orbit intersects the nonzero locus of a test. -/
def Orbit.Meets (x : Orbit G θ) (f : SchwartzBruhat G.X) : Prop :=
  ∃ t, f ((TwistedSpace.ofAut θ).conj t x.point) ≠ 0

/-- The support of the test is saturated under `J`, and on it the test is constant. -/
def Piece (θ : MulAut G.X) (J : OpenSubgroup G.X) (f : SchwartzBruhat G.X) (c : ℂ) : Prop :=
  IsCompact (J : Set G.X) ∧ ∀ x, f x ≠ 0 → f x = c ∧
    ∀ k ∈ J, f ((TwistedSpace.ofAut θ).conj k x) ≠ 0

/-- The orbit through `x` meets the translated Levi at `z * y.point`.
All conjugators into the ambient support come from the Levi modulo `J`. -/
def Descent.Transports (P : Descent G θ M τ) (z : M.X) (x : Orbit G θ) (y : Orbit M τ)
    (f : SchwartzBruhat G.X) (φ : SchwartzBruhat M.X) : Prop :=
  z ∈ Subgroup.center M.X ∧
  ∃ (t : G.X) (J : OpenSubgroup G.X) (U : OpenSubgroup M.X) (c d : ℂ),
    (TwistedSpace.ofAut θ).conj t x.point = P.chart.i (z * y.point) ∧
    (∃ e : (TwistedSpace.ofAut τ).centralizer y.point ≃ₜ*
        (TwistedSpace.ofAut θ).centralizer x.point,
      (∀ m, (e m).val * t = t * P.chart.i m.val) ∧
        MeasurePreserving e y.measure.dh x.measure.dh) ∧
    (∀ m, m ∈ U ↔ P.chart.i m ∈ J) ∧
    Piece θ J f c ∧ Piece τ U φ d ∧
    (∀ m, f (P.chart.i (z * m)) ≠ 0 ↔ φ m ≠ 0) ∧
    (∀ q, f ((TwistedSpace.ofAut θ).conj q x.point) ≠ 0 →
      ∃ m, ∃ k ∈ J, q = t * P.chart.i m * k) ∧
    (x.discriminant : ℂ) * c * (G.haar.real (J : Set G.X) : ℂ) =
      (y.discriminant : ℂ) * d * (M.haar.real (U : Set M.X) : ℂ)

/-- Match just the orbits meeting the supports, respecting a prescribed relation
between their indices. -/
def Descent.Pairs (P : Descent G θ M τ) (z : M.X)
    {I : Type*} {T : Type*} (x : I → Orbit G θ) (y : T → Orbit M τ)
    (f : SchwartzBruhat G.X) (φ : SchwartzBruhat M.X) (rel : I → T → Prop) : Prop :=
  ∃ e : {j // (y j).Meets φ} ≃ {i // (x i).Meets f},
    ∀ j, rel (e j).val j.val ∧ P.Transports z (x (e j).val) (y j.val) f φ
end PrincipalCuts

namespace PacketTable.GLComparison
open PrincipalCuts

/-- Geometric comparison on the supports of single deep cosets. -/
def PrincipalData.CosetTransport
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}
    (A : Y.PrincipalData) : Prop :=
  ∀ s hs (φ : SchwartzBruhat (A.cut s hs).M.X)
    (ψ : ∀ b, SchwartzBruhat (A.ordinary (project x.G s b)).levi.X),
    ∃ (C : (A.cut s hs).Level φ)
      (C' : ∀ b : ↥(weyl x.G s), (A.ordinary (project x.G s b.val)).Level (ψ b.val))
      (χ : Bool → ℂˣ) (hc : IsCompact (C.preimage : Set (A.cut s hs).M.X))
      (hc' : ∀ b, IsCompact ((C' b).preimage : Set (A.ordinary (project x.G s b.val)).levi.X)),
      ∀ᶠ n : ℕ in atTop, ∀ R ∈ A.rows,
        ∃ (k : ↥(weyl x.G s) → ℕ)
          (L : ∀ b : ↥(weyl x.G s), Fin (k b) → ↥(A.levis s hs b.val))
          (ι : ∀ b j, ↥(L b j).val.source → ↥R.source),
          (∀ b j y, R.factor (ι b j y).val = χ b.val ^ n * (L b j).val.factor y.val) ∧
          (∀ h, φ h ≠ 0 →
            (A.cut s hs).data.Pairs (C.a.val ^ n) (fun t : ↥R.source => t.val)
              (fun q : Σ b, Σ j, ↥(L b j).val.source => q.2.2.val)
              (C.image n h) (C.base hc h)
              (fun t q => ι q.1 q.2.1 q.2.2 = t)) ∧
          (∀ b : ↥(weyl x.G s), ∀ h, ψ b.val h ≠ 0 →
            (A.descent (project x.G s b.val)).data.Pairs ((C' b).a.val ^ n)
              (fun t : ↥R.target => t.val)
              (fun q : Σ j, ↥(L b j).val.target => q.2.val)
              ((C' b).image n h) ((C' b).base (hc' b) h) (fun _ _ => True))

def PrincipalTransportStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H)
    (A : Y.PrincipalData), A.CosetTransport → A.CosetDescent

end PacketTable.GLComparison
end Langlands.Endoscopy.Classification
