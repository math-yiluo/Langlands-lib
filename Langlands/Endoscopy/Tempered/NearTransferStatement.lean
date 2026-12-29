import Langlands.Endoscopy.Tempered.OrderedCutoffStatement
import Langlands.Endoscopy.Tempered.PacketNeighborhoodsStatement

/-! # Ordinary matching from local comparisons of measured fibers -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Generic MeasureTheory HarmonicAnalysis TraceFormula ChartRows

universe g h k i j l m n

/-- It suffices to compare the undilated fibers for labels whose source
orbit or pair of target orbits meets a fixed identity neighborhood. -/
def NearTransferStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {ν : Measure H} [ν.IsHaarMeasure]
    {K : Type k} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [LocallyCompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    {ρ : Measure K} [ρ.IsHaarMeasure]
    {I : Type i} (T : TwistedTransferDatum.{g,i,j} G (MonoidHom.id G) I)
    (L : TwistedTransferDatum.{h,i,l} H (MonoidHom.id H) I)
    (R : TwistedTransferDatum.{k,i,m} K (MonoidHom.id K) I)
    (hL : Converges L) (hR : Converges R),
    T.IsNormalized μ → L.IsNormalized ν → R.IsNormalized ρ →
    ∀ {Y Z P : Type} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace P]
    [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z] [AddCommGroup P] [Module F P]
    [MulAction G Y] [MulAction H Z] [MulAction K P]
    [SMulCommClass G F Y] [SMulCommClass H F Z] [SMulCommClass K F P]
    {Q : Type n} (X : Q → OrbitRow μ Y) (A : Q → OrbitRow ν Z) (B : Q → OrbitRow ρ P)
    (e : OpenPartialHomeomorph Y G) (a : OpenPartialHomeomorph Z H) (b : OpenPartialHomeomorph P K)
    (d r s : ℕ), ConjugacyChart e → ConjugacyChart a → ConjugacyChart b →
    (∀ q (t : Fˣ), ∃ q', (X q).Rescales (X q') d t ∧
      (A q).Rescales (A q') r t ∧ (B q).Rescales (B q') s t) →
    NearRows T L R (fun γ => ∃ q, Fiber T e γ (X q) ∧ Fiber L a γ (A q) ∧ Fiber R b γ (B q)) →
    FactorNeighborhoods (F := F) X A B e a b d r s (fun f g => ∀ γ,
      ordinarySum T γ f = Distribution.tensor (distribution L hL γ) (distribution R hR γ) g)

end Langlands.Endoscopy.Tempered
