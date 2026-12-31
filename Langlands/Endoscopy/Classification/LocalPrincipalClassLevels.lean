import Langlands.Endoscopy.Classification.LocalPrincipalClassPairs
import Langlands.Endoscopy.Classification.LocalPrincipalClassScalar
import Langlands.Endoscopy.Classification.LocalPrincipalRoots
import Langlands.Endoscopy.Classification.LocalPrincipalSignsProof
import Langlands.Representation.Aubert.General.RationalLeviUnimodularityReduction

/-! # Orbit transport in the two principal level coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory HarmonicAnalysis TwistedAubert Aubert.ActualCutComplex BaseChange Filter
open scoped Classical
universe u v w i g r o a b d

namespace PrincipalCuts

private theorem change_coset {G : Type g} {M : Type b}
    [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [Group M] [TopologicalSpace M]
    [NonarchimedeanGroup M] [LocallyCompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (e : G ≃ₜ* M) (μ : Measure G) (K : OpenSubgroup M) (U : OpenSubgroup G)
    (hK : IsCompact (K : Set M)) (hU : IsCompact (U : Set G))
    (h : ∀ x, x ∈ U ↔ e x ∈ K) (t x : G) :
    Jacquet.DeepLevel.coset (μ.map e) K hK (e t) (e x) =
      Jacquet.DeepLevel.coset μ U hU t x := by
  have he : e ⁻¹' (K : Set M) = (U : Set G) := Set.ext fun v => (h v).symm
  have hm : (μ.map e).real (K : Set M) = μ.real (U : Set G) := by
    exact congrArg ENNReal.toReal
      ((Measure.map_apply (μ := μ) e.continuous.measurable K.isOpen.measurableSet).trans
        (congrArg μ he))
  have hs : Hecke.haarScale (e t) = Hecke.haarScale t := by
    exact congrArg (fun c : NNReal => ((c : ℝ) : ℂ))
      (Aubert.General.modularCharacter_continuousMulEquiv e t)
  change Hecke.haarScale (e t) *
    Hecke.HeckeAlgebra.normalizedIndicator (μ.map e) K hK (e x * (e t)⁻¹) =
    Hecke.haarScale t * Hecke.HeckeAlgebra.normalizedIndicator μ U hU (x * t⁻¹)
  rw [hs, ← map_inv, ← map_mul, Hecke.HeckeAlgebra.normalizedIndicator_apply,
    Hecke.HeckeAlgebra.normalizedIndicator_apply, hm]
  by_cases hx : x * t⁻¹ ∈ U
  · rw [Set.indicator_of_mem ((h _).mp hx), Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem (mt (h _).mpr hx), Set.indicator_of_notMem hx]

private theorem Descent.ClassCover.with_level
    {G : LocalGroup.{g}} {M : LocalGroup.{b}} {θ : MulAut G.X} {τ : MulAut M.X}
    [NonarchimedeanGroup G.X] [NonarchimedeanGroup M.X]
    [G.haar.IsMulRightInvariant] [M.haar.IsMulRightInvariant]
    {P : Descent G θ M τ} {K : OpenSubgroup G.X} {z h : M.X}
    {I : Type*} {T : Type*} {x : I → Orbit G θ} {y : T → Orbit M τ}
    {rel : I → T → Prop} (hc : P.ClassCover K z h x y rel)
    (hs : Descent.StrictOrbitStatement.{g,b}) (hK : IsCompact (K : Set G.X))
    (hz : z ∈ Subgroup.center M.X) (U : OpenSubgroup M.X) (hU : IsCompact (U : Set M.X))
    (hL : P.level K = U) (f : SchwartzBruhat G.X)
    (hf : f = ((P.chart.root (z * h) : ℂ)⁻¹) •
      Jacquet.DeepLevel.coset G.haar K hK (P.chart.i (z * h))) :
    P.Pairs z x y f (Jacquet.DeepLevel.coset M.haar U hU h) rel := by
  subst U f
  exact hc.pairs hs hK hU hz

set_option maxHeartbeats 600000 in
theorem Ordinary.Level.pairs {L : LocalGroup.{g}} {P : Ordinary.{g,r} L}
    [SecondCountableTopology (connected L).X]
    [(connected L).haar.IsMulRightInvariant] [P.levi.haar.IsMulRightInvariant]
    {φ : SchwartzBruhat P.levi.X} (C : P.Level φ) (Q : P.Constant)
    (hs : Descent.StrictOrbitStatement.{g,g})
    (hc : IsCompact (C.preimage : Set P.levi.X)) (n : ℕ) (h : P.levi.X)
    {I : Type*} {T : Type*} {x : I → Orbit (connected L) 1} {y : T → Orbit P.levi 1}
    {rel : I → T → Prop}
    (hcov : Q.data.ClassCover C.data.K (C.a.val ^ n) h x y rel) :
    Q.data.Pairs (C.a.val ^ n) x y (C.image n h) (C.base hc h) rel := by
  let := P.na
  let : NonarchimedeanGroup P.levi.X := inferInstanceAs (NonarchimedeanGroup P.M)
  refine hcov.with_level hs C.data.compact ((Subgroup.center _).pow_mem C.a.property n)
    C.preimage hc ?_ (C.image n h) ?_
  · ext m
    exact iff_of_eq (congrArg (fun t => t ∈ C.data.K) (Q.diagonal m))
  · let m := C.a.val ^ n * h
    have hw : P.weight m = (Q.data.chart.root m : ℂ)⁻¹ := by
      exact (Units.val_inv_eq_inv_val
        (HaarModulus.closedHalfCharacter P.U P.closed P.M P.h.levi_le_normalizer m)).trans
        (congrArg Inv.inv (Q.root_eq m).symm)
    exact congrArg₂ (fun (c : ℂ) (t : (connected L).X) =>
      c • Jacquet.DeepLevel.coset (connected L).haar C.data.K C.data.compact t)
      hw (Q.diagonal m).symm

end PrincipalCuts
namespace PacketTable.GLComparison
open PrincipalCuts
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}

set_option maxHeartbeats 1200000 in
theorem CutLevi.Level.pairs {s : Cuts x.G.degree} {P : Y.CutLevi s}
    [(D.gl x).glGroup.haar.IsMulRightInvariant] [P.M.haar.IsMulRightInvariant]
    {φ : SchwartzBruhat P.M.X} (C : P.Level φ)
    (ht : Function.Involutive (D.gl x).twist) (hs : Descent.StrictOrbitStatement.{g,b})
    (hc : IsCompact (C.preimage : Set P.M.X)) (n : ℕ) (h : P.M.X)
    {I : Type*} {T : Type*} {v : I → Orbit (D.gl x).glGroup (D.gl x).twist}
    {y : T → Orbit P.M P.τ} {rel : I → T → Prop}
    (hcov : P.data.ClassCover C.ambient (C.a.val ^ n) h v y rel) :
    P.data.Pairs (C.a.val ^ n) v y (C.image n h) (C.base hc h) rel := by
  let := H.topology
  let := H.generalLinearNonarchimedean x.G.degree
  let := H.generalLinearT2Space x.G.degree
  let := H.generalLinearLocallyCompactSpace x.G.degree
  let := borel (Langlands.GeneralLinear x.G.degree E.Carrier)
  let : BorelSpace (Langlands.GeneralLinear x.G.degree E.Carrier) := ⟨rfl⟩
  let := C.na
  let : NonarchimedeanGroup (D.gl x).glGroup.X :=
    NonarchimedeanGroup.nonarchimedean_of_emb Y.target.toMonoidHom
      Y.target.toHomeomorph.isOpenEmbedding
  have hk : IsCompact (C.ambient : Set (D.gl x).glGroup.X) :=
    Y.target.symm.toHomeomorph.isCompact_preimage.mpr C.data.compact
  refine hcov.with_level hs hk ((Subgroup.center _).pow_mem C.a.property n)
    C.preimage hc ?_ (C.image n h) ?_
  · ext m
    change Y.target.symm (P.data.chart.i m) ∈ C.data.K ↔
      (Aubert.ActualCutComplex.shape s).leviEmbedding E.Carrier (P.e m) ∈ C.data.K
    rw [P.diagonal, Y.target.symm_apply_apply]
  · let m := C.a.val ^ n * h
    have hw : P.weight m = (P.data.chart.root m : ℂ)⁻¹ := by
      rw [P.root_eq ht]
      exact Units.val_inv_eq_inv_val _
    have ht' : Y.target.symm (P.data.chart.i m) =
        (Aubert.ActualCutComplex.shape s).leviEmbedding E.Carrier (P.e m) := by
      rw [P.diagonal, Y.target.symm_apply_apply]
    ext t
    have he := change_coset Y.target.symm (D.gl x).glGroup.haar C.data.K C.ambient
      C.data.compact hk (fun _ => Iff.rfl) (P.data.chart.i m) t
    rw [ht'] at he
    exact congrArg₂ (· * ·) hw he

set_option maxHeartbeats 1200000 in
/-- Comparison on one ambient row, with the scalar equation given directly
for the chosen list of Levi rows and map of source indices. -/
theorem PrincipalData.transport_row {A : Y.PrincipalData}
    (ht : Function.Involutive (D.gl x).twist)
    [SecondCountableTopology (connected (B.group x)).X]
    (hg : Descent.StrictOrbitStatement.{g,b}) (ho : Descent.StrictOrbitStatement.{g,g})
    [(D.gl x).glGroup.haar.IsMulRightInvariant] [(connected (B.group x)).haar.IsMulRightInvariant]
    {s : Cuts x.G.degree} {hs : reflect s = s}
    [(A.cut s hs).M.haar.IsMulRightInvariant]
    (h₄ : ∀ q ∈ standard x.G, (A.ordinary q).levi.haar.IsMulRightInvariant)
    {φ : SchwartzBruhat (A.cut s hs).M.X}
    {ψ : ∀ b, SchwartzBruhat (A.ordinary (project x.G s b)).levi.X}
    {C : (A.cut s hs).Level φ}
    {V : ∀ b : ↥(weyl x.G s), (A.ordinary (project x.G s b.val)).Level (ψ b.val)}
    (hc : IsCompact (C.preimage : Set (A.cut s hs).M.X))
    (hv : ∀ b, IsCompact ((V b).preimage : Set (A.ordinary (project x.G s b.val)).levi.X))
    {χ : Bool → ℂˣ} {n : ℕ}
    {R : Row (D.gl x).glGroup (connected (B.group x)) (D.gl x).twist}
    {k : ↥(weyl x.G s) → ℕ}
    {L : ∀ b : ↥(weyl x.G s), Fin (k b) → ↥(A.levis s hs b.val)}
    {ι : ∀ b j, ↥(L b j).val.source → ↥R.source}
    (hf : ∀ b j y, R.factor (ι b j y).val = χ b.val ^ n * (L b j).val.factor y.val)
    (hx : ∀ h, φ h ≠ 0 → (A.cut s hs).data.ClassCover C.ambient (C.a.val ^ n) h
      (fun t : ↥R.source => t.val)
      (fun q : Σ b, Σ j, ↥(L b j).val.source => q.2.2.val)
      (fun t q => ι q.1 q.2.1 q.2.2 = t))
    (hy : ∀ b : ↥(weyl x.G s), ∀ h, ψ b.val h ≠ 0 →
      (A.descent (project x.G s b.val)).data.ClassCover (V b).data.K ((V b).a.val ^ n) h
        (fun t : ↥R.target => t.val) (fun q : Σ j, ↥(L b j).val.target => q.2.val)
        (fun _ _ => True)) :
    (∀ b j y, R.factor (ι b j y).val = χ b.val ^ n * (L b j).val.factor y.val) ∧
    (∀ h, φ h ≠ 0 → (A.cut s hs).data.Pairs (C.a.val ^ n) (fun t : ↥R.source => t.val)
      (fun q : Σ b, Σ j, ↥(L b j).val.source => q.2.2.val) (C.image n h) (C.base hc h)
      (fun t q => ι q.1 q.2.1 q.2.2 = t)) ∧
    (∀ b : ↥(weyl x.G s), ∀ h, ψ b.val h ≠ 0 →
      (A.descent (project x.G s b.val)).data.Pairs ((V b).a.val ^ n) (fun t : ↥R.target => t.val)
        (fun q : Σ j, ↥(L b j).val.target => q.2.val)
        ((V b).image n h) ((V b).base (hv b) h) (fun _ _ => True)) := by
  refine ⟨hf, ?_, ?_⟩
  · exact fun h hh => C.pairs ht hg hc n h (hx h hh)
  · intro b h hh
    have hq := (signs x.G).1 s hs b.val b.property
    let := h₄ _ hq
    exact (V b).pairs (A.descent _) ho (hv b) n h (hy b h hh)

set_option maxHeartbeats 1200000 in
theorem PrincipalData.ScalarClasses.transport {A : Y.PrincipalData} (ha : A.ScalarClasses)
    (ht : Function.Involutive (D.gl x).twist)
    [SecondCountableTopology (connected (B.group x)).X]
    (hg : Descent.StrictOrbitStatement.{g,b}) (ho : Descent.StrictOrbitStatement.{g,g}) :
    A.CosetTransport := by
  obtain ⟨h₁,h₂,h₃,h₄,he⟩ := ha
  intro s hs φ ψ
  obtain ⟨C,V,χ,hc,hv,he'⟩ := he s hs φ ψ
  refine ⟨C,V,χ,hc,hv,?_⟩
  filter_upwards [he'] with n hn
  intro R hR
  obtain ⟨k,L,ι,hf,hx,hy⟩ := hn R hR
  let := h₃ s hs
  exact ⟨k, L, ι, PrincipalData.transport_row (A := A) (C := C) (V := V) (ψ := ψ)
    (L := L) (ι := ι) (R := R) (χ := χ) (n := n) ht hg ho h₄ hc hv hf hx hy⟩

end PacketTable.GLComparison
end Langlands.Endoscopy.Classification
