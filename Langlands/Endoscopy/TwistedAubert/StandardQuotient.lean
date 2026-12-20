import Langlands.Endoscopy.TwistedAubert.Separation
import Langlands.Endoscopy.TwistedAubert.SignedDescent
import Langlands.Endoscopy.TwistedAubert.TerminalSequence
import Langlands.BaseChange.TwistedCharacter.Exactness

/-! # Passing a standard module trace identity to the irreducible quotient -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open BaseChange WeylBranchPieces MeasureTheory HarmonicAnalysis
universe u v w a b c d
variable {G : Type u} [Group G] [TopologicalSpace G]
  {X Y Z : TraceDiagram.{u,v} G}
  {V : Type w} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
  {W : Type a} [AddCommGroup W] [Module ℂ W] {δ : Representation ℂ G W}
  {U : Type b} [AddCommGroup U] [Module ℂ U] {τ : Representation ℂ G U}
  {m : ℕ} {p : (X.ρ m).IntertwiningMap π} {q : (Y.ρ m).IntertwiningMap δ}
  {r : (Z.ρ m).IntertwiningMap τ}
  {I : Type c} [AddCommGroup I] [Module ℂ I] {ι : Representation ℂ G I}
  {K : Type d} [AddCommGroup K] [Module ℂ K] {κ : Representation ℂ G K}

/-- A quotient whose kernel contains no further copy of the quotient as a
subquotient. The operators on both terms induce the specified operator `A`. -/
structure SingleQuotient (κ : Representation ℂ G K) (ι : Representation ℂ G I)
    (π : Representation ℂ G V) (A : Module.End ℂ V) where
  incl : κ.IntertwiningMap ι
  proj : ι.IntertwiningMap π
  inj : Function.Injective incl
  onto : Function.Surjective proj
  exactness : incl.toLinearMap.range = proj.toLinearMap.ker
  absent : ¬ IsSubquotient κ π
  op : Module.End ℂ I
  kerOp : Module.End ℂ K
  sub : op ∘ₗ incl.toLinearMap = incl.toLinearMap ∘ₗ kerOp
  quot : proj.toLinearMap ∘ₗ op = A ∘ₗ proj.toLinearMap

namespace TraceDiagram

theorem ChainMap.natural (i : ChainMap X Y) (hp : X.Resolves m p) (hq : Y.Resolves m q)
    (hi : ∀ x, Y.op m (i.map m x) = i.map m (X.op m x)) :
    hq.signedOp ∘ₗ (i.induced hp hq).toLinearMap =
      (i.induced hp hq).toLinearMap ∘ₗ hp.signedOp := by
  exact LinearMap.ext (hp.natural hq (i.map m).toLinearMap (i.induced hp hq)
    (fun x => (i.induced_apply hp hq x).symm) hi)

theorem Resolves.detects_of_signedOp (hp : X.Resolves m p) (hi : π.IsIrreducible)
    (A : Module.End ℂ V) (β : ℂ) (h : hp.signedOp = β • A) : X.Detects m p A β := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) π.asModule
  obtain ⟨y,hy⟩ := exists_ne (0 : V)
  obtain ⟨x,rfl⟩ := hp.2.2 y
  refine ⟨x,hy,?_⟩
  have he := LinearMap.congr_fun h (p x)
  rw [hp.signedOp_apply,LinearMap.smul_apply] at he
  rw [← smul_smul, ← he, smul_smul, ← mul_pow]
  simp

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

/-- Additivity at a common terminal degree, using the maps induced by the
complexes and the signed operators on the three quotients. -/
theorem ChainMap.Exact.alternating {i : ChainMap X Y} {j : ChainMap Y Z} (e : Exact i j)
    (hp : X.Resolves m p) (hq : Y.Resolves m q) (hr : Z.Resolves m r)
    (ha : IsAdmissible π) (hb : IsAdmissible δ) (hc : IsAdmissible τ)
    (hi : ∀ x, Y.op m (i.map m x) = i.map m (X.op m x))
    (hj : ∀ y, Z.op m (j.map m y) = j.map m (Y.op m y)) (f : SchwartzBruhat G) :
    Y.alternating μ m f = X.alternating μ m f + Z.alternating μ m f := by
  obtain ⟨h₁,h₂,h₃⟩ := e.induced hp hq hr
  have h := twistedDistribution_shortExact μ ha hb hc (i.induced hp hq) (j.induced hq hr)
    h₁ h₃ h₂ hp.signedOp hq.signedOp hr.signedOp (i.natural hp hq hi) (j.natural hq hr hj).symm
  rw [hq.trace_signedOp μ hb,hp.trace_signedOp μ ha,hr.trace_signedOp μ hc,h,LinearMap.add_apply]

end TraceDiagram

namespace SingleQuotient
open TraceDiagram
variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] {i : ChainMap X Y} {j : ChainMap Y Z}
  {A : V ≃ₗ[ℂ] V} {β : ℂ} (Q : SingleQuotient κ ι π A.toLinearMap)

/-- Compare the two copies of `π`, one on the standard quotient and one
on the terminal subrepresentation. Only the middle trace identity is needed. -/
theorem trace (hπ : π.IsIrreducible) (ha : IsAdmissible π) (hb : IsAdmissible δ)
    (hc : IsAdmissible τ) (hI : IsAdmissible ι) (hK : IsAdmissible κ)
    (e : ChainMap.Exact i j) (hp : X.Resolves m p) (hq : Y.Resolves m q) (hr : Z.Resolves m r)
    (hi : ∀ x, Y.op m (i.map m x) = i.map m (X.op m x))
    (hj : ∀ y, Z.op m (j.map m y) = j.map m (Y.op m y))
    (ht : ¬ IsSubquotient τ π)
    (hs : ∀ f, Y.alternating μ m f = β * twistedDistribution μ ι hI Q.op f) (f : SchwartzBruhat G) :
    X.alternating μ m f = β * twistedDistribution μ π ha A.toLinearMap f := by
  obtain ⟨g,hg,hgK,hgτ⟩ := isolate_trace μ hπ ha hK hc Q.absent ht f
  have he := hs g
  have hhead := twistedDistribution_shortExact μ hK hI ha Q.incl Q.proj Q.inj Q.onto Q.exactness
    Q.kerOp Q.op A.toLinearMap Q.sub Q.quot
  rw [e.alternating μ hp hq hr ha hb hc hi hj, hp.trace_signedOp μ ha, hr.trace_signedOp μ hc,
    hhead, LinearMap.add_apply, hgK, hgτ, add_zero, zero_add, hg, hg] at he
  rw [hp.trace_signedOp μ ha]
  exact he

/-- A standard-module calculation and two multiplicity-one exclusions give
a detecting vector for the irreducible subrepresentation's complex. -/
theorem detects (hπ : π.IsIrreducible) (ha : IsAdmissible π) (hb : IsAdmissible δ)
    (hc : IsAdmissible τ) (hI : IsAdmissible ι) (hK : IsAdmissible κ)
    (e : ChainMap.Exact i j) (hp : X.Resolves m p) (hq : Y.Resolves m q) (hr : Z.Resolves m r)
    (hi : ∀ x, Y.op m (i.map m x) = i.map m (X.op m x))
    (hj : ∀ y, Z.op m (j.map m y) = j.map m (Y.op m y))
    (ht : ¬ IsSubquotient τ π)
    (hs : ∀ f, Y.alternating μ m f = β * twistedDistribution μ ι hI Q.op f)
    (θ : G ≃* G) (hθ : Continuous θ) (hθ₂ : Function.Involutive θ)
    (hx : ∀ g v, X.op m (X.ρ m g v) = X.ρ m (θ g) (X.op m v))
    (hA : ∀ g v, A (π g v) = π (θ g) (A v)) : X.Detects m p A.toLinearMap β :=
  hp.detects_of_signedOp hπ _ _ (hp.signedOp_eq_of_trace μ ha hπ θ hθ hθ₂ hx A hA β
    (Q.trace μ hπ ha hb hc hI hK e hp hq hr hi hj ht hs))

end SingleQuotient
end Langlands.Endoscopy.TwistedAubert
