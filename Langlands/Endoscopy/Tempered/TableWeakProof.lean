import Langlands.Endoscopy.Tempered.TableWeakStatement
import Langlands.Endoscopy.Tempered.TableOperatorDetectionProof
import Langlands.Endoscopy.Tempered.LeviIsolationProof
import Langlands.Endoscopy.Tempered.RestrictedComparisonProof
import Langlands.Endoscopy.Generic.DescentProof

/-! # Extracting weak comparison on all supported table tests -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet MeasureTheory HarmonicAnalysis Whittaker

universe u v w i g r o a j y t l q b f h s d k m n α β γ δ

namespace TablePlace
variable {P : TablePlace.{u,v,w,i,g,r,o,a}}

/-- Local detection for an operator test map: some source test has nonzero operator
value, and the operator value equals the table operator on the zero extension of the
unaveraged identity-component test. -/
theorem detect (T : P.Detection.{u,v,w,i,g,r,o,a,j,y,t,l,q})
    {F : Type f} {A : LocalPair F} {φ : SchwartzBruhat P.H → F} (hop : P.OperatorTests A φ) :
    (∃ p, A.op p ≠ 0) ∧ ∀ f, A.op (φ f) = P.R.value P.p P.z (P.extend f) := by
  let : LocallyCompactSpace P.H := (P.B.group P.x).identity.isOpen.locallyCompactSpace
  have : P.haar.IsHaarMeasure := BaseChange.isHaarMeasure_comap_subtypeVal P.H
    (P.B.group P.x).identity.isOpen (P.B.group P.x).haar
  have hd := tableOperatorDetection P.R P.p P.z P.haar rfl T.ε P.c T.conj T.preserves
    T.Y T.adm T.T T.S
  obtain ⟨f, hf⟩ := hd.2 T.U T.χ T.split T.d₀ T.line T.unique T.occurs T.surj
  exact ⟨⟨φ f, (hop f).symm ▸ hf⟩, fun g => (hop g).trans (hd.1 g).1⟩

/-- A test supported at the word component is the zero extension of its restriction
to the identity subgroup. The plus condition is needed only for an even orthogonal row. -/
private theorem supported (hp : P.B.C.kind (P.B.P P.x).group = .evenO →
    P.p.component P.z ∈ (P.B.P P.x).family.plus)
    (f : P.B.S.Test (P.B.P P.x).group)
    (hf : P.B.S.Support (P.B.P P.x) (P.p.component P.z) f) : ∃ g, P.extend g = f := by
  let L := P.B.group P.x
  have ho : IsOpen (P.H : Set L.X) := L.identity.isOpen
  let g := SchwartzBruhat.restrictClosed (P.H.isClosed_of_isOpen ho) f
  refine ⟨g, ?_⟩
  apply Hecke.TestFunction.ext
  intro x
  change SchwartzBruhat.extendZero ho g ((1 : L.X)⁻¹ * x) = f.val x
  rw [inv_one, one_mul]
  by_cases hx : x ∈ (P.H : Set L.X)
  · exact SchwartzBruhat.extendZero_apply_of_mem ho g hx
  · rw [SchwartzBruhat.extendZero_apply_of_not_mem ho g hx]
    have he : P.B.C.kind (P.B.P P.x).group = .evenO := by
      by_contra h
      exact hx (P.B.S.connected _ h x)
    exact ((hf he).1 (hp he) x hx).symm

end TablePlace

/-- After local detection the isolation and support arguments are independent of how
one recovers the connected traces at the different places. Retain the same scalar
on the original local pair for comparison on connected tests. -/
theorem tableWeakOfDetection (P : TablePlace.{u,v,w,i,g,r,o,a}) (hpres : P.B.Presents P.x)
    (ht : P.x.G.Tempered P.x.ψ) (hp : P.B.C.kind (P.B.P P.x).group = .evenO →
    P.p.component P.z ∈ (P.B.P P.x).family.plus)
    {X : Type b} [Fintype X] {F : Type f} (C : RestrictedComparison.{b,f,h,s,d,k,m,n} X F)
    (x₀ : X) (hsum : C.Summed) (hfac : C.Factors) (htrans : C.Transfers)
    (hloc : P.Realizes (C.distinguished x₀))
    (hd : ∀ φ, P.OperatorTests (C.distinguished x₀) φ →
      (∃ p, (C.distinguished x₀).op p ≠ 0) ∧
        ∀ f, (C.distinguished x₀).op (φ f) = P.R.value P.p P.z (P.extend f))
    (hv : ∀ v, ∃ p, (C.auxiliary v x₀).op p ≠ 0)
    (L : LeviTests.{b,α,β,γ} X) [∀ v, Nonempty (L.Y v)] {Λ : Type δ} [Monoid Λ]
    (coord : X → (Λ →* ℂ)) (hinj : Function.Injective coord) (hcov : L.Covers coord)
    (htr : ∀ v, LinearIndependent ℂ (L.trace v)) (hreal : C.RealizesLevi L) :
    ∃ e : ℂ, e ≠ 0 ∧ (∀ f h, (C.distinguished x₀).matchesTest f h →
      (C.distinguished x₀).stable h = e * (C.distinguished x₀).op f) ∧
      let s := P.p.component P.z + (P.B.P P.x).sArthur
      ∀ f, P.B.S.Support (P.B.P P.x) s f → ∀ h, (P.D.E P.x s).Matches f h →
        (P.D.E P.x s).value h = e * P.R.value P.p P.z f := by
  obtain ⟨φ, ψ, hop, hst, hmatch⟩ := hloc
  obtain ⟨h₀, hval⟩ := hd φ hop
  have hi : LinearIndependent ℂ C.arch := by
    have h := leviIsolation L coord hinj hcov htr
    refine Fintype.linearIndependent_iff.mpr fun f hf => Fintype.linearIndependent_iff.mp h f ?_
    funext t
    obtain ⟨t', ht'⟩ := hreal t
    simpa only [Finset.sum_apply, Pi.smul_apply, ht', Pi.zero_apply] using congrFun hf t'
  obtain ⟨e, he, heq⟩ := restrictedComparison C hsum hfac htrans hi x₀ hv h₀
  have hb : Generic.TemperedBlocks (P.B.P P.x) := hpres.2.mp ht
  rw [hb.sArthur_eq_zero, add_zero]
  refine ⟨e, he, heq, ?_⟩
  intro s f hf h hm
  obtain ⟨g, rfl⟩ := TablePlace.supported hp f hf
  exact (hst h).symm.trans ((heq _ _ (hmatch g h hm)).trans (congrArg (e * ·) (hval g)))

/-- Weak proportionality with one nonzero scalar on all supported packet-table tests
at a tempered presented row. -/
theorem tableWeak : TableWeakStatement.{u,v,w,i,g,r,o,a,j,y,t,l,q,b,f,h,s,d,k,m,n,α,β,γ,δ} := by
  intro P hpres ht hp T X _ F C x₀ hsum hfac htrans hloc haux L _ Λ _ coord hinj hcov htr hreal
  have hv : ∀ v, ∃ p, (C.auxiliary v x₀).op p ≠ 0 := by
    intro v
    obtain ⟨Q, ⟨Tv⟩, φv, hv⟩ := haux v
    exact (TablePlace.detect Tv hv).1
  obtain ⟨e, he, _, h⟩ := tableWeakOfDetection P hpres ht (fun _ => hp) C x₀ hsum hfac htrans
    hloc (fun _ => TablePlace.detect T) hv L coord hinj hcov htr hreal
  exact ⟨e, he, h⟩

end Langlands.Endoscopy.Tempered
