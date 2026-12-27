import Langlands.Endoscopy.Tempered.CriticalDoubleStatement

/-! # Weights and simultaneous projections of the doubled comparison -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical NumberField
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Generic Parameter Parameter.GlobalGL Data MokComponents
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open StandardModel.ParameterImage Langlands.Stabilization.Global Coefficient
open Langlands.Global Langlands.Global.AdelicFunctoriality
open TwistedBalance CriticalBalance EllipticFamilies
open Langlands.GroupScheme

universe B I U₁ V₁ t l z y M d₁ a₁ b₁ c₁ y₁ n₁ g₁

private theorem two_labels {G : Type*} [Group G] [Finite G] (card : Nat.card G = 2)
    (f g : Case1 1 1 ≃* G) : f = g := by
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at card
  ext x
  by_cases h : x = 1
  · simp [h]
  have hf : 1 ≠ f x := fun eq => h (f.injective (eq.symm.trans (map_one f).symm))
  have hg : 1 ≠ g x := fun eq => h (g.injective (eq.symm.trans (map_one g).symm))
  by_contra ne
  have three : ({1, f x, g x} : Finset G).card = 3 := by simp [hf, hg, ne]
  have le := Finset.card_le_univ ({1, f x, g x} : Finset G)
  omega

private theorem companion_label {G : Type*} [Group G] (h : Subsingleton G) :
    Nonempty (Case2 1 ≃* G) := by
  let _ : Unique G := ⟨⟨1⟩, fun _ => h.elim _ _⟩
  have one : ∀ x : Case2 1, x = 1 := by
    intro x
    induction x using QuotientGroup.induction_on with | H x =>
      have eq : x = 1 := by
        funext i
        exact absurd (Fin.val_eq_zero i.val) i.property
      rw [eq]
      rfl
  let _ : Unique (Case2 1) := ⟨⟨1⟩, one⟩
  exact ⟨MulEquiv.ofUnique⟩

set_option maxHeartbeats 4000000 in
theorem criticalDouble : CriticalDoubleStatement.{B,I,U₁,V₁,t,l,z,y,M,d₁,a₁,b₁,c₁,y₁,n₁,g₁} := by
  intro hecke K cofinal rows place critical two packet components signs torus barred coeff ker kappa
    plane blocks rank labels mok balance elliptic doubled hs ha σ F _ _ K₀ _ _ _ A n Z Idx H D C'
    V₀ _ _ N a₀ J φ e v Ac Av R _ Rv _ ψ ψv p pv q X Xv Q J₀ _ S d i all pattern even geom rot
    kernel realizes spectrum relative generic genericV simple simpleV inner innerV block conn M₀
    distinct bal comp compV away t₀ c₀ res U₀ cov admiss symm lifts liftsV bounds trivialX covers Y
    inducing U Bv reductive preserves levi twisted factors
  obtain ⟨onto, _, pres⟩ := K.traces K.family K.levels K.projection K.weights K.multiplicity
    K.supplementary.leading K.supplementary.positive J t₀ c₀ U₀ cov admiss symm (res.traceable t₀ c₀)
    (res.bounded t₀ c₀ bounds)
  have he := onto e.val lifts
  obtain ⟨π, range, data⟩ := factors he
  let T := FamilyTraces.expansion J t₀ c₀ U₀ hs ha e.val he X cov π
  obtain ⟨πv, summands, compare⟩ := (cofinal rows hs ha J e t₀ c₀ U₀ cov he X Q trivialX covers π).2
    v.val U Xv 1 Bv reductive preserves
  have probe := (hecke K hs ha J e t₀ c₀ U₀ cov res he X Q admiss symm bounds inducing π).2
    v.val U Xv 1 Bv πv liftsV range levi twisted (compare (data πv summands)) π
  obtain ⟨_, presents, bounded, _, lhs, _⟩ := pres hs ha e.val he X π
  obtain ⟨ontoV, _, forms, _, πv', presentsV, boundedV⟩ := K.companion K.negative K.hilbert
    T v.val U hs Xv 1 Bv presents bounded (onto v.val liftsV) range levi twisted
  let T' := FamilyCompanion.expansion T v.val U hs Xv 1 Bv πv'
  have finite := (blocks ψ geom).1
  obtain ⟨ε, _, ready, _⟩ := place critical two packet K.localize.linear components signs torus
    K.supplementary.traces K.supplementary.leading hs ha J.system e.val X Q d _ T' generic comp.terms
    realizes spectrum relative finite rot kernel (fun _ => rfl) he presentsV boundedV
    (fun δ _ => (probe πv').isolates δ) (probe πv').interpolation
  have multi : S.mult i = 2 := by
    obtain ⟨j, hj⟩ := pattern.1
    exact all j ▸ hj
  obtain ⟨size, unique, weight⟩ := ((barred coeff ker kappa σ Ac simple ψ X.barred).2.1
    plane components signs torus blocks geom).2.2 inner i all multi even
  obtain ⟨single, full, weightV⟩ := (barred coeff ker kappa σ Av simpleV ψv Xv.barred).2.2
    rank block innerV conn
  have ids := balance J φ M₀ hs ha σ e X U₀ he bal lhs
  obtain ⟨⟨pair, main, companion, _⟩, unitary⟩ := doubled J φ M₀ hs ha σ e v Ac Av X Xv U₀ he
    (Q.expansion hs ha ε) U.levi distinct (elliptic J φ M₀ hs ha σ e Ac X comp).1
    (elliptic J φ M₀ hs ha σ v Av Xv compV).1 weight weightV unique full single
    (compV.terms.2.2.2.1 genericV) ontoV (fun f => (forms f).1) ids away ready
  refine ⟨⟨pair, main, companion⟩, ?_⟩
  rintro ⟨special, half⟩
  have card := Fintype.card_eq_one_iff.mpr ⟨i, all⟩
  have count : Fintype.card {j // S.mult j = 2} = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨⟨i, multi⟩, fun j => Subtype.ext (all j.val)⟩
  obtain ⟨_, _, tag, order, lab⟩ := (labels S 1 card).1 pattern 1 count
  obtain ⟨_, _, _, read⟩ := components signs torus ψ d
  obtain ⟨loc, _, ell⟩ := (read X.barred finite rot).2.2.2 mok 1 1 tag (lab special) order
  refine ⟨⟨loc⟩, companion_label single, ?_⟩
  intro loc' locV
  let _ := X.components.finite
  have eq := two_labels size loc loc'
  subst loc'
  obtain ⟨A, eq, eqV, _⟩ := unitary (fun j => half j.val j.property) loc locV ell
  exact ⟨A, eq, eqV⟩

end Langlands.Endoscopy.Tempered
