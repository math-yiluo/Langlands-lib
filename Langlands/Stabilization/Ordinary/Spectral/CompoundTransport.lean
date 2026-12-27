import Langlands.Stabilization.Ordinary.Spectral.CompoundOrbital
import Langlands.Stabilization.Ordinary.Spectral.CompoundVanishing
import Langlands.Stabilization.Ordinary.Spectral.OrbitRows

/-! The spectral row identity in the transport between corresponding Levi subgroups. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 400000

open Finset Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral.InvariantInduction.Site

attribute [local instance] OrbitRows.rep GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

universe a b c k s m l p v z u₁ v₁ w₁ e₁ x₁ t₁ r₁ b₁ i₁ a₁ g₁ y₁ n₁ p₁
universe u₂ v₂ w₂ k₂ r₂ i₂ a₂ b₂ c₂ d₂ e₂ y₂ n₂ p₂ q₂ t₂ x₂ l₂
variable {F : Type} [Field F] [NumberField F] {X : Site.{a,b,c} F}
    {E : Type k} {D : LeviExtensionSum.{k,s,m,l} E}
    (L : X.StarLevis D) (f : X.Test) (R : D.Star) (d : D.Datum R) (φ : D.Index R d)
    (A : OrbitRows.{m,l,p,v,z} F) (j : A.Datum) (η : A.Φ j)

def CompoundTerm.piece (C : X.CompoundTerm) (h : ↥C.Q.D.P.S) (f : X.Test) : ℂ :=
  C.P.stable h (C.T.transfer h (C.test f))

/-- Match the proper extensions with the selected translates and
identify a finite unitary row inside the enlarged spectrum. -/
structure CompoundMatch where
  term : CompoundTerm.{a,b,c,u₂,v₂,w₂,k₂,r₂,i₂,a₂,b₂,c₂,d₂,e₂,y₂,n₂,p₂,q₂,t₂,x₂,l₂} X
  extensions : D.Extension R d ≃ ↥term.P.known
  weight : ∀ h, D.extensionWeight R d h =
    (term.Q.D.P.G (extensions h).val).weight term.Q.D.P.M
  value : ∀ h, D.value R d h φ = term.piece (extensions h).val f
  full : ¬ X.S.G.toMultipleGroup.IsQuasiSplit → term.P.known = univ
  quasi : ∀ hq, L.invariant hq R d φ = (term.T.row term.Q.g).comp term.test
  embed : (X.formulas.level term.component).Rep.{0} term.M ↪ A.Label
  factor : ∀ π, (A.matrix j).factor η (embed π) = term.T.delta π
  outside : ∀ ρ, ρ ∉ Set.range embed → (A.matrix j).factor η ρ = 0
  ordinary : ∀ π, A.value (embed π) =
    invariantCharacter term.ops term.M π (X.formulas.test term.component f)

namespace CompoundMatch

variable {L f R d φ A j η} (H : CompoundMatch L f R d φ A j η)

theorem proper : D.B R d φ = H.term.P.proper (H.term.test f) := by
  let _ := D.finiteExtension R d
  let _ := Fintype.ofFinite (D.Extension R d)
  let g := fun h : ↥H.term.Q.D.P.S => (H.term.Q.D.P.G h).weight H.term.Q.D.P.M *
    H.term.piece h f
  rw [LeviExtensionSum.B, finsum_eq_sum_of_fintype]
  calc
    _ = ∑ j : ↥H.term.P.known, g j.val := by
      refine Fintype.sum_equiv H.extensions _ _ fun h => ?_
      rw [H.weight, H.value]
    _ = ∑ j ∈ H.term.P.known, g j := sum_attach _ _
    _ = _ := by
      simp only [CompoundDescent.Partial.proper, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, smul_eq_mul, g, CompoundTerm.piece]

theorem invariant :
    (L.correspondence f).I R d φ = H.term.T.row H.term.Q.g (H.term.test f) := by
  by_cases hq : X.S.G.toMultipleGroup.IsQuasiSplit
  · simp only [StarLevis.correspondence, dite_eq_left hq, H.quasi, LinearMap.comp_apply]
  · simp only [StarLevis.correspondence, dite_eq_right hq]
    exact H.proper.trans (DFunLike.congr_fun
      (H.term.P.complete H.term.unitary H.term.near (H.full hq)) _)

theorem stable (hq : X.S.G.toMultipleGroup.IsQuasiSplit) :
    (L.correspondence f).S R d φ = H.term.form f := by
  simp only [StarLevis.correspondence, dite_eq_left hq, H.quasi, H.proper, CompoundTerm.form,
    LinearMap.comp_apply, CompoundDescent.Partial.residual, LinearMap.sub_apply]

include H in
theorem hasSum : HasSum (fun ρ => (A.matrix j).factor η ρ * A.value ρ)
    ((L.correspondence f).I R d φ) := by
  have he := congrArg (· + H.term.P.proper (H.term.test f)) (H.term.form_apply f)
  simp only [CompoundTerm.form, LinearMap.comp_apply, CompoundDescent.Partial.residual,
    LinearMap.sub_apply, sub_add_cancel] at he
  rw [H.invariant, he]
  apply (H.embed.injective.hasSum_iff (f := fun ρ => (A.matrix j).factor η ρ * A.value ρ)
    (fun ρ hn => by rw [H.outside ρ hn, zero_mul])).mp
  change HasSum (fun π => (A.matrix j).factor η (H.embed π) * A.value (H.embed π)) _
  simp only [H.factor, H.ordinary]
  refine hasSum_sum_of_ne_finset_zero fun π hπ => ?_
  rw [Finsupp.notMem_support_iff.mp hπ, zero_mul]

include H in
theorem row : (L.correspondence f).I R d φ = (A.matrix j).row A.value η :=
  H.hasSum.tsum_eq.symm

end CompoundMatch

/-- Spectral transport with the value field derived from transfer on
matched rows and nonrelevant vanishing on the remaining rows. -/
def compoundTransport (datum : D.Datum R ≃ A.Datum)
    (index : ∀ d, D.Index R d ≃ A.Φ (datum d))
    (weight : ∀ d, D.weight R d = A.weight (datum d))
    (coeff : ∀ d φ, D.coeff R d φ = A.coeff (datum d) (index d φ))
    (ha : Descent.AuxiliaryDescentStatement.{w₁,t₁})
    (h : ∀ d φ,
      Nonempty (CompoundMatch L f R d φ A (datum d) (index d φ)) ∨
      (¬ X.S.G.toMultipleGroup.IsQuasiSplit) ∧
      Nonempty (TensorLimit.{u₁,v₁,w₁,e₁,x₁,t₁,r₁,b₁,i₁,a₁,g₁,y₁,n₁,k,s,m,l,p₁} D R d φ) ∧
      ∀ ρ, (A.matrix (datum d)).factor (index d φ) ρ = 0) :
    (L.correspondence f).Transport R A.rows.data where
  datum := datum
  index := index
  weight := weight
  coeff := coeff
  value d φ := by
    rcases h d φ with hmatch | hvan
    · exact (Classical.choice hmatch).row
    · obtain ⟨hi,ht,hz⟩ := hvan
      rw [(Classical.choice ht).endoscopic_zero L f ha hi]
      change 0 = ∑' ρ, (A.matrix (datum d)).factor (index d φ) ρ * A.value ρ
      simp [hz]

end Langlands.Stabilization.Ordinary.Spectral.InvariantInduction.Site
