import Langlands.Endoscopy.Classification.CompactDetection
import Langlands.Endoscopy.Classification.ComponentInduction

/-! # Triviality of the component kernel from compact open tests -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet HarmonicAnalysis
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u v w i g r o a

/-- A test with mass one supported on the given compact open subgroup. -/
def LocalGroup.indicator (L : LocalGroup.{g}) (U : OpenSubgroup L.X)
    (hU : IsCompact (U : Set L.X)) : SchwartzBruhat L.X :=
  Hecke.HeckeAlgebra.toTestFunction L.haar (Hecke.HeckeAlgebra.normalizedIndicator L.haar U hU)

theorem LocalGroup.indicator_zero (L : LocalGroup.{g}) (U : OpenSubgroup L.X)
    (hU : IsCompact (U : Set L.X)) (hi : U ≤ L.identity) (y : L.X) (hy : y ∉ L.identity) :
    L.indicator U hU y = 0 := by
  change Hecke.HeckeAlgebra.normalizedIndicator L.haar U hU y = 0
  rw [Hecke.HeckeAlgebra.normalizedIndicator_apply,
    Set.indicator_of_notMem (show y ∉ (U : Set L.X) from fun h => hy (hi h)), mul_zero]

namespace PacketTable.Transfers.Operators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x}

/-- Normalization, composition and the action of residual components before descent. -/
structure ActionLaws (R : D.Operators) (p : B.Presentation x) : Prop where
  unit : ∀ c, R.NormalizedUnit p c
  translates : ∀ c, ∃ T : R.Translates p c, T.Natural ∧ T.Composes
  extension : ∀ c, R.ExtensionMultiplicative p c
  residual : ∀ (j : (B.packet p.residual).Occ) s v,
    R.pairedOp p ((B.packet p.residual).toSupport j)
      (p.residualGen (Multiplicative.ofAdd ((B.P p.residual).family.centralRelations.mkQ s))) v =
      B.sign p.residual j s • v

/-- The tests only compare kernel words to words representing the unit. -/
def KernelTraces (R : D.Operators) (p : B.Presentation x) : Prop :=
  ∀ (U : OpenSubgroup (B.group x).X) (hU : IsCompact (U : Set (B.group x).X)),
    U ≤ (B.group x).identity → ∀ z z' : p.Word,
    p.componentHom (p.word z) = 1 → p.word z' = 1 →
    R.value p z ((B.group x).indicator U hU) = R.value p z' ((B.group x).indicator U hU)

theorem value_eq_of_word (R : D.Operators) (p : B.Presentation x) {z z' : p.Word}
    (he : p.word z = p.word z') (f : B.S.Test (B.P x).group) : R.value p z f = R.value p z' f := by
  unfold value
  simp_rw [selfMap_eq_pairedOp, he]

namespace ActionLaws
variable (d : R.ActionLaws p)

/-- Restriction of the paired operators to the finite kernel of the component map. -/
def kernelAction (d : R.ActionLaws p) (c : p.Class) :
    Representation ℂ p.componentHom.ker (R.Space p c) :=
  (action (d.unit c) (d.translates c).choose_spec.1 (d.translates c).choose_spec.2
    (d.extension c)).comp p.componentHom.ker.subtype

theorem commutes (c : p.Class) (h : p.componentHom.ker) (y : (B.group x).X) (v : R.Space p c) :
    R.ind p c y (d.kernelAction c h v) = d.kernelAction c h (R.ind p c y v) := by
  let T := (ParabolicModel.inflate
    (R.extension p h.val.2 (Multiplicative.toAdd h.val.1) c).toIntertwiningMap).comp
    (R.normalized p h.val.2 c)
  exact (LinearMap.congr_fun (T.isIntertwining' y) v).symm

theorem trace_word (h : p.componentHom.ker) (z : p.Word) (hz : p.word z = h.val)
    (f : B.S.Test (B.P x).group) : R.value p z f =
      (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ *
        ∑ j : (B.packet p.residual).Occ,
          let c := (B.packet p.residual).toSupport j
          BaseChange.twistedDistribution (B.group x).haar (R.ind p c) (R.adm p c)
            (d.kernelAction c h) f := by
  unfold value
  simp_rw [selfMap_eq_pairedOp, hz]
  rfl

/-- Cancellation of the component index and finite averaging are performed on the
sum over occurrences. The conclusion holds on every inducing class. -/
theorem kernel (d : R.ActionLaws p) (ht : R.KernelTraces p) (c : p.Class) (n : p.Normalizer)
    (hn : p.componentHom n = 1) : R.pairedOp p c n = 1 := by
  let q := (B.packet p.residual).toSupport
  have nz : (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ ≠ 0 := by
    cases B.C.kind (B.P x).group <;> norm_num [ECR.Kind.index]
  have detect := CompactDetection.trivial_of_indicators (B.group x).haar (B.group x).identity
    (V := fun j => R.Space p (q j)) (fun j => R.ind p (q j)) (fun j => R.adm p (q j))
    (fun j => d.kernelAction (q j)) (fun j => d.commutes (q j))
  have he : ∀ j h, d.kernelAction (q j) h = 1 := by
    apply detect
    intro U hU hi h
    obtain ⟨z, hz⟩ := p.word_surjective h.val
    obtain ⟨z', hz'⟩ := p.word_surjective 1
    have eq := ht U hU hi z z' (by rw [hz]; exact h.property) hz'
    rw [d.trace_word h z hz, d.trace_word 1 z' hz'] at eq
    exact mul_left_cancel₀ nz eq
  obtain ⟨j,hj⟩ := c.property
  have e : q j = c := Subtype.ext hj
  rw [← e]
  exact he j ⟨n, hn⟩

theorem descent (d : R.ActionLaws p) (ht : R.KernelTraces p) : R.Descent p :=
  ⟨d.unit,d.translates,d.extension,d.kernel ht,d.residual⟩

end ActionLaws
end PacketTable.Transfers.Operators
end Langlands.Endoscopy.Classification
