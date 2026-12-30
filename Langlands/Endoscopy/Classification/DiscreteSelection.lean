import Langlands.Endoscopy.Classification.DiscreteLocalization
import Langlands.Endoscopy.Classification.SampleEvaluation
import Langlands.Endoscopy.Classification.DiscreteCharacter

/-! # Discrete packet extraction from a comparison on global product tests -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.DiscreteSamples
open Langlands.Global GlobalPacket Parameter.GlobalGL Parameter.LocalKind Provisional
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v w i g r o a b c d e j h l t p h' l' t' p' g' r' m n

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    (C : D.DiscreteSamples.{u,v,w,i,g,r,o,a,b,c,d} x)

/-- Global hypothesis for one Fourier label. The distinguished trace is
specified by GL sums above unshifted representatives. The other two groups
of places have their own variable tests and packet expansions. -/
structure ProductComparison (χ : AddChar (B.P x).family.Full ℂ) where
  E : Type e
  [field : Field E]
  [number : NumberField E]
  [compact : CompactSpace (AdeleQuotient E)]
  aut : E ≃+* E
  involutive : Function.Involutive aut
  classicalGroup : x.G.kind ≠ .unitary → aut = RingEquiv.refl E
  unitary : x.G.kind = .unitary → aut ≠ RingEquiv.refl E
  s : Blocks aut
  deg : Parameter.GlobalGL.degree s.sum = x.G.degree
  comp : Components (fixedData aut) nonarchimedean x.G.Weil
  matched : B.PlaceMatch x s comp
  factors : PairFactors s
  signs : factors.Signs
  U : AuxiliaryFamily.{h,l,t,p,i} (B.P x).family.Full
  S : SupplementaryFamily.{h',l',t',p',_} s.family.Full
  prescribed : ∀ y, S.character y = signs.epsilon (-y) * χ (-matched.localization.full y)
  J : Type j
  [finite : Fintype J]
  A : J → S.Tuple
  rows : SpectralRows (B.S.Irr (B.P x).group) U.Tuple J
  flip : x.G.kind = .evenO → (∀ k : s.Index, Even k.val.degree) →
    ∃ (L : LocalGroup.{g'}) (T : L.Reflection) (π : L.Irr.{g',r'}),
      L.identity.toSubgroup.index = 2 ∧ Nonempty ((S.retain A rows).Reflected T π)
  gl : s.family.Full → B.S.Test (B.P x).group → ℂ
  evaluates : ∀ y f, C.Evaluates (matched.localization.full y) f (gl y f)
  global : letI := Fintype.ofFinite s.family.Full
           let z := s.family.centralRelations.mkQ (Late.arthurVector s)
           ∀ f t w,
             (Late.orbitCount s x.G.kind : ℂ) * ∑ y, signs.epsilon (z + y) *
               (gl y f * U.value (matched.localization.full (z + y)) t) * S.value (z + y) w =
             (Fintype.card s.family.Full : ℂ) * ∑ k, (rows.weight k : ℂ) *
               B.S.theta (B.P x).group (rows.localLabel k) f * U.trace (rows.aux k) t * S.trace (A k) w

attribute [instance] ProductComparison.field ProductComparison.number ProductComparison.compact
  ProductComparison.finite

variable (Z : ZeroTraceRows.{u,v,w,i,g,r,o,a,m,n} (C.cuts 0)) (hk : D.PrincipalKernel x)
    (lower : ∀ y : Key K, y.G.degree < x.G.degree → D.ECR1 y)

/-- Specialize the supplementary places before selecting the auxiliary tuple. -/
def select {χ : AddChar (B.P x).family.Full ℂ} (P : C.ProductComparison χ) :
    C.provisional.AuxiliaryComparison χ := by
  letI := Fintype.ofFinite P.s.family.Full
  let L := P.matched.discreteLocalization P.signs χ
  have horbit := (P.S.retain P.A P.rows).orbit_admissible P.classicalGroup P.deg P.flip
  have hc : P.S.character = L.supplement := by
    ext y
    exact (P.prescribed y).trans (L.prescribe y).symm
  refine L.select P.U P.S P.A P.rows horbit hc
    (fun y f t => P.gl y f * P.U.value (L.loc (L.shift + y)) t) ?_ P.global
  intro y f t
  apply congrArg (· * P.U.value (L.loc (L.shift + y)) t)
  have h := (C.evaluates_iff Z hk lower _ _ _).mp (P.evaluates y f)
  refine h.trans ?_
  rw [map_add, add_comm (L.loc L.shift)]
  exact congrArg (fun z => C.provisional.value (L.loc y + z) f) P.matched.full_arthur.symm

/-- The occurrence construction uses one comparison for each character and
only strictly smaller degrees in evaluating the GL sums. -/
def fromProducts (P : ∀ χ, C.ProductComparison χ) : C.provisional.Isolation :=
  C.isolated fun χ => C.select Z hk lower (P χ)

theorem first_fromProducts (P : ∀ χ, C.ProductComparison χ) :
    ECR.ECR1Statement (C.fromProducts Z hk lower P).packet (D.L x) :=
  C.first _

end Langlands.Endoscopy.Classification.PacketTable.Transfers.DiscreteSamples
