import Langlands.Endoscopy.ECR.JordanRestriction
import Langlands.Endoscopy.Packet.JordanDerivative

/-! # The packet sign equation by single derivatives and pair removal -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Langlands.Endoscopy.Parameter Packet Packet.JordanOrder
open Langlands.LocalFactor CommonClosure
open scoped Classical
universe u v w i l g r o
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    {C : Catalog.{u,v,w}} {s : QuadraticWeilLift F E}
    {R : WeilCatalog C s} {S : Spectrum.{u,v,w,g,r} C}

/-- Evaluate a representation rank function at the old packet label. -/
def SignOccurrence.repRank (X : SignOccurrence R S) (r : ∀ G, S.Irr G → ℕ) :=
  r X.param.group (X.old.label X.index)

/-- Closure and rank hypotheses on the family of old packet members used in
sign induction. The intended rank is the dimension of the split center of a
minimal Jacquet Levi on the connected group. -/
structure DerivativeFamily (R : WeilCatalog C s) (S : Spectrum.{u,v,w,g,r} C) where
  allows : SignOccurrence.{u,v,w,i,l,g,r,o} R S → Prop
  rank : ∀ G, S.Irr G → ℕ
  compatible : ∀ X, allows X → X.Compatible
  sign : ∀ X, allows X → X.data.sign = (-1 : ℂ) ^ X.repRank rank
  paired : ∀ X, allows X → X.param.bad ≠ 0 →
    ∃ Y, allows Y ∧ X.Retains Y Finset.univ X.length ∧
      X.repRank rank = (X.param.bad.bind R.classes).card + Y.repRank rank
  repeated : ∀ X, allows X → X.param.bad = 0 → ∀ j k, j ≠ k → X.param.block j = X.param.block k →
    ∃ Y, allows Y ∧ X.Retains Y ((Finset.univ.erase j).erase k) X.length ∧
      X.repRank rank = X.length j + Y.repRank rank
  lower : ∀ X, allows X → X.Discrete → ∀ j, CanLower X.length X.base X.value j →
    ∃ Y, allows Y ∧ X.Retains Y Finset.univ (X.lower j) ∧ X.repRank rank = 1 + Y.repRank rank
  remove : ∀ X, allows X → X.Discrete → ∀ j, X.length j = 2 → X.value j = 1 →
    ∃ Y, allows Y ∧ X.Retains Y (Finset.univ.erase j) X.length ∧ X.repRank rank = 1 + Y.repRank rank
  terminal : ∀ X, allows X → X.Discrete → Reduced X.length X.base X.value → X.repRank rank = 0

namespace DerivativeFamily
variable (H : DerivativeFamily R S) {X Y : SignOccurrence R S}

theorem ratio (hx : H.allows X) (hy : H.allows Y) {n : ℕ}
    (h : X.repRank H.rank = n + Y.repRank H.rank) :
    X.data.sign = (-1 : ℂ) ^ n * Y.data.sign := by
  rw [H.sign X hx, H.sign Y hy, h, pow_add]

theorem reduce (hx : H.allows X) (hnt : ¬X.Terminal) :
    ∃ Y, H.allows Y ∧ X.data.Step Y.data := by
  have hc := H.compatible X hx
  by_cases hb : X.param.bad = 0
  · by_cases hd : Distinct X.length X.base
    · have hd' : X.Discrete := ⟨hb, hd⟩
      rcases derivative_or_reduced (a := X.length) (ρ := X.base) X.value_sq with
        ⟨j,hj⟩ | ⟨j,hl,hv⟩ | hr
      · obtain ⟨Y,hy,he,h⟩ := H.lower X hx hd' j hj
        exact ⟨Y,hy,he.shorten hb hj.1 (H.ratio hx hy h)⟩
      · obtain ⟨Y,hy,he,h⟩ := H.remove X hx hd' j hl hv
        refine ⟨Y,hy,he.one hb (by rw [hl]; decide) hv ?_⟩
        rw [hl]
        exact H.ratio hx hy h
      · exfalso
        apply hnt
        refine ⟨hb,?_,fun b _ => hr.chains hd X.length_pos hc.parity X.value_sq b⟩
        change X.data.sign = 1
        rw [H.sign X hx, H.terminal X hx hd' hr, pow_zero]
    · unfold Distinct at hd
      push Not at hd
      obtain ⟨j,k,he,hl,hne⟩ := hd
      obtain ⟨Y,hy,hr,h⟩ := H.repeated X hx hb j k hne (hc.2 j k he hl)
      refine ⟨Y,hy,hr.two hb hc hne he (hc.value_eq he hl) ?_⟩
      rw [show (X.length j + X.length k) / 2 = X.length j by omega]
      exact H.ratio hx hy h
  · obtain ⟨Y,hy,hr,h⟩ := H.paired X hx hb
    exact ⟨Y,hy,hr.paired hb (H.ratio hx hy h)⟩

/-- Distinguished-element identity from the rank and packet closure hypotheses. -/
theorem star (hx : H.allows X) :
    X.old.pairing X.index (X.param.family.centralRelations.mkQ X.param.sArthur) =
      R.sign X.param.blocks * X.sign (X.old.label X.index) :=
  X.star_of_reductions H.allows (fun _ => H.reduce) hx

end DerivativeFamily

/-- Build the packet input for the co-tempered calculation using the derivative
family for the pairing equation. The virtual character identity remains an input. -/
def WeilAubert.ofDerivatives {P : Parameter.{u,v,w,i} C} (H : DerivativeFamily R S)
    (blocks : WeilDecomposition R P) (old : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P)
    (dual : S.Irr P.group → S.Irr P.group) (sign : S.Irr P.group → ℂ)
    (mem : ∀ z, H.allows ⟨P,blocks,old,z,sign⟩)
    (virtual : A P.I → S.Irr P.group → S.Test P.group → ℂ)
    (character : ∀ x j f, S.Support P x f →
      virtual x (old.label j) f = sign (old.label j) * S.theta P.group (dual (old.label j)) f) :
    WeilAubert R S P where
  blocks := blocks
  old := old
  dual := dual
  sign := sign
  pairing j := H.star (mem j)
  virtual := virtual
  character := character

end Langlands.Endoscopy.ECR
