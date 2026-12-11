import Langlands.GroupScheme.Descent.EtaleReflection
import Langlands.GroupScheme.LocalGroupIsoBaseChangeRecovery
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Torus.MultiplicativeTypeCharacterizationProof
import Langlands.Shimura.Unitary.KottwitzRegularCentralizerSign

/-! # The finite-place sign of a commutative centralizer -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.GroupScheme.AutomorphicAction

variable {S : Scheme.{u}} {G A H : GroupScheme S}
variable {q : G ⟶ A} (a : AutomorphicAction A G)

private theorem act_eq_self_of_commutative [IsCommMonObj G.X]
    (hq : RelativeRoot.IsFppfQuotient (center G) q)
    (ha : a.restrict q = conjugation (𝟙 G))
    {T : Over S} (x : T ⟶ A.X) (g : T ⟶ G.X) : a.act x g = g := by
  let : Flat q.hom.hom.left := hq.1
  let : Surjective q.hom.hom.left := hq.2.1
  let : LocallyOfFinitePresentation q.hom.hom.left := hq.2.2.1
  apply hom_ext_of_fppf_quotient_lift q x
  intro V b y hy
  rw [a.naturality, hy, centralQuotient_act_lift q a ha, mul_comm y, mul_inv_cancel_right]

/-- An étale inner form of a commutative group is isomorphic to that group when
the action comes from its quotient by the full centre. -/
theorem nonempty_iso_of_commutative [IsCommMonObj G.X]
    (hq : RelativeRoot.IsFppfQuotient (center G) q)
    (ha : a.restrict q = conjugation (𝟙 G)) (inner : a.IsEtaleInnerForm H) :
    Nonempty (G ≅ H) := by
  obtain ⟨U, hUe, hUs, e, he⟩ := inner
  let : Etale U.hom := hUe
  let : Surjective U.hom := hUs
  refine ⟨e.descendFppf ?_⟩
  intro T b c g
  change e.toFun b g = e.toFun c g
  obtain ⟨x, hx⟩ := he b c
  have h := hx (𝟙 T) g
  simpa only [Category.id_comp, act_eq_self_of_commutative a hq ha] using h

/-- An étale local isomorphism to a commutative group implies commutativity of
the source of an inner form. -/
theorem isCommMonObj_of_commutative_innerForm [IsCommMonObj H.X]
    (inner : a.IsEtaleInnerForm H) : IsCommMonObj G.X := by
  obtain ⟨U, hUe, hUs, e, _⟩ := inner
  let : Etale U.hom := hUe
  let : Surjective U.hom := hUs
  let : IsCommMonObj ((GroupScheme.baseChange U.hom).obj H).X :=
    Functor.isCommMonObj_obj (F := Over.pullback U.hom) (M := H.X)
  exact isCommMonObj_of_baseChange_of_etale U.hom G
    (MultiplicativeTypeCharacterization.isCommMonObj_of_iso e.toBaseChangeIso)

end Langlands.GroupScheme.AutomorphicAction

namespace Langlands.Shimura.KottwitzLocal

open Langlands.GroupScheme KottwitzUnramified KottwitzDual
open PEL.KottwitzPointCount

/-- The first clause of `CommutativeCentralizerSignStatement`, at the base field
of the unramified test datum. -/
abbrev CommutativeLocalCentralizerSignStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : QuasiSplitCentralizer p) [IsCommMonObj Q.group.X]
    (I : GroupScheme (Spec (CommRingCat.of (BaseField p))))
    (inner : Q.action.IsEtaleInnerForm I),
    centralizerSign Q I inner = 1

theorem commutativeLocalCentralizerSign : CommutativeLocalCentralizerSignStatement := by
  intro p hp Q hcomm I inner
  obtain ⟨e⟩ := Q.action.nonempty_iso_of_commutative Q.quotient_spec Q.action_spec inner
  simp [centralizerSign, splitRank_eq_of_iso e]

/-- The local sign is also one when the centralizer on the inner-form side is
known to be commutative. -/
theorem centralizerSign_eq_one_of_commutative_innerForm {p : ℕ} [Fact p.Prime]
    (Q : QuasiSplitCentralizer p) (I : GroupScheme (Spec (CommRingCat.of (BaseField p))))
    [IsCommMonObj I.X] (inner : Q.action.IsEtaleInnerForm I) :
    centralizerSign Q I inner = 1 := by
  let : IsCommMonObj Q.group.X := Q.action.isCommMonObj_of_commutative_innerForm inner
  exact commutativeLocalCentralizerSign p Q I inner

/-- The analogous split-rank sign at a finite place is one for a commutative
centralizer. -/
theorem _root_.Langlands.Shimura.PEL.KottwitzPointCount.FiniteCentralizerSignData.sign_eq_one_of_commutative
    {k : Type} [Field k] {I : GroupScheme (Spec (CommRingCat.of k))}
    [IsCommMonObj I.X] (Q : FiniteCentralizerSignData I) : Q.sign = 1 := by
  let : IsCommMonObj Q.group.X := Q.action.isCommMonObj_of_commutative_innerForm Q.inner
  obtain ⟨e⟩ := Q.action.nonempty_iso_of_commutative Q.quotient_spec Q.action_spec Q.inner
  simp [FiniteCentralizerSignData.sign, splitRank_eq_of_iso e]

end Langlands.Shimura.KottwitzLocal
