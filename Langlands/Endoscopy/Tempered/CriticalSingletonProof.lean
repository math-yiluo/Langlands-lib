import Langlands.Endoscopy.Tempered.CriticalSingletonStatement

/-! # Recovering both singleton projections -/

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

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe U₁ V₁ t l z y M d₁ a₁ b₁ c₁ y₁ n₁ g₁

set_option maxHeartbeats 6000000 in
theorem criticalSingleton :
    CriticalSingletonStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      U₁,V₁,t,l,z,y,M,d₁,a₁,b₁,c₁,y₁,n₁,g₁} := by
  intro L double labels doubled hs ha σ P E assembled deg pres cases₀ Z Idx H D C' V₀ _ _ N a₀ J e
    R₀ _ ξ A φ
  obtain ⟨_, T, places, j, hj, tested⟩ := L.realization L.kernel L.blocks L.forms L.image L.signs
    L.finite L.infinite L.tests hs ha σ E deg J e ξ A
  refine ⟨T, j, hj, ?_⟩
  intro j' same hv D₀ ψ q
  obtain ⟨generic, split, _⟩ := places j'
  obtain ⟨test, kernel⟩ := tested j' same hv
  refine ⟨test, split, ?_⟩
  intro sources ρ α hρ hα
  obtain ⟨R, src⟩ := sources ρ α hρ hα
  refine ⟨R, ?_⟩
  intro X C bar adj roots terms sep products
  obtain ⟨main, companion⟩ := src X C bar adj roots terms sep products
  have compare : ∀ (e v : J.simple)
    {R : Type V₁} [Group R] {Rv : Type V₁} [Group Rv]
    {ψ : ParameterImage (datumLGroup (J.datum e.val)) R}
    {ψv : ParameterImage (datumLGroup (J.datum v.val)) Rv} {p pv : FinitePlace E.setting.K} {q : Place E.setting.K}
    (X : ComponentForms ψ (H.Y e.val).D (J.σ e.val) p)
    (Xv : ComponentForms ψv (H.Y v.val).D (J.σ v.val) pv)
    (Q : CriticalPlace.{U₁,V₁,t,l,z,y} X q)
    {J₀ : Type I} [Fintype J₀] (S : Signs J₀) (d : Determinants S ψ) (i : J₀),
    (∀ j, j = i) → S.Pattern .regular → (S.special = true → Even (S.dim i)) →
    PlaneBlocks S ψ → Rotations d → Q.KernelCondition d → Q.Realizes →
    ψ.Generic → ψv.Generic → (E.L.series = .mok → S.special = false) →
    SingletonSources.{B,U₁,V₁,t,l,z,y,M,d₁,a₁,b₁,c₁,y₁,n₁,g₁}
      hs ha σ J φ e v X Xv Q (E.L.series = .mok) →
    DoubleAt.{t,l,z,M} (X.terms hs ha) (Xv.terms hs ha) (E.L.series = .mok) := by
    intro a b Ra _ Rb _ ψa ψb pa pb qa Xa Xb Q J₀ _ S d i all pattern even geom rot ker real
      genA genB unit input
    obtain ⟨spectrum, relative, Ac, Av, simple, simpleV, inner, innerV, ⟨block⟩, conn, M₀, distinct,
      bal, comp, compV, away, res, U₀, cov, half, adm, sym, lift, liftV, bounds, trivialX, covers,
      inducing, U, Bv, reductive, preserves, levi, twisted, factors⟩ := input
    have pairs := double L.hecke L.probes L.cofinal L.rows L.place L.critical L.two L.packet
      L.components L.signs L.torus L.barred L.coeff L.ker L.kappa L.plane L.blocks L.rank labels
      L.mok L.balance L.elliptic doubled hs ha σ J φ a b Ac Av Xa Xb Q S d i all pattern even geom
      rot ker real spectrum relative genA genB simple simpleV inner innerV block conn M₀ distinct
      bal comp compV away res U₀ cov adm sym lift liftV bounds trivialX covers inducing U Bv
      reductive preserves levi twisted factors
    exact ⟨pairs.1, fun h => pairs.2 ⟨unit h, half h⟩⟩
  rcases cases₀ with ⟨reg, card⟩ | single
  · obtain ⟨Q, op, endo, localEq, ⟨coords⟩, v, Rv, gv, ψv, pv, Xv, genV, input⟩ := main reg
    have realizes : Q.Realizes := by
      intro x
      obtain ⟨oh, oa, eh, ea⟩ := sep x
      exact ⟨op.symm ▸ oh, op.symm ▸ oa, endo.symm ▸ eh, endo.symm ▸ ea, localEq x⟩
    obtain ⟨i, all⟩ := Fintype.card_eq_one_iff.mp card
    have pattern := E.pattern
    rw [reg] at pattern
    have even : E.L.signs.special = true → Even (E.L.signs.dim i) := by
      intro hs₀
      obtain ⟨k, hk⟩ := pattern.1
      rw [all k] at hk
      obtain ⟨_, _, _, _, _, _, mem, _⟩ :=
        L.row P pres E.L E.row E.A E.regime E.pattern E.plus E.reflects
      rw [reg] at mem
      obtain ⟨t, _, reflect⟩ := mem
      have eq := t.property.2 hs₀
      change ∑ k, t.val k * (E.L.signs.dim k : ZMod 2) = 0 at eq
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun k _ ne => (ne (all k)).elim),
        reflect i hk, one_mul] at eq
      exact ZMod.natCast_eq_zero_iff_even.mp eq
    obtain ⟨_, ⟨rot⟩⟩ := T.regular reg
    have pair := compare e v X Xv Q E.L.signs T.det i all pattern even (A.regular reg) rot
      (kernel Q coords) realizes generic genV
      (fun h => by simp [WeakGlobalization.LocalData.signs, h]) input
    have small : ¬ 2 ≤ Fintype.card E.index := by omega
    have noDouble : E.regime ≠ .symplecticDouble := fun h => by cases reg.symm.trans h
    have noTriple : E.regime ≠ .orthogonalTriple := fun h => by cases reg.symm.trans h
    constructor
    · intro _
      obtain ⟨p, eq, _⟩ := pair.1
      refine ⟨fun _ h => (small h).elim, fun _ _ => ⟨p, eq⟩, fun h => (noDouble h).elim, ?_⟩
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact (noDouble h).elim
      · exact (noTriple h).elim
    · intro mok
      obtain ⟨_, ⟨locV⟩, pairs⟩ := pair.2 mok
      refine ⟨?_, ?_, fun h => (noDouble h).elim, fun h => (noDouble h).elim,
        fun h => (noTriple h).elim⟩
      · intro _ _ r hr _ _ _ le
        exact (small (hr.symm ▸ le)).elim
      · intro _ _ _ _ _ _ loc _
        obtain ⟨p, eq, _⟩ := pairs loc locV
        exact ⟨p, eq⟩
  · obtain ⟨a, Ra, ga, ψa, pa, Xa, qa, Q, J₀, fin, S, d, i, all, pattern, even, ⟨geom⟩, ⟨rot⟩,
      ker, real, gen, unit, input⟩ := companion single
    have pair := compare a e Xa X Q S d i all pattern even geom rot ker real gen generic unit input
    have small : ¬ 2 ≤ Fintype.card E.index := by rw [single.2]; decide
    have noReg : E.regime ≠ .regular := fun h => by cases single.1.symm.trans h
    have noTriple : E.regime ≠ .orthogonalTriple := fun h => by cases single.1.symm.trans h
    constructor
    · intro _
      obtain ⟨p, _, eq⟩ := pair.1
      refine ⟨fun h => (noReg h).elim, fun h => (noReg h).elim, fun _ _ => ⟨p, eq⟩, ?_⟩
      rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact (small h).elim
      · exact (noTriple h).elim
    · intro mok
      obtain ⟨⟨loc⟩, _, pairs⟩ := pair.2 mok
      refine ⟨fun h => (noReg h).elim, fun h => (noReg h).elim, ?_, ?_, fun h => (noTriple h).elim⟩
      · intro _ _ _ _ locV _
        obtain ⟨p, _, eq⟩ := pairs loc locV
        exact ⟨p, eq⟩
      · intro _ r hr le
        exact (small (hr.symm ▸ le)).elim

end Langlands.Endoscopy.Tempered
