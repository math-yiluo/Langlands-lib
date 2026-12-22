import Langlands.Stabilization.Geometric.Descent.JordanGerms
import Langlands.Stabilization.Geometric.Descent.ComponentMeans

/-! # Transport of unipotent distributions along regular orbital germs -/

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {U : GeometricTests ζ S}
    {d : LocalDescendant q x k} (J : JordanSlice d χ ζ)
    (A : DistributionBasis χ S T) (D : DistributionBasis ζ S U) (kind : OrbitalKind)

namespace JordanSlice

/-- Germ matching after averaging a descendant test under the local components. -/
def Matches (f : T.space) (t : U.space) : Prop :=
  ∃ v : U.space, (match kind with
    | .ordinary => d.RationalMean t v
    | .stable => d.StableMean D t v) ∧ J.ambientGerm A kind f = J.descendantGerm D kind v

/-- Full unipotent distributions to be evaluated through descendant germs. -/
def coordinates (k : H.Indices S) : Set (U.space →ₗ[ℂ] ℂ) :=
  match kind with
  | .ordinary => Set.range (D.invariantUnipAt k)
  | .stable => Set.range D.stableUnip

/-- Local input on regular orbital integrals. There are matching tests in both
directions. The indicated unipotent linear forms depend only on the regular germ. -/
structure GermTransport where
  sampled : J.Sampled
  ambient : A.RegularNormalization
  descendant : D.RegularNormalization
  descend : ∀ f, ∃ t, J.Matches A D kind f t
  lift : ∀ t, ∃ f, J.Matches A D kind f t
  detects : ∀ E ∈ coordinates D kind k, LinearMap.ker (J.descendantGerm D kind) ≤ LinearMap.ker E

namespace GermTransport

variable {J A D kind} (P : J.GermTransport A D kind)

include P in
/-- Removing the averaging requirement gives a descendant test with the required germ. -/
theorem exists_test (f : T.space) : ∃ v, J.ambientGerm A kind f = J.descendantGerm D kind v := by
  obtain ⟨_, v, _, he⟩ := P.descend f
  exact ⟨v, he⟩

variable {E : U.space →ₗ[ℂ] ℂ} (hE : E ∈ coordinates D kind k)

include P hE in
theorem eq_of_germ_eq {v w : U.space} (he : J.descendantGerm D kind v = J.descendantGerm D kind w) :
    E v = E w := by
  rw [← sub_eq_zero, ← map_sub]
  exact P.detects E hE (LinearMap.mem_ker.mpr (by rw [map_sub, he, sub_self]))

/-- Evaluate the unipotent form at any test with the ambient orbital germ. -/
def transport (hE : E ∈ coordinates D kind k) : T.space →ₗ[ℂ] ℂ where
  toFun f := E (P.exists_test f).choose
  map_add' f g := by
    rw [← map_add]
    apply P.eq_of_germ_eq hE
    rw [← (P.exists_test (f + g)).choose_spec, map_add, map_add,
      ← (P.exists_test f).choose_spec, ← (P.exists_test g).choose_spec]
  map_smul' c f := by
    rw [RingHom.id_apply, ← map_smul]
    apply P.eq_of_germ_eq hE
    rw [← (P.exists_test (c • f)).choose_spec, map_smul, map_smul,
      ← (P.exists_test f).choose_spec]

theorem transport_eval {f : T.space} {v : U.space}
    (he : J.ambientGerm A kind f = J.descendantGerm D kind v) : P.transport hE f = E v :=
  P.eq_of_germ_eq hE ((P.exists_test f).choose_spec.symm.trans he)

theorem ker_le : LinearMap.ker (J.ambientGerm A kind) ≤ LinearMap.ker (P.transport hE) := by
  intro f hf
  exact (P.transport_eval hE ((LinearMap.mem_ker.mp hf).trans (map_zero _).symm)).trans (map_zero _)

theorem independent (P' : J.GermTransport A D kind) : P.transport hE = P'.transport hE := by
  ext f
  obtain ⟨v, hv⟩ := P.exists_test f
  exact (P.transport_eval hE hv).trans (P'.transport_eval hE hv).symm

section Ordinary

variable (R : J.GermTransport A D .ordinary)
    (h : ConjugationCompatible (d.testValues U) (D.invariantUnipAt k))

/-- Ambient linear form from an ordinary unipotent coordinate. -/
def ordinary (a : ↥(D.ΓunipAt k)) : T.space →ₗ[ℂ] ℂ :=
  R.transport (E := D.invariant a.val) (show D.invariant a.val ∈ Set.range (D.invariantUnipAt k)
    from ⟨a, rfl⟩)

theorem ordinary_agrees (a : ↥(D.ΓunipAt k)) :
    AgreesOn (J.Matches A D .ordinary) (R.ordinary a) (d.invariantAverage h a) := by
  rintro f t ⟨v, hv, he⟩
  unfold ordinary
  rw [R.transport_eval _ he]
  exact LocalDescendant.RationalMean.eval d h hv a

include h in
theorem ordinary_eq_iff (a b : ↥(D.ΓunipAt k)) :
    R.ordinary a = R.ordinary b ↔ a ∈ d.invariantOrbit D b := by
  have ha := R.ordinary_agrees h a
  have hb := R.ordinary_agrees h b
  rw [← d.invariantAverage_eq_iff h]
  constructor
  · intro he
    rw [he] at ha
    exact ha.unique hb R.lift
  · intro he
    rw [he] at ha
    exact ha.unique_ambient hb R.descend

include h in
theorem ordinary_ne_zero (a : ↥(D.ΓunipAt k)) : R.ordinary a ≠ 0 := by
  intro he
  apply d.invariantAverage_ne_zero h a
  ext t
  obtain ⟨f, hf⟩ := R.lift t
  rw [← R.ordinary_agrees h a f t hf, he]
  rfl

end Ordinary

section Stable

variable (R : J.GermTransport A D .stable) (h : StableCompatible d D)
    (hs : Function.Surjective d.stableProjection)

/-- Ambient linear form from a stable unipotent coordinate. -/
def stable (b : ↥D.Δunip) : T.space →ₗ[ℂ] ℂ :=
  R.transport (E := D.endoscopic b.val) (show D.endoscopic b.val ∈ Set.range D.stableUnip
    from ⟨b, rfl⟩)

theorem stable_ker (b : ↥D.Δunip) : A.stablyNull ≤ LinearMap.ker (R.stable b) :=
  (J.ambient_stablyNull_le_ker R.ambient).trans (R.ker_le _)

theorem stable_agrees (b : ↥D.Δunip) :
    AgreesOn (J.Matches A D .stable) (R.stable b) (h.localAverage hs b) := by
  rintro f t ⟨v, hv, he⟩
  unfold stable
  rw [R.transport_eval _ he]
  exact h.stableMean_eval hs hv b

theorem stable_eq_iff (a b : ↥D.Δunip) :
    R.stable a = R.stable b ↔ a ∈ h.localOrbit hs b := by
  have ha := R.stable_agrees h hs a
  have hb := R.stable_agrees h hs b
  rw [← h.localAverage_eq_iff hs]
  constructor
  · intro he
    rw [he] at ha
    exact ha.unique hb R.lift
  · intro he
    rw [he] at ha
    exact ha.unique_ambient hb R.descend

include h hs in
theorem stable_ne_zero (a : ↥D.Δunip) : R.stable a ≠ 0 := by
  intro he
  apply h.localAverage_ne_zero hs a
  ext t
  obtain ⟨f, hf⟩ := R.lift t
  rw [← R.stable_agrees h hs a f t hf, he]
  rfl

end Stable
end GermTransport
end JordanSlice
end Langlands.Stabilization.Geometric.Descent
