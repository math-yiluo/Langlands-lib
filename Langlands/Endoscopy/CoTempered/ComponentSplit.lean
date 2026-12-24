import Langlands.Representation.Induction.SplitStagesCoefficientTransport
import Langlands.Representation.Aubert.General.RestrictedLeviTopology
import Langlands.Representation.Aubert.General.CorrectedOrbitJacquet

/-! # Periodic transport on the compact model of an orbit -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.Support
open Induction Aubert.General QuotientIntegration MeasureTheory MeasureTheory.Measure
open Jacquet.Localization (IsLimitOfCompactSubgroups)
universe g l v

/-- A split projection with its intermediate subgroup and orbit stabilizer. -/
structure SplitOrbit (G : Type g) [Group G] [TopologicalSpace G]
    (L : Type l) [Group L] [TopologicalSpace L] where
  r : G →* L
  s : L →* G
  rs : ∀ x, r (s x) = x
  hr : Continuous r
  hs : Continuous s
  P : Subgroup G
  H : Subgroup G
  hker : r.ker ≤ P
  hHP : H ≤ P
  hP : IsClosed (P : Set G)
  hH : IsClosed (H : Set G)
  hsH : ∀ x : P.comap s, s x.val ∈ H

namespace SplitOrbit
variable {G : Type g} [Group G] [TopologicalSpace G]
    {L : Type l} [Group L] [TopologicalSpace L] (d : SplitOrbit G L)

abbrev J := d.P.comap d.s
abbrev projection := splitStagesRetraction d.r d.s d.rs d.P d.hker
abbrev N := d.projection.ker
abbrev I := (d.H.subgroupOf d.P).comap d.N.subtype
abbrev onIntersection : d.I →* d.H :=
  (Subgroup.subgroupOfEquivOfLe d.hHP).toMonoidHom.comp
    (d.N.subtype.subgroupComap (d.H.subgroupOf d.P))

/-- Simultaneous automorphisms compatible with the whole split diagram. -/
structure Symmetry where
  α : G ≃ₜ* G
  β : L ≃ₜ* L
  hP : ∀ x, α x ∈ d.P ↔ x ∈ d.P
  hH : ∀ x, α x ∈ d.H ↔ x ∈ d.H
  hr : ∀ x, d.r (α x) = β (d.r x)
  hs : ∀ x, d.s (β x) = α (d.s x)

variable {V : Type v} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ d.H V)

abbrev fibre := Representation.Coinvariants (σ.comp d.onIntersection)

variable (a : d.Symmetry) (T : σ.IntertwiningMap (automorphismInducing d.H a.α a.hH σ))

/-- The action on the inducing coinvariants, expressed by its effect on classes. -/
def value : Module.End ℂ (d.fibre σ) :=
  transportCoefficientCoinvariants d.I
    (splitStagesKernelAutomorphism d.r d.s d.rs d.P d.hker a.α a.β a.hP a.hr)
    (splitStagesKernelAutomorphism_mem_iff d.r d.s d.rs d.P d.H d.hker a.α a.β a.hP a.hH a.hr)
    (splitStagesKernelCoefficientIntertwiner d.r d.s d.rs d.P d.H d.hker d.hHP
      a.α a.β a.hP a.hH a.hr T)

theorem value_mk (v : V) : d.value σ a T (Representation.Coinvariants.mk _ v) =
    Representation.Coinvariants.mk (σ.comp d.onIntersection) (T v) := rfl

variable [NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G]
    [IsTopologicalGroup L] [T2Space L]

omit [NonarchimedeanGroup G] [T2Space G] [IsTopologicalGroup L] in
private theorem locallyCompact : LocallyCompactSpace d.N := by
  let : LocallyCompactSpace d.P := d.hP.locallyCompactSpace
  have h : IsClosed (d.N : Set d.P) := isClosed_singleton.preimage
    (continuous_splitStagesRetraction d.r d.s d.rs d.P d.hker d.hr)
  exact h.locallyCompactSpace

local instance bN : MeasurableSpace d.N := borel d.N
local instance borelN : BorelSpace d.N := ⟨rfl⟩
local instance bI : MeasurableSpace d.I := borel d.I
local instance borelI : BorelSpace d.I := ⟨rfl⟩

/-- Character from the relative Haar factor for the projection fibres. -/
def character : d.J →* ℂˣ := by
  letI := d.locallyCompact
  exact Jacquet.complexCharacter (splitKernelHaarRatio d.projection (d.s.subgroupComap d.P)
    (d.H.subgroupOf d.P) d.hsH (d.hH.preimage (continuous_subtype_val : Continuous d.P.subtype)))

/-- The coefficient on the Levi intersection including the relative Haar character. -/
def coefficient : Representation ℂ d.J (d.fibre σ) :=
  twist d.character (splitKernelCoefficientAction d.projection (d.s.subgroupComap d.P)
    (d.H.subgroupOf d.P) d.hsH (σ.comp (Subgroup.subgroupOfEquivOfLe d.hHP).toMonoidHom))

omit [T2Space G] [IsTopologicalGroup L] in
theorem coefficient_mk (x : d.J) (v : V) :
    d.coefficient σ x (Representation.Coinvariants.mk _ v) =
      (d.character x : ℂ) • Representation.Coinvariants.mk (σ.comp d.onIntersection)
        (σ ⟨d.s x.val, d.hsH x⟩ v) := rfl

set_option maxHeartbeats 1000000 in
/-- Compact comparison with simultaneous periodic transport. Both Haar measures
and the compatible quotient measure are supplied by compact containment. -/
theorem comparison (hσ : IsSmooth σ) (hU : IsLimitOfCompactSubgroups d.r.ker)
    {m : ℕ} (hm : m ≠ 0) (hp : ∀ x, (⇑a.α)^[m] x = x) :
    ∃ E : Representation.Equiv (((compactInduced d.H σ).toCoinvariants d.r.ker).comp d.s)
        (compactInduced d.J (d.coefficient σ)),
    ∀ f f' : CompactFunctions d.H σ,
      (∀ x, eval d.H σ f'.val (a.α x) = T (eval d.H σ f.val x)) →
      ∀ l, eval d.J _ (E (Representation.Coinvariants.mk _ f')).val (a.β l) =
        d.value σ a T (eval d.J _ (E (Representation.Coinvariants.mk _ f)).val l) := by
  let := d.locallyCompact
  have hc : IsClosed (d.I : Set d.N) :=
    d.hH.preimage (continuous_subtype_val.comp continuous_subtype_val)
  let : LocallyCompactSpace d.I := hc.locallyCompactSpace
  have hN : IsLimitOfCompactSubgroups d.N := by
    unfold N projection
    rw [splitStagesRetraction_ker]
    exact isLimitOfCompactSubgroups_subgroupOf d.r.ker d.P d.hP hU
  have cover := CorrectedFiltration.exists_compactOpen_mem_of_isLimitOfCompactSubgroups d.N hN
  let : IsMulRightInvariant (haar : Measure d.N) :=
    (Haar.compactOpenCoverUnimodularity cover).1 haar
  let : IsMulRightInvariant (haar : Measure d.I) :=
    (Haar.compactOpenCoverUnimodularity cover).2 d.I hc haar
  let : MeasurableSpace (Induction.LeftQuotient d.I) := borel _
  let : BorelSpace (Induction.LeftQuotient d.I) := ⟨rfl⟩
  obtain ⟨ν, hν⟩ := compatibleMeasureExists d.I hc haar haar
  let := hν.regular
  have hpres := splitStagesKernelQuotient_measurePreserving d.r d.s d.rs d.P d.H d.hker
    a.α a.β a.hP a.hH a.hr d.hH hν hm hp
  have hb := fun (O : Set d.N) (ho : IsOpen O) (h1 : 1 ∈ O) =>
    compactOpenSubgroupBasis d.N O (ho.mem_nhds h1)
  have hg := fun (O : Set G) (ho : IsOpen O) (h1 : 1 ∈ O) =>
    compactOpenSubgroupBasis G O (ho.mem_nhds h1)
  have hk : IsClosed (d.r.ker : Set G) := isClosed_singleton.preimage d.hr
  refine ⟨splitStagesCompactEquiv d.r d.s d.rs d.hr d.hs d.P d.H d.hker d.hHP
    d.hP d.hH d.hsH σ hσ ν hb haar haar hν hk hg, ?_⟩
  exact splitStagesCompactEquiv_eval_mk_transport d.r d.s d.rs d.P d.H d.hker d.hHP
    a.α a.β a.hP a.hH a.hr d.hr d.hs d.hP d.hH d.hsH hσ hσ ν hb haar haar hν hk hg
    hpres a.hs T

end SplitOrbit
end Langlands.Endoscopy.CoTempered.ComponentEuler.Support
