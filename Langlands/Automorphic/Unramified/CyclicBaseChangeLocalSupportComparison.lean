import Langlands.Automorphic.IsobaricLocalSupportUniqueness
import Langlands.Automorphic.Unramified.CyclicBaseChangeLocalSupportComparisonStatement
import Langlands.VirtualRepresentation.DescentProof

/-! # Lattice comparison for local supports of cyclically related isobaric data

This file proves `IsobaricData.CyclicBaseChangeLocalSupportComparisonStatement`.
Assuming `Unramified.CyclicStrongBaseChangeSupportStatement` (the support form of
Arthur–Clozel 1989, Chapter III, Theorem 5.1), its clause N′ gives a local support of
the upper isobaric datum equal to the multiset obtained by applying the certified
local map `Ch` to every occurrence of the lower support. Uniqueness of the attached
support (`IsobaricData.HasLocalSupercuspidalSupport.eq`) identifies it with the given
upper support, and `localSupportLattice_bind` converts the multiset identity into the
identity of lattice elements under `cyclicBaseChangeLatticeMap`.
-/

noncomputable section

set_option autoImplicit false

universe uK uV uF uE uP uQ

namespace Langlands.Automorphic.IsobaricData

open Langlands.Henniart.Numerical
open Langlands.Correspondence Langlands.VirtualRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic

variable {p : ℕ} [Fact p.Prime]

/-- The lattice element of a support multiset is the sum of the basis elements of
its occurrences, the label `⟨r, π⟩` giving the basis element of `π` in rank `r + 1`. -/
private theorem localSupportLattice_eq_sum (K : PadicField.{uK} p)
    (s : Multiset (Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K r.succPNat)) :
    localSupportLattice K s =
      (s.map (fun a => generator (⟨a.1.succPNat, a.2⟩ : PadicSupercuspidal.Basis K))).sum := by
  simp only [localSupportLattice, PadicField.TopologicalData.supportLattice,
    AddMonoidHom.comp_apply, Multiset.mapAddMonoidHom_apply,
    Multiset.coe_sumAddMonoidHom, Multiset.map_map]
  rfl

/-- The lattice map of `Ch` sends the lattice element of a support multiset `s` of
`S.base` to the lattice element of the multiset obtained by applying `Ch` to every
occurrence of `s`, with multiplicities. -/
theorem localSupportLattice_bind (S : CyclicPrimeStep.{uK} p)
    (Ch : CyclicBaseChangeMap.{uK, uV} S)
    (s : Multiset (Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} S.base r.succPNat)) :
    cyclicBaseChangeLatticeMap S Ch (localSupportLattice S.base s) =
      localSupportLattice S.top (s.bind (fun a => Ch a.1 a.2)) := by
  have h (a : Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} S.base r.succPNat) :
      cyclicBaseChangeLatticeMap S Ch (localSupportLattice S.base {a}) =
        localSupportLattice S.top (Ch a.1 a.2) := by
    obtain ⟨r, a⟩ := a
    rw [localSupportLattice_eq_sum, Multiset.map_singleton, Multiset.sum_singleton,
      cyclicBaseChangeLatticeMap, extend_generator, localSupportLattice_eq_sum]
    rfl
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    calc
      _ = cyclicBaseChangeLatticeMap S Ch (localSupportLattice S.base ({a} + s)) :=
        congrArg (fun t => cyclicBaseChangeLatticeMap S Ch (localSupportLattice S.base t))
          (Multiset.singleton_add a s).symm
      _ = localSupportLattice S.top (Ch a.1 a.2 + s.bind (fun a => Ch a.1 a.2)) := by
        rw [map_add, map_add, h, ih, map_add]
      _ = _ := by rw [Multiset.cons_bind]

/-- Assuming the strong cyclic support statement, the lattice map of a σ-lift
certified local cyclic base change map `Ch` sends the lattice element of any local
support of `DF` at `v` to that of any local support of `DE` at the unique place `w`
above `v`, for unitary isobaric data `DE` weakly lifting `DF` and a commuting square
of completion identifications. -/
theorem cyclicBaseChangeLatticeMap_localSupport :
    CyclicBaseChangeLocalSupportComparisonStatement.{uK, uV, uF, uE, uP, uQ} := by
  intro hstrong p _ S Ch hCh F E _ _ _ _ _ _ _ _ _ hdegree DF DE hDF hDE hweak v w hw
    hpF hpE αF αE hα sF sE hsF hsE
  have h := hstrong.1 p S Ch hCh F E hdegree DF DE hDF hDE hweak v w hw
    hpF hpE αF αE hα sF hsF
  exact (localSupportLattice_bind S Ch sF).trans
    (congrArg (localSupportLattice S.top) (HasLocalSupercuspidalSupport.eq h hsE))

end Langlands.Automorphic.IsobaricData
