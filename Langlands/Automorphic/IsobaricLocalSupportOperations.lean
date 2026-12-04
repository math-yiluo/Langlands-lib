import Langlands.Automorphic.IsobaricUnitarySupport
import Langlands.Automorphic.IsobaricLocalSupport
import Langlands.Representation.Classification.SupercuspidalSupportCharacterTwist
import Langlands.Representation.Classification.CuspidalProductContragredient
import Langlands.Representation.Classification.UnitaryAdmissibleHermitianProof
import Langlands.Representation.RankinSelberg.RankOneTestReduction
import Langlands.VirtualRepresentation.Supercuspidal.UnitaryDual
import Langlands.VirtualRepresentation.Supercuspidal.UnitaryTwist
import Langlands.Correspondence.SupercuspidalOperationRealization

/-! # Twists, contragredients and unitarity of local supercuspidal supports

A local supercuspidal support over a p-adic field `K` is a multiset of labels
`⟨m, x⟩`, with `x` a supercuspidal class of `GL_{m+1}(K)`. This file shows that the
support of a determinant twist `ρ ⊗ (χ ∘ det)` is the support of `ρ` with every class
twisted by `χ`, that the support of the smooth contragredient of `ρ` is the support of
`ρ` with every class replaced by its contragredient, and that every class of a support
satisfying `IsUnitarySupport` is unitarizable.
-/

noncomputable section

set_option autoImplicit false

universe uK uV

namespace Langlands.Automorphic.IsobaricData

open Langlands.Correspondence

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p)

/-- Every class occurring in a support that satisfies `IsUnitarySupport` is
unitarizable: its coefficient in the lattice element of the support is its positive
multiplicity, while the image of the unitary lattice has zero coefficients outside the
unitary classes. -/
theorem IsUnitarySupport.isUnitarizable {K : PadicField.{uK} p}
    {s : Multiset (Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K r.succPNat)}
    (hs : IsUnitarySupport K s) :
    letI := K.canonicalTopologicalData.topology
    ∀ x ∈ s, GeneralLinear.SupercuspidalClass.IsUnitarizable x.2 := by
  classical
  let := K.canonicalTopologicalData.topology
  intro x hx
  obtain ⟨a, ha⟩ := hs
  let b := K.canonicalTopologicalData.cuspidalDatumBasisEquiv (supercuspidalSupportDatum K x)
  have hcount : localSupportLattice K s b ≠ 0 := by
    change K.canonicalTopologicalData.supportLattice (s.map (supercuspidalSupportDatum K)) b ≠ 0
    rw [K.canonicalTopologicalData.supportLattice_apply]
    have hpos : 0 < (s.map (supercuspidalSupportDatum K)).count (supercuspidalSupportDatum K x) :=
      Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ hx)
    exact_mod_cast hpos.ne'
  rw [ha] at hcount
  by_contra hb
  apply hcount
  change Finsupp.mapDomain Subtype.val a b = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨c, hc⟩
  apply hb
  have hmem : b ∈ VirtualRepresentation.Supercuspidal.unitarySet K.Carrier := hc ▸ c.2
  exact hmem

/-- Twisting by a quasi-character of norm one preserves and reflects unitarizability of
a supercuspidal class. -/
theorem isUnitarizable_supercuspidalTwist_iff (χ : QuasiCharacter K)
    (hχ : ∀ y, ‖(χ y : ℂ)‖ = 1) {n : ℕ+}
    (x : SupercuspidalAutomorphicClass.{uK, uV} K n) :
    letI := K.canonicalTopologicalData.topology
    GeneralLinear.SupercuspidalClass.IsUnitarizable (supercuspidalTwist K χ x) ↔
      GeneralLinear.SupercuspidalClass.IsUnitarizable x :=
  letI := K.canonicalTopologicalData.topology
  GeneralLinear.SupercuspidalClass.isUnitarizable_twist_iff _ _ _ (fun _ => hχ _) x

/-- The contragredient preserves and reflects unitarizability of a supercuspidal class. -/
theorem isUnitarizable_supercuspidalDual_iff {n : ℕ+}
    (x : SupercuspidalAutomorphicClass.{uK, uV} K n) :
    letI := K.canonicalTopologicalData.topology
    GeneralLinear.SupercuspidalClass.IsUnitarizable (supercuspidalDual K x) ↔
      GeneralLinear.SupercuspidalClass.IsUnitarizable x :=
  K.canonicalTopologicalData.isUnitarizable_supercuspidalClassContragredient_iff
    GeneralLinear.supercuspidalContragredient
    (Classification.unitaryAdmissibleHermitianClause K K.canonicalTopologicalData) n n.pos x

/-- Replacing every class of a support by its contragredient twice gives the support back. -/
theorem map_supercuspidalDual_map_supercuspidalDual
    (s : Multiset (Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K r.succPNat)) :
    ((s.map fun x => (⟨x.1, supercuspidalDual K x.2⟩ :
        Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K r.succPNat)).map fun x =>
      (⟨x.1, supercuspidalDual K x.2⟩ :
        Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K r.succPNat)) = s := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id s]
  apply Multiset.map_congr rfl
  rintro ⟨m, x⟩ _
  exact congrArg (Sigma.mk m) (supercuspidalDual_involutive K m.succPNat x)

/-- If `ρ` has supercuspidal support `s`, then its twist by `χ ∘ det` has the support
obtained by twisting every class of `s` by `χ`. -/
theorem isSupercuspidalSupport_twist {n : ℕ}
    {ρ : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uK, max uK uV} ℂ (GeneralLinear n K.Carrier)}
    {s : Multiset (Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K r.succPNat)}
    (hs : K.canonicalTopologicalData.IsSupercuspidalSupport ρ (s.map (supercuspidalSupportDatum K)))
    (χ : QuasiCharacter K) :
    letI := K.canonicalTopologicalData.topology
    K.canonicalTopologicalData.IsSupercuspidalSupport
      (ρ.twist (χ.toMonoidHom.comp GeneralLinear.determinant)
        ((RankinSelberg.quasicharacter_isOpen_ker K.canonicalTopologicalData χ).preimage
          (K.canonicalTopologicalData.generalLinearDeterminant n).continuous))
      ((s.map fun x => (⟨x.1, supercuspidalTwist K χ x.2⟩ :
        Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K r.succPNat)).map
          (supercuspidalSupportDatum K)) := by
  let := K.canonicalTopologicalData.topology
  have h := hs.characterTwist ⟨χ.toMonoidHom,
    RankinSelberg.quasicharacter_isOpen_ker K.canonicalTopologicalData χ⟩
  have e : ((s.map fun x => (⟨x.1, supercuspidalTwist K χ x.2⟩ :
        Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K r.succPNat)).map
          (supercuspidalSupportDatum K)) =
      (s.map (supercuspidalSupportDatum K)).map
        (PadicField.TopologicalData.CuspidalDatum.characterTwist ⟨χ.toMonoidHom,
          RankinSelberg.quasicharacter_isOpen_ker K.canonicalTopologicalData χ⟩) := by
    rw [Multiset.map_map, Multiset.map_map]
    rfl
  rw [e]
  exact h

/-- If `ρ` has supercuspidal support `s`, then its smooth contragredient has the support
obtained by replacing every class of `s` by its contragredient. -/
theorem isSupercuspidalSupport_contragredient {n : ℕ}
    {ρ : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uK, max uK uV} ℂ (GeneralLinear n K.Carrier)}
    {s : Multiset (Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K r.succPNat)}
    (hs : K.canonicalTopologicalData.IsSupercuspidalSupport ρ
      (s.map (supercuspidalSupportDatum K))) :
    letI := K.canonicalTopologicalData.topology
    letI := K.canonicalTopologicalData.generalLinearTopologicalGroup n
    K.canonicalTopologicalData.IsSupercuspidalSupport ρ.contragredient
      ((s.map fun x => (⟨x.1, supercuspidalDual K x.2⟩ :
        Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K r.succPNat)).map
          (supercuspidalSupportDatum K)) := by
  let := K.canonicalTopologicalData.topology
  let := K.canonicalTopologicalData.generalLinearTopologicalGroup n
  have h := Classification.CuspidalProductContragredient.isSupercuspidalSupport_contragredient hs
  have e : ((s.map fun x => (⟨x.1, supercuspidalDual K x.2⟩ :
        Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K r.succPNat)).map
          (supercuspidalSupportDatum K)) =
      (s.map (supercuspidalSupportDatum K)).map
        Classification.CuspidalProductContragredient.dualDatum := by
    rw [Multiset.map_map, Multiset.map_map]
    apply Multiset.map_congr rfl
    rintro ⟨m, x⟩ _
    show supercuspidalSupportDatum K ⟨m, supercuspidalDual K x⟩ =
      Classification.CuspidalProductContragredient.dualDatum (supercuspidalSupportDatum K ⟨m, x⟩)
    unfold Classification.CuspidalProductContragredient.dualDatum
    rw [Classification.CuspidalProductContragredient.dualClass_def]
    rfl
  rw [e]
  exact h

end Langlands.Automorphic.IsobaricData
