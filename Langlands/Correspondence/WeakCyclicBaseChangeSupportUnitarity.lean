import Langlands.Representation.Classification.BernsteinProductPositivityProof
import Langlands.Representation.Classification.UnitaryWeylRigidityProof
import Langlands.Representation.Unitary.SupercuspidalRealUnitarizationProof
import Langlands.VirtualRepresentation.Supercuspidal.UnitaryCentralCharacter
import Langlands.VirtualRepresentation.Supercuspidal.UnitarySupport
import Langlands.Correspondence.HenniartBaseChangeSlopeProof
import Langlands.ClassFieldTheory.Local.NormOrderProof
import Langlands.Automorphic.IsobaricUnitarySupport

/-!
# Unitarity of the supports of a weak cyclic base change

For a weak cyclic base change `Ch` of a cyclic prime-degree step `M/L` of p-adic fields
(`IsWeakCyclicBaseChange`), and an irreducible representation `τ` of `GL_n(M)` with
supercuspidal support `Ch k π` whose central character is unitary, every class of
`Ch k π` is unitary. The central character of `τ` is the product of the scalar characters
of the classes of its support; by (W3a) and (W3b) these classes form one class or one
Galois orbit, so their scalar characters have a common absolute value, which must be one.
A supercuspidal class whose scalar character has absolute value one is unitarizable,
by its real unitarization and the uniqueness of central exponents.

The file also identifies `IsobaricData.IsUnitarySupport` with the unitarity of every
class of the support.
-/

noncomputable section

universe uF uV

namespace Langlands.PadicField.TopologicalData

open GeneralLinear Classification

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

/-- An irreducible representation with supercuspidal support `s` has the product of the
scalar characters of the data of `s` as scalar character. -/
theorem IsSupercuspidalSupport.hasScalarCharacter_prod {n : ℕ}
    {π : letI := T.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {s : Multiset (CuspidalDatum.{uV, uF} T)} (hs : T.IsSupercuspidalSupport π s) :
    letI := T.topology
    HasScalarCharacter π.representation GeneralLinear.scalar
      (s.map CuspidalDatum.scalarCharacter).prod := by
  let := T.topology
  have := T.generalLinearTopologicalGroup n
  obtain ⟨k, ρ, hρs, h, A, hA, -, hsub⟩ := hs
  have hblock : ∀ i, HasScalarCharacter (A i).obj.representation
      GeneralLinear.scalar (ρ i).scalarCharacter := by
    intro i
    obtain ⟨ω', hω'⟩ := SegmentFullJacquet.exists_hasScalarCharacter F T (A i)
    rw [(ρ i).scalarCharacter_eq_of_isRepresentedBy (A i) (hA i) ω' hω']
    exact hω'
  have hind : HasScalarCharacter
      (T.cuspidalProductInduced ρ h A).representation GeneralLinear.scalar
      (∏ i, (ρ i).scalarCharacter) :=
    T.hasScalarCharacter_normalizedProductInduced (T.cuspidalShape ρ h)
      (σ := fun i => (A i).obj.representation) hblock
  have hprod : (s.map CuspidalDatum.scalarCharacter).prod = ∏ i, (ρ i).scalarCharacter := by
    rw [← hρs, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
    rfl
  rw [hprod]
  exact hind.of_isSubquotient hsub

/-- A cuspidal datum whose scalar character has norm one everywhere is unitary. -/
theorem CuspidalDatum.isUnitary_of_norm_scalarCharacter (d : CuspidalDatum.{uV, uF} T)
    (h : ∀ a, ‖(d.scalarCharacter a : ℂ)‖ = 1) : d.IsUnitary := by
  let := T.topology
  let A := d.representative
  obtain ⟨t, ht⟩ := supercuspidalRealUnitarization p F T d.rank d.rank_pos A.obj
    A.obj.representation A.property.1 A.property.2
  have htw : HasScalarCharacter (realPowerTwist (T.determinantNorm d.rank) t A.obj.representation)
      GeneralLinear.scalar
      (d.scalarCharacter * (T.determinantPowerCharacter d.rank t).comp GeneralLinear.scalar) :=
    hasScalarCharacter_twist _ d.scalarCharacter_acts
  have := A.property.1
  have : Nontrivial A.obj := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (GeneralLinear d.rank F.Carrier)) A.obj.representation.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : A.obj)
  have hexp : (d.rank : ℝ) * t = 0 := by
    apply BernsteinProductPositivity.exponent_eq T
    intro a
    have h1 := UnitaryWeylRigidity.norm_eq_one_of_isUnitarizable ht (htw a) hv
    rw [MonoidHom.mul_apply, Units.val_mul, norm_mul, h a, one_mul, MonoidHom.comp_apply,
      T.norm_determinantPowerCharacter_scalar] at h1
    rw [h1, Real.rpow_zero]
  have ht0 : t = 0 := by
    rcases mul_eq_zero.mp hexp with h0 | h0
    · exact absurd h0 (Nat.cast_ne_zero.mpr d.rank_pos.ne')
    · exact h0
  rw [ht0, realPowerTwist_zero] at ht
  change GeneralLinear.SupercuspidalClass.IsUnitarizable d.cls
  rw [← d.isRepresentedBy_representative]
  exact ht

/-- The scalar character of a cuspidal datum has absolute value a real power of the
normalized absolute value. -/
theorem CuspidalDatum.exists_norm_scalarCharacter_eq_rpow (d : CuspidalDatum.{uV, uF} T) :
    ∃ e : ℝ, ∀ a : F.Carrierˣ,
      ‖(d.scalarCharacter a : ℂ)‖ = T.normalizedAbs (a : F.Carrier) ^ e := by
  let := T.topology
  obtain ⟨e, ω, hω, he⟩ := BernsteinProductPositivity.exists_hasBernsteinCentralExponent T
    d.representative.obj d.representative.property.1
  refine ⟨e, fun a => ?_⟩
  rw [d.scalarCharacter_eq_of_isRepresentedBy d.representative d.isRepresentedBy_representative
    ω hω]
  exact he a

/-- Pulling a supercuspidal class back along a bicontinuous field automorphism composes its
scalar character with the automorphism. -/
theorem CuspidalDatum.scalarCharacter_fieldPullback (σ : F.Carrier ≃+* F.Carrier)
    (hσ : letI := T.topology; Continuous σ) (hσs : letI := T.topology; Continuous σ.symm)
    (n : ℕ) (hn : 0 < n)
    (a : letI := T.topology; GeneralLinear.SupercuspidalClass.{uV, uF} (F := F.Carrier) (n := n))
    (c : F.Carrierˣ) :
    letI := T.topology
    (CuspidalDatum.mk (T := T) n hn (GeneralLinear.SupercuspidalClass.fieldPullback σ hσ hσs a)).scalarCharacter
        c =
      (CuspidalDatum.mk (T := T) n hn a).scalarCharacter (Units.map σ.toMonoidHom c) := by
  let := T.topology
  set d : CuspidalDatum.{uV, uF} T := CuspidalDatum.mk n hn a
  set d' : CuspidalDatum.{uV, uF} T :=
    CuspidalDatum.mk n hn (GeneralLinear.SupercuspidalClass.fieldPullback σ hσ hσs a)
  let A := d.representative
  let A' := GeneralLinear.SupercuspidalRep.fieldPullback (σ := σ) (hσ := hσ) (hσs := hσs) A
  have hA' : d'.IsRepresentedBy A' := by
    change A'.isoClass = GeneralLinear.SupercuspidalClass.fieldPullback σ hσ hσs a
    rw [← GeneralLinear.SupercuspidalClass.fieldPullback_isoClass]
    exact congrArg _ d.isRepresentedBy_representative
  have hω : HasScalarCharacter A'.obj.representation GeneralLinear.scalar
      (d.scalarCharacter.comp (Units.map σ.toMonoidHom)) := by
    intro c v
    have hs : fieldEquiv n σ hσ hσs (GeneralLinear.scalar c) =
        GeneralLinear.scalar (Units.map σ.toMonoidHom c) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    change A.obj.representation (fieldEquiv n σ hσ hσs (GeneralLinear.scalar c)) v = _
    rw [hs]
    exact d.scalarCharacter_acts _ v
  rw [d'.scalarCharacter_eq_of_isRepresentedBy A' hA' _ hω]
  rfl

/-- If the scalar characters of the data of a nonempty multiset `s` all have the same
absolute value `f`, and their product has absolute value one, then every datum of `s`
is unitary. -/
theorem CuspidalDatum.isUnitary_of_norm_prod {s : Multiset (CuspidalDatum.{uV, uF} T)}
    (hs0 : s ≠ 0) (f : F.Carrierˣ → ℝ)
    (hf : ∀ d ∈ s, ∀ a, ‖(d.scalarCharacter a : ℂ)‖ = f a)
    (h1 : ∀ a, ‖(((s.map CuspidalDatum.scalarCharacter).prod a : ℂˣ) : ℂ)‖ = 1) :
    ∀ d ∈ s, d.IsUnitary := by
  have hnorm : ∀ a, ‖(((s.map CuspidalDatum.scalarCharacter).prod a : ℂˣ) : ℂ)‖ =
      f a ^ Multiset.card s := by
    intro a
    have : ∀ t : Multiset (CuspidalDatum.{uV, uF} T), (∀ d ∈ t, ∀ a,
        ‖(d.scalarCharacter a : ℂ)‖ = f a) →
        ‖(((t.map CuspidalDatum.scalarCharacter).prod a : ℂˣ) : ℂ)‖ =
          f a ^ Multiset.card t := by
      intro t
      induction t using Multiset.induction_on with
      | empty => intro _; simp
      | cons d t ih =>
        intro ht
        rw [Multiset.map_cons, Multiset.prod_cons, MonoidHom.mul_apply, Units.val_mul,
          norm_mul, ht d (Multiset.mem_cons_self d t) a,
          ih (fun d' hd' => ht d' (Multiset.mem_cons_of_mem hd')), Multiset.card_cons,
          pow_succ']
    exact this s hf
  obtain ⟨d₀, hd₀⟩ := Multiset.exists_mem_of_ne_zero hs0
  have hcard : Multiset.card s ≠ 0 := by
    rw [Ne, Multiset.card_eq_zero]
    exact hs0
  intro d hd
  apply d.isUnitary_of_norm_scalarCharacter
  intro a
  have hf0 : 0 ≤ f a := by
    rw [← hf d₀ hd₀ a]
    exact norm_nonneg _
  have hfa : f a = 1 := by
    have := h1 a
    rw [hnorm a] at this
    exact (pow_eq_one_iff_of_nonneg hf0 hcard).mp this
  rw [hf d hd a, hfa]

end Langlands.PadicField.TopologicalData

namespace Langlands.Henniart.Numerical.CyclicPrimeStep

open Langlands.Correspondence GeneralLinear Classification PadicField.TopologicalData

variable {p : ℕ} [Fact p.Prime] (S : CyclicPrimeStep.{uF} p)

/-- Galois automorphisms of a cyclic step preserve the normalized absolute value of the top
field. -/
theorem normalizedAbs_galoisAutomorphism (g : S.Gal) (c : S.top.Carrier) :
    S.top.canonicalTopologicalData.normalizedAbs (S.galoisAutomorphism g c) =
      S.top.canonicalTopologicalData.normalizedAbs c := by
  let := S.algebra
  have := Weil.Local.extensionAlgebra_isScalarTower S.base S.top S.embedding
  have := S.finiteDimensional
  rw [← LocalClassField.normalizedAbs_relative_norm S.base S.top S.base.canonicalTopologicalData,
    ← LocalClassField.normalizedAbs_relative_norm S.base S.top S.base.canonicalTopologicalData]
  exact congrArg _ (Algebra.norm_eq_of_algEquiv g c)

/-- Galois conjugation preserves the absolute value of the scalar character of a
supercuspidal class of the top field. -/
theorem norm_scalarCharacter_galoisConjugate (g : S.Gal) (k : ℕ)
    (τ : SupercuspidalAutomorphicClass.{uF, uV} S.top k.succPNat) (c : S.top.Carrierˣ) :
    ‖((supercuspidalSupportDatum S.top ⟨k, S.galoisConjugate g k τ⟩).scalarCharacter c : ℂ)‖ =
      ‖((supercuspidalSupportDatum S.top ⟨k, τ⟩).scalarCharacter c : ℂ)‖ := by
  let := S.top.canonicalTopologicalData.topology
  have h := CuspidalDatum.scalarCharacter_fieldPullback (T := S.top.canonicalTopologicalData)
    (S.galoisAutomorphism g).toRingEquiv
    (VirtualRepresentation.PadicSupercuspidal.continuous_algEquiv S.top S.top
      (S.galoisAutomorphism g))
    (VirtualRepresentation.PadicSupercuspidal.continuous_algEquiv S.top S.top
      (S.galoisAutomorphism g).symm) (k + 1) (Nat.succ_pos k) τ c
  change ‖((CuspidalDatum.mk (T := S.top.canonicalTopologicalData) (k + 1) (Nat.succ_pos k)
    (GeneralLinear.SupercuspidalClass.fieldPullback _ _ _ τ)).scalarCharacter c : ℂ)‖ = _
  rw [h]
  obtain ⟨e, he⟩ := (supercuspidalSupportDatum S.top ⟨k, τ⟩).exists_norm_scalarCharacter_eq_rpow
  change ‖((supercuspidalSupportDatum S.top ⟨k, τ⟩).scalarCharacter _ : ℂ)‖ = _
  rw [he, he]
  exact congrArg (· ^ e) (S.normalizedAbs_galoisAutomorphism g c)

/-- Under a weak cyclic base change `Ch`, the absolute values of the scalar characters of the
classes of `Ch k π` all agree: `Ch k π` is a single class or a Galois orbit. -/
theorem exists_norm_scalarCharacter_uniform {Ch : CyclicBaseChangeMap.{uF, uV} S}
    (hW : IsWeakCyclicBaseChange S Ch) (k : ℕ)
    (π : SupercuspidalAutomorphicClass.{uF, uV} S.base k.succPNat) :
    ∃ f : S.top.Carrierˣ → ℝ, ∀ x ∈ Ch k π, ∀ c,
      ‖((supercuspidalSupportDatum S.top x).scalarCharacter c : ℂ)‖ = f c := by
  obtain ⟨-, -, -, hW3a, hW3b, -⟩ := (hW k).1 π
  by_cases hA : ∀ η ∈ S.normCharacters, η ≠ 1 → supercuspidalCharacterTwist S.base k η π ≠ π
  · obtain ⟨⟨τ, hτ⟩, -⟩ := hW3a hA
    refine ⟨fun c => ‖((supercuspidalSupportDatum S.top ⟨k, τ⟩).scalarCharacter c : ℂ)‖,
      fun x hx c => ?_⟩
    rw [hτ, Multiset.mem_singleton] at hx
    rw [hx]
  · simp only [not_forall, not_not, exists_prop] at hA
    obtain ⟨η₀, hη₀, h₀, hfix⟩ := hA
    have hpow : ∀ j : ℕ, supercuspidalCharacterTwist S.base k (η₀ ^ j) π = π := by
      intro j
      induction j with
      | zero => exact supercuspidalTwist_one S.base π
      | succ j ih =>
        have ih' : supercuspidalTwist S.base (η₀ ^ j) π = π := ih
        have h0 : supercuspidalTwist S.base η₀ π = π := hfix
        show supercuspidalTwist S.base (η₀ ^ (j + 1)) π = π
        rw [pow_succ', ← supercuspidalTwist_twist, ih', h0]
    have hall : ∀ η ∈ S.normCharacters, supercuspidalCharacterTwist S.base k η π = π := by
      intro η hη
      obtain ⟨j, rfl⟩ := S.exists_pow_eq_of_ne_one hη₀ h₀ hη
      exact hpow j
    obtain ⟨-, ⟨k₁, τ₁, -, -, hCh⟩, -⟩ := hW3b hall
    refine ⟨fun c => ‖((supercuspidalSupportDatum S.top ⟨k₁, τ₁⟩).scalarCharacter c : ℂ)‖,
      fun x hx c => ?_⟩
    rw [hCh] at hx
    unfold CyclicPrimeStep.galoisOrbit at hx
    obtain ⟨g, -, rfl⟩ := Multiset.mem_map.mp hx
    exact S.norm_scalarCharacter_galoisConjugate g k₁ τ₁ c

/-- Under a weak cyclic base change `Ch`, if an irreducible representation `τ` over the top
field with supercuspidal support `Ch k π` has a scalar character of absolute value one, then
every class of `Ch k π` is unitary. -/
theorem isUnitary_of_isSupercuspidalSupport {Ch : CyclicBaseChangeMap.{uF, uV} S}
    (hW : IsWeakCyclicBaseChange S Ch) (k : ℕ)
    (π : SupercuspidalAutomorphicClass.{uF, uV} S.base k.succPNat) {n : ℕ}
    {τ : letI := S.top.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n S.top.Carrier)}
    (hτ : S.top.canonicalTopologicalData.IsSupercuspidalSupport τ
      ((Ch k π).map (supercuspidalSupportDatum S.top)))
    {ω : S.top.Carrierˣ →* ℂˣ}
    (hω : letI := S.top.canonicalTopologicalData.topology
      HasScalarCharacter τ.representation GeneralLinear.scalar ω)
    (hω1 : ∀ c, ‖(ω c : ℂ)‖ = 1) :
    ∀ x ∈ Ch k π, (supercuspidalSupportDatum S.top x).IsUnitary := by
  let := S.top.canonicalTopologicalData.topology
  obtain ⟨hW1, -⟩ := (hW k).1 π
  have hirr : τ.IsIrreducible := by
    obtain ⟨-, -, -, -, -, -, hirr, -⟩ := hτ
    exact hirr
  have : Nontrivial τ := Classification.SegmentHeadSupport.nontrivial_of_isIrreducible hirr
  have hprod := hτ.hasScalarCharacter_prod
  have hωeq := BernsteinProductPositivity.scalarCharacter_eq hω hprod
  have hne : Ch k π ≠ 0 := by
    intro h0
    rw [h0, Multiset.map_zero, Multiset.sum_zero] at hW1
    exact Nat.succ_ne_zero k hW1.symm
  obtain ⟨f, hf⟩ := S.exists_norm_scalarCharacter_uniform hW k π
  have hu := CuspidalDatum.isUnitary_of_norm_prod
    (s := (Ch k π).map (supercuspidalSupportDatum S.top))
    (by rwa [Ne, Multiset.map_eq_zero]) f
    (by
      intro d hd c
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hd
      exact hf x hx c)
    (by
      intro c
      rw [← hωeq]
      exact hω1 c)
  intro x hx
  exact hu _ (Multiset.mem_map_of_mem _ hx)

end Langlands.Henniart.Numerical.CyclicPrimeStep

namespace Langlands.Automorphic.IsobaricData

open Langlands.Correspondence PadicField.TopologicalData

variable {p : ℕ} [Fact p.Prime]

/-- A local support is unitary exactly when the cuspidal datum of each of its classes is
unitary. -/
theorem isUnitarySupport_iff (K : PadicField.{uF} p)
    (s : Multiset (Σ r : ℕ, SupercuspidalAutomorphicClass.{uF, uV} K r.succPNat)) :
    IsUnitarySupport K s ↔ ∀ x ∈ s, (supercuspidalSupportDatum K x).IsUnitary := by
  classical
  let := K.canonicalTopologicalData.topology
  constructor
  · rintro ⟨a, ha⟩ x hx
    by_contra hnot
    set d := supercuspidalSupportDatum K x
    have hcount := congrArg (fun z => z (K.canonicalTopologicalData.cuspidalDatumBasisEquiv d)) ha
    have hl : localSupportLattice K s (K.canonicalTopologicalData.cuspidalDatumBasisEquiv d) =
        ((s.map (supercuspidalSupportDatum K)).count d : ℤ) :=
      K.canonicalTopologicalData.supportLattice_apply _ d
    have hr : VirtualRepresentation.PadicSupercuspidal.includeUnitary K a
        (K.canonicalTopologicalData.cuspidalDatumBasisEquiv d) = 0 := by
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨b, hb⟩
      apply hnot
      have hbu := b.property
      rw [hb] at hbu
      exact hbu
    rw [hl, hr, Nat.cast_eq_zero, Multiset.count_eq_zero] at hcount
    exact hcount (Multiset.mem_map_of_mem _ hx)
  · intro h
    let s' : Multiset (UnitaryCuspidalDatum.{uF, uV} K.canonicalTopologicalData) :=
      s.attach.map fun x => ⟨supercuspidalSupportDatum K x.1, h x.1 x.2⟩
    refine ⟨K.canonicalTopologicalData.unitarySupportLattice s', ?_⟩
    have hs' : s'.map Subtype.val = s.map (supercuspidalSupportDatum K) := by
      rw [Multiset.map_map]
      exact Multiset.attach_map_val' s (supercuspidalSupportDatum K)
    change _ = VirtualRepresentation.Supercuspidal.includeUnitary K.Carrier _
    rw [K.canonicalTopologicalData.includeUnitary_unitarySupportLattice, hs']
    rfl

end Langlands.Automorphic.IsobaricData
