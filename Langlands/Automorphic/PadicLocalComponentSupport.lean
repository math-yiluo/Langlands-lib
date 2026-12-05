import Langlands.Automorphic.IsobaricLocalSupport
import Langlands.Automorphic.SupercuspidalComponentRepresentation
import Langlands.Automorphic.AssociatedPresentationComparison
import Langlands.Representation.Classification.SupercuspidalSupportSingleton
import Langlands.Automorphic.CuspidalAllLocalIrreduciblePresentationProof
import Langlands.Automorphic.CuspidalPresentationUniverse
import Langlands.Representation.Aubert.SupportGrading
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.VirtualRepresentation.Supercuspidal.FieldTransport

/-! # Attached local components: supports of singletons and supercuspidality -/

noncomputable section

open scoped BigOperators

universe uF uP uQ uK uR

set_option autoImplicit false

namespace Langlands.Correspondence

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p)

/-- Read a cuspidal datum over `K`, whose rank is positive, as a successor rank with its
supercuspidal class. This inverts `supercuspidalSupportDatum`. -/
def supercuspidalSupportLabel (d : K.canonicalTopologicalData.CuspidalDatum.{uR, uK}) :
    Σ k : ℕ, SupercuspidalAutomorphicClass.{uK, uR} K k.succPNat := by
  rcases d with ⟨r | r, hr, c⟩
  · exact (Nat.not_lt_zero _ hr).elim
  · exact ⟨r, c⟩

@[simp]
theorem supercuspidalSupportDatum_supercuspidalSupportLabel
    (d : K.canonicalTopologicalData.CuspidalDatum.{uR, uK}) :
    supercuspidalSupportDatum K (supercuspidalSupportLabel K d) = d := by
  rcases d with ⟨r | r, hr, c⟩
  · exact (Nat.not_lt_zero _ hr).elim
  · rfl

theorem map_supercuspidalSupportDatum_map_supercuspidalSupportLabel
    (s : Multiset (K.canonicalTopologicalData.CuspidalDatum.{uR, uK})) :
    (s.map (supercuspidalSupportLabel K)).map (supercuspidalSupportDatum K) = s := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id s]
  exact Multiset.map_congr rfl fun d _ => supercuspidalSupportDatum_supercuspidalSupportLabel K d

end Langlands.Correspondence

namespace Langlands.Automorphic

open Langlands.Global

variable {F : Type uF} [Field F] [NumberField F]

local instance padicLocalSupportRationalAddCommGroup (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance padicLocalSupportContinuousAddCommGroup (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance padicLocalSupportSmoothAddCommGroup (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance padicLocalSupportFormsAddCommGroup (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
local instance padicLocalSupportSpaceAddCommGroup {n : ℕ} {v : FinitePlace F}
    (S : LocalRealization F n v) : AddCommGroup S.Space := Submodule.addCommGroup _

namespace LocalRealization

variable {v : FinitePlace F} {r : ℕ}

/-- A local realization that is irreducible and supercuspidal for the canonical topology of
the `p`-adic package `F_v` is supercuspidal. -/
theorem isSupercuspidal_of_canonical (A : LocalRealization F (r + 1) v) (hI : A.IsIrreducible)
    (h : letI := (CompletionPadic.padicField v).canonicalTopologicalData.topology
      GeneralLinear.IsSupercuspidal (F := (CompletionPadic.padicField v).Carrier) (n := r + 1)
        A.representation) :
    A.IsSupercuspidal := by
  refine (A.isSupercuspidal_iff_representation).mpr ⟨hI, ?_⟩
  have ht := congrArg (fun t : TopologicalSpace (FiniteCompletion F v) =>
    @GeneralLinear.IsSupercuspidal (FiniteCompletion F v) _ t (r + 1) _ _ _ A.representation)
    (CompletionPadic.completion_topology_eq v)
  exact (iff_of_eq ht).mpr h

/-- Conversely, a supercuspidal local realization is supercuspidal for the canonical
topology of `F_v`. -/
theorem IsSupercuspidal.canonical {A : LocalRealization F (r + 1) v} (h : A.IsSupercuspidal) :
    letI := (CompletionPadic.padicField v).canonicalTopologicalData.topology
    GeneralLinear.IsSupercuspidal (F := (CompletionPadic.padicField v).Carrier) (n := r + 1)
      A.representation := by
  have ht := congrArg (fun t : TopologicalSpace (FiniteCompletion F v) =>
    @GeneralLinear.IsSupercuspidal (FiniteCompletion F v) _ t (r + 1) _ _ _ A.representation)
    (CompletionPadic.completion_topology_eq v)
  exact (iff_of_eq ht).mp ((A.isSupercuspidal_iff_representation).mp h).2

end LocalRealization

namespace CuspidalOperatorRealization.IsoClass

variable [CompactSpace (AdeleQuotient F)] {r : ℕ}

/-- The universe lift of the actual local component at `v` of a presentation of a
representative is an attached local component over `F_v`, identified with itself. -/
theorem hasPadicLocalComponent_universeLift (S : CuspidalOperatorRealization F r)
    (P : CuspidalSpectralPresentation.{uF, uP} S) (v : FinitePlace F) :
    letI := (CompletionPadic.padicField v).canonicalTopologicalData.topology
    letI := (CompletionPadic.padicField v).algebra
    S.isoClass.HasPadicLocalComponent.{uF, uP, uF, max uF uR} v rfl
      (CompletionPadic.padicField v) AlgEquiv.refl
      (SmoothRep.of (P.localComponent v).representation
        (P.localComponent v).isSmooth_canonical).universeLift.{uR} := by
  let K := CompletionPadic.padicField v
  let := K.canonicalTopologicalData.topology
  let := K.algebra
  let π₀ : SmoothRep.{0, uF, uF} ℂ (GeneralLinear (r + 1) K.Carrier) :=
    SmoothRep.of (P.localComponent v).representation (P.localComponent v).isSmooth_canonical
  refine ⟨S, P, rfl, ?_⟩
  let g := GeneralLinear.fieldEquiv (r + 1)
    (AlgEquiv.refl : K.Carrier ≃ₐ[Padic (CompletionPadic.residuePrime v)] K.Carrier).toRingEquiv
    (VirtualRepresentation.PadicSupercuspidal.continuous_algEquiv K K AlgEquiv.refl)
    (VirtualRepresentation.PadicSupercuspidal.continuous_algEquiv K K AlgEquiv.refl.symm)
  change Nonempty (Representation.Equiv ((P.localComponent v).representation.comp
    g.toMonoidHom) π₀.universeLift.{uR}.representation)
  have hg : g.toMonoidHom = MonoidHom.id (GeneralLinear (r + 1) K.Carrier) :=
    Matrix.GeneralLinearGroup.map_id
  simpa only [hg, MonoidHom.comp_id] using
    (show Nonempty (π₀.representation.Equiv π₀.universeLift.{uR}.representation) from
      ⟨π₀.universeLiftEquiv.{uR}⟩)

/-- If some presentation of `T` has a supercuspidal component at `v`, every irreducible
attached local component of the class of `T` at `v` is supercuspidal. -/
theorem isSupercuspidal_of_hasPadicLocalComponent (T : CuspidalOperatorRealization F r)
    (P : CuspidalSpectralPresentation.{uF, uQ} T) (v : FinitePlace F)
    (hP : (P.localComponent v).IsSupercuspidal)
    {p : ℕ} [Fact p.Prime] (hp : CompletionPadic.residuePrime v = p) (K : PadicField.{uK} p)
    (α : letI := (CompletionPadic.padicFieldAt v hp).algebra
      K.Carrier ≃ₐ[Padic p] (CompletionPadic.padicFieldAt v hp).Carrier)
    (ρ : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uK, uR} ℂ (GeneralLinear (r + 1) K.Carrier))
    (hρ : letI := K.canonicalTopologicalData.topology; ρ.IsIrreducible)
    (h : T.isoClass.HasPadicLocalComponent.{uF, uP, uK, uR} v hp K α ρ) :
    letI := K.canonicalTopologicalData.topology
    GeneralLinear.IsSupercuspidal ρ.representation := by
  subst hp
  let Kv := CompletionPadic.padicField v
  let := K.canonicalTopologicalData.topology
  let := Kv.canonicalTopologicalData.topology
  let := Kv.algebra
  obtain ⟨T', P', hT', ⟨e⟩⟩ := h
  let g := GeneralLinear.fieldEquiv (r + 1) α.toRingEquiv
    (VirtualRepresentation.PadicSupercuspidal.continuous_algEquiv K Kv α)
    (VirtualRepresentation.PadicSupercuspidal.continuous_algEquiv Kv K α.symm)
  change Representation.Equiv ((P'.localComponent v).representation.comp g.toMonoidHom)
    ρ.representation at e
  have hP'I : (P'.localComponent v).IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff _ g).mp ((isIrreducible_iff_of_equiv e).mpr hρ)
  obtain ⟨eU⟩ := (T'.isoClass_eq_iff T).mp hT'
  obtain ⟨eQ'⟩ := ((P'.localComponent v).isoClass_eq_iff _).mp
    (P'.transport_localComponent_isoClass eU v).symm
  obtain ⟨eQ⟩ := (P'.transport eU).nonempty_localComponent_equiv P v
    ((isIrreducible_iff_of_equiv eQ').mp hP'I)
    ((P.localComponent v).isSupercuspidal_iff_representation.mp hP).1
  have hP'sc : GeneralLinear.IsSupercuspidal (F := Kv.Carrier) (n := r + 1)
      (P'.localComponent v).representation :=
    GeneralLinear.isSupercuspidal_of_equiv (eQ'.trans eQ).symm hP.canonical
  exact GeneralLinear.isSupercuspidal_of_equiv e
    (GeneralLinear.isSupercuspidal_comp_fieldEquiv (r + 1) α.toRingEquiv _ _ _ hP'sc)

end CuspidalOperatorRealization.IsoClass

namespace IsobaricData

variable [CompactSpace (AdeleQuotient F)]

/-- A local supercuspidal support of the datum of a single cuspidal class comes from one
attached local component of that class. -/
theorem HasLocalSupercuspidalSupport.exists_ofCuspidal {r : ℕ}
    {c : CuspidalOperatorRealization.IsoClass F r} {v : FinitePlace F}
    {p : ℕ} [Fact p.Prime] {hp : CompletionPadic.residuePrime v = p} {K : PadicField.{uK} p}
    {α : letI := (CompletionPadic.padicFieldAt v hp).algebra
      K.Carrier ≃ₐ[Padic p] (CompletionPadic.padicFieldAt v hp).Carrier}
    {s : Multiset (Σ k : ℕ, Correspondence.SupercuspidalAutomorphicClass.{uK, uR} K k.succPNat)}
    (h : HasLocalSupercuspidalSupport.{uF, uP, uK, uR}
      (ofCuspidal (PositiveRankCuspidalClass.ofFixedRank c)) v hp K α s) :
    letI := K.canonicalTopologicalData.topology
    ∃ ρ : SmoothRep.{0, uK, max uK uR} ℂ (GeneralLinear (r + 1) K.Carrier),
      c.HasPadicLocalComponent.{uF, uP, uK, max uK uR} v hp K α ρ ∧
      K.canonicalTopologicalData.IsSupercuspidalSupport ρ
        (s.map (Correspondence.supercuspidalSupportDatum K)) := by
  let := K.canonicalTopologicalData.topology
  obtain ⟨b, d, hd, ρ, t, hAttach, hρ, ht⟩ := h
  have hb : b = 1 := by
    simpa [ofCuspidal] using congrArg Multiset.card hd
  subst b
  have hd0 : d 0 = PositiveRankCuspidalClass.ofFixedRank c := by
    have hmem := Multiset.mem_map_of_mem d (Finset.mem_univ_val (0 : Fin 1))
    rw [hd, ofCuspidal, Multiset.mem_singleton] at hmem
    exact hmem
  have ht0 : s = t 0 := ht.trans (Fin.sum_univ_one _)
  have aux (a : PositiveRankCuspidalClass F)
      (ha : a = PositiveRankCuspidalClass.ofFixedRank c)
      (τ : SmoothRep.{0, uK, max uK uR} ℂ (GeneralLinear a.rank K.Carrier))
      (hτ : a.2.HasPadicLocalComponent.{uF, uP, uK, max uK uR} v hp K α τ)
      (hτs : K.canonicalTopologicalData.IsSupercuspidalSupport τ
        (s.map (Correspondence.supercuspidalSupportDatum K))) :
      ∃ ρ : SmoothRep.{0, uK, max uK uR} ℂ (GeneralLinear (r + 1) K.Carrier),
        c.HasPadicLocalComponent.{uF, uP, uK, max uK uR} v hp K α ρ ∧
        K.canonicalTopologicalData.IsSupercuspidalSupport ρ
          (s.map (Correspondence.supercuspidalSupportDatum K)) := by
    subst a
    exact ⟨τ, hτ, hτs⟩
  exact aux _ hd0 (ρ 0) (hAttach 0) (ht0.symm ▸ hρ 0)

/-- Existence of a local supercuspidal support for the datum of a single cuspidal class. Let
`S` be a representative with some spectral presentation. There is a presentation `Q` of `S`,
with factors in any prescribed universe `uP`, whose local components are irreducible and
admissible at every finite place. The universe lift of its component at `v` has a
supercuspidal support `s`, and the datum of the class of `S` has the local support `s`, read
as labels, at `v` over the canonical package `F_v` identified with itself. -/
theorem exists_hasLocalSupercuspidalSupport_ofCuspidal {r : ℕ}
    (S : CuspidalOperatorRealization F r) (P₀ : CuspidalSpectralPresentation.{uF, uQ} S)
    (v : FinitePlace F) :
    letI := (CompletionPadic.padicField v).canonicalTopologicalData.topology
    letI := (CompletionPadic.padicField v).algebra
    ∃ (Q : CuspidalSpectralPresentation.{uF, uP} S)
      (s : Multiset
        ((CompletionPadic.padicField v).canonicalTopologicalData.CuspidalDatum.{max uF uR, uF})),
      (∀ v, (Q.localComponent v).IsIrreducible ∧ (Q.localComponent v).IsAdmissible) ∧
      (CompletionPadic.padicField v).canonicalTopologicalData.IsSupercuspidalSupport
        (SmoothRep.of (Q.localComponent v).representation
          (Q.localComponent v).isSmooth_canonical).universeLift.{uR} s ∧
      (ofCuspidal (PositiveRankCuspidalClass.ofFixedRank S.isoClass)).HasLocalSupercuspidalSupport.{uF,
          uP, uF, max uF uR} v rfl (CompletionPadic.padicField v) AlgEquiv.refl
        (s.map (Correspondence.supercuspidalSupportLabel (CompletionPadic.padicField v))) := by
  let K := CompletionPadic.padicField v
  let := K.canonicalTopologicalData.topology
  let := K.algebra
  obtain ⟨R, hR⟩ := cuspidalAllLocalIrreduciblePresentationExistence F r S P₀
  obtain ⟨Q, hQ⟩ : ∃ Q : CuspidalSpectralPresentation.{uF, uP} S,
      ∀ v, (Q.localComponent v).IsIrreducible ∧ (Q.localComponent v).IsAdmissible :=
    R.exists_small hR
  let π₀ : SmoothRep.{0, uF, uF} ℂ (GeneralLinear (r + 1) K.Carrier) :=
    SmoothRep.of (Q.localComponent v).representation (Q.localComponent v).isSmooth_canonical
  have hπI : π₀.universeLift.{uR}.IsIrreducible :=
    (isIrreducible_iff_of_equiv π₀.universeLiftEquiv.{uR}).mp (hQ v).1
  obtain ⟨s, hs⟩ := Aubert.SupportGrading.exists_isSupercuspidalSupport.{uF, uR}
    π₀.universeLift.{uR} hπI
  refine ⟨Q, s, hQ, hs, 1, fun _ => PositiveRankCuspidalClass.ofFixedRank S.isoClass,
    by simp [ofCuspidal], fun _ => π₀.universeLift.{uR},
    fun _ => s.map (Correspondence.supercuspidalSupportLabel K),
    fun _ => CuspidalOperatorRealization.IsoClass.hasPadicLocalComponent_universeLift S Q v,
    fun _ => ?_, (Fin.sum_univ_one (fun _ : Fin 1 =>
      s.map (Correspondence.supercuspidalSupportLabel K))).symm⟩
  rw [Correspondence.map_supercuspidalSupportDatum_map_supercuspidalSupportLabel]
  exact hs

end IsobaricData

end Langlands.Automorphic
