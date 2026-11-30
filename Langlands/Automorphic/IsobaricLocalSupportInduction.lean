import Langlands.Automorphic.IsobaricSupportLattice
import Langlands.Automorphic.PresentedLocalCategory
import Langlands.Representation.Induction.BlockEquivalence
import Langlands.Representation.Induction.BlockFieldTransport
import Langlands.VirtualRepresentation.Supercuspidal.CarrierTransport
import Langlands.VirtualRepresentation.Supercuspidal.UnitaryInductionSupport

/-!
# Local support from normalized induction factors

A presented irreducible local component given by normalized induction from
unitarizable supercuspidal factors has those factors as its support. Transport
through a completion isomorphism and a change of carrier universe preserves the
support's lattice class. Summing the attached supports over the cuspidal
occurrences of an isobaric datum gives its local support lattice element.
-/

noncomputable section

set_option autoImplicit false

universe uF uP uK uA uV

namespace Langlands.Automorphic.IsobaricData

open Langlands.Global Langlands.Global.CompletionPadic Langlands.Correspondence
open Langlands.VirtualRepresentation (generator)
open Langlands.VirtualRepresentation.PadicSupercuspidal

variable {F : Type uF} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
  {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p)

/-- After field and carrier transport, the actual induction factors attach to
the given cuspidal class with the corresponding full lattice support. -/
theorem exists_localSupport_of_normalizedInduction {v : FinitePlace F}
    (hp : residuePrime v = p)
    (α : letI := (padicFieldAt v hp).algebra
      K.Carrier ≃ₐ[Padic p] (padicFieldAt v hp).Carrier)
    {r : ℕ} (T : CuspidalOperatorRealization F r)
    (P : CuspidalSpectralPresentation.{uF, uP} T)
    (hirr : (P.localComponent v).IsIrreducible)
    (B : GeneralLinear.BlockShape (r + 1))
    (σ : letI := (padicFieldAt v hp).canonicalTopologicalData.topology
      ∀ i, GeneralLinear.SupercuspidalRep.{uF, uA}
        (F := (padicFieldAt v hp).Carrier) (n := B.size i))
    (hσ : letI := (padicFieldAt v hp).canonicalTopologicalData.topology
      ∀ i, IsUnitarizable (σ i).obj.representation)
    (e : letI := (padicFieldAt v hp).canonicalTopologicalData.topology
      letI := categoryLocalSpaceAddCommGroup (P.localComponent v)
      (P.localComponent v).representation.Equiv
        ((padicFieldAt v hp).canonicalTopologicalData.normalizedProductInduced B
          (fun i => (σ i).obj.representation))) :
    letI := K.canonicalTopologicalData.topology
    ∃ (ρ : SmoothRep.{0, uK, max uK uV} ℂ (GeneralLinear (r + 1) K.Carrier))
      (s : Multiset (Σ k : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K k.succPNat)),
      T.isoClass.HasPadicLocalComponent.{uF, uP, uK, max uK uV} v hp K α ρ ∧
      K.canonicalTopologicalData.IsSupercuspidalSupport ρ (s.map (supercuspidalSupportDatum K)) ∧
      localSupportLattice K s =
        carrierLatticeEquiv.{uK, uA, uV} K
          (latticeEquiv K (padicFieldAt v hp) α
            (includeUnitary (padicFieldAt v hp)
              ((padicFieldAt v hp).canonicalTopologicalData.unitaryInductionSupport B σ hσ))) := by
  subst p
  let J := padicField v
  let U := K.canonicalTopologicalData
  let V := J.canonicalTopologicalData
  let := J.algebra
  let := U.topology
  let := V.topology
  let := categoryLocalSpaceAddCommGroup (P.localComponent v)
  let f := continuous_algEquiv K J α
  let g := continuous_algEquiv J K α.symm
  let τ₀ : ∀ i, GeneralLinear.SupercuspidalRep.{uK, uA}
      (F := K.Carrier) (n := B.size i) :=
    fun i => (σ i).fieldPullback (σ := α.toRingEquiv) (hσ := f) (hσs := g)
  have hrep (i : Fin B.length) :
      ∃ A : GeneralLinear.SupercuspidalRep.{uK, uV}
          (F := K.Carrier) (n := B.size i),
        U.supercuspidalClassCarrierEquiv (B.size i) (τ₀ i).isoClass = A.isoClass := by
    obtain ⟨A, hA⟩ := Quotient.exists_rep
      (U.supercuspidalClassCarrierEquiv.{uK, uA, uV} (B.size i) (τ₀ i).isoClass)
    exact ⟨A, hA.symm⟩
  choose τ hτ using hrep
  let eBlock (i : Fin B.length) := ((U.supercuspidalClassCarrierEquiv_isoClass_eq_iff
    (B.size i) (τ₀ i) (τ i)).mp (hτ i)).some
  let ePull := SmoothRep.pullbackEquiv (GeneralLinear.fieldEquiv (r + 1) α.toRingEquiv f g) e
  let eInd := PadicField.canonicalNormalizedProductInducedFieldEquiv K J α B
    (fun i => (σ i).obj.representation)
  let eτ := U.normalizedProductInducedEquiv B eBlock
  let ρ := U.cuspidalProductInduced (U.blockCuspidalDatum B τ) B.sum_eq τ
  let eρ : Representation.Equiv ((P.localComponent v).representation.comp
        (GeneralLinear.fieldEquiv (r + 1) α.toRingEquiv f g).toMonoidHom)
      ρ.representation := ePull.trans (eInd.trans eτ)
  let s : Multiset (Σ k : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K k.succPNat) :=
    List.ofFn (fun i => (supportDatumEquiv K).symm (U.blockCuspidalDatum B τ i))
  have hs : s.map (supercuspidalSupportDatum K) = List.ofFn (U.blockCuspidalDatum B τ) := by
    have h (d : U.CuspidalDatum.{uV, uK}) :
        supercuspidalSupportDatum K ((supportDatumEquiv K).symm d) = d :=
      (supportDatumEquiv K).apply_symm_apply d
    simp only [s, Multiset.map_coe, List.map_ofFn, Function.comp_def, h]
  refine ⟨ρ, s, ⟨T, P, rfl, ⟨eρ⟩⟩, ?_, ?_⟩
  · have hρ : ρ.IsIrreducible := (isIrreducible_iff_of_equiv eρ).mp
      ((isIrreducible_comp_continuousMulEquiv_iff _
        (GeneralLinear.fieldEquiv (r + 1) α.toRingEquiv f g)).mpr hirr)
    rw [hs]
    exact ⟨B.length, U.blockCuspidalDatum B τ, rfl, B.sum_eq, τ, fun _ => rfl, hρ,
      SmoothRep.IsQuotient.isSubquotient
        ⟨CategoryTheory.CategoryStruct.id ρ, fun y => ⟨y, rfl⟩⟩⟩
  · let β : K.Carrier ≃ₐ[Padic (residuePrime v)] J.Carrier := α
    change U.supportLattice (s.map (supercuspidalSupportDatum K)) =
      carrierLatticeEquiv K (latticeEquiv K J β
        (VirtualRepresentation.Supercuspidal.includeUnitary J.Carrier
          (V.unitaryInductionSupport B σ hσ)))
    calc
      _ = U.supportLattice (List.ofFn (U.blockCuspidalDatum B τ)) :=
        congrArg U.supportLattice hs
      _ = carrierLatticeEquiv K (latticeEquiv K J β
            (V.supportLattice (List.ofFn (V.blockCuspidalDatum B σ)))) := by
        simp only [PadicField.TopologicalData.supportLattice, AddMonoidHom.comp_apply,
          Multiset.mapAddMonoidHom_apply, Multiset.coe_sumAddMonoidHom, Multiset.map_coe,
          List.map_ofFn, Multiset.sum_coe, List.sum_ofFn, Function.comp_apply, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        let b := V.cuspidalDatumBasisEquiv (V.blockCuspidalDatum B σ i)
        let b' := VirtualRepresentation.Supercuspidal.fieldBasisEquiv β.toRingEquiv
          (continuous_algEquiv K J β) (continuous_algEquiv J K β.symm) b
        have hb : latticeEquiv K J β (generator b) = generator b' :=
          VirtualRepresentation.Supercuspidal.fieldLatticeEquiv_generator
            β.toRingEquiv (continuous_algEquiv K J β) (continuous_algEquiv J K β.symm) b
        change generator (U.cuspidalDatumBasisEquiv (U.blockCuspidalDatum B τ i)) =
          carrierLatticeEquiv K (latticeEquiv K J β (generator b))
        calc
          _ = generator (carrierBasisEquiv K b') :=
            congrArg generator
              (congrArg (Sigma.mk (⟨B.size i, B.positive i⟩ : ℕ+)) (hτ i).symm)
          _ = carrierLatticeEquiv K (generator b') := (carrierLatticeEquiv_generator K b').symm
          _ = _ := congrArg (carrierLatticeEquiv K) hb.symm
      _ = _ := congrArg (fun x => carrierLatticeEquiv K (latticeEquiv K J β x))
        (V.includeUnitary_unitaryInductionSupport B σ hσ).symm

/-- Add the support lattices of a family of attached local components, indexed
by the occurrences of the corresponding global cuspidal classes. -/
theorem exists_localSupport_of_family {v : FinitePlace F}
    (hp : residuePrime v = p)
    (α : letI := (padicFieldAt v hp).algebra
      K.Carrier ≃ₐ[Padic p] (padicFieldAt v hp).Carrier)
    {b : ℕ} (a : Fin b → PositiveRankCuspidalClass F)
    (x : Fin b → VirtualRepresentation.PadicSupercuspidal.Lattice.{uK, uV} K)
    (h : letI := K.canonicalTopologicalData.topology
      ∀ i, ∃ (ρ : SmoothRep.{0, uK, max uK uV} ℂ (GeneralLinear (a i).rank K.Carrier))
        (s : Multiset (Σ k : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K k.succPNat)),
        (a i).2.HasPadicLocalComponent.{uF, uP, uK, max uK uV} v hp K α ρ ∧
        K.canonicalTopologicalData.IsSupercuspidalSupport ρ (s.map (supercuspidalSupportDatum K)) ∧
        localSupportLattice K s = x i) :
    ∃ s, HasLocalSupercuspidalSupport.{uF, uP, uK, uV} (Finset.univ.val.map a)
      v hp K α s ∧ localSupportLattice K s = ∑ i, x i := by
  let := K.canonicalTopologicalData.topology
  choose ρ t hρ ht hx using h
  refine ⟨∑ i, t i, ⟨b, a, rfl, ρ, t, hρ, ht, rfl⟩, ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => hx i

end Langlands.Automorphic.IsobaricData
