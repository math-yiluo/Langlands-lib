import Langlands.Automorphic.IsobaricSupportLattice
import Langlands.Representation.Induction.BlockFieldTransport
import Langlands.Representation.Tensor.SmoothSubquotients
import Langlands.Representation.Exponents.WeylBranchPiecesSubquotient
import Langlands.Representation.RankinSelberg.TemperedLFactorStatement
import Langlands.Representation.RankinSelberg.MultiplicativityStatement
import Langlands.Representation.Classification.SupercuspidalContragredientAux
import Langlands.Representation.RankinSelberg.SupercuspidalEulerFamily
import Langlands.Correspondence.SupercuspidalOperationRealization
import Langlands.VirtualRepresentation.Supercuspidal.FieldTransportOperations

/-! # Supercuspidal supports across an isomorphism of p-adic fields -/

noncomputable section

set_option autoImplicit false

universe uK uJ uV uW

namespace Langlands.RankinSelberg

open GeneralLinear Correspondence
open VirtualRepresentation.PadicSupercuspidal (continuous_algEquiv)

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p) (J : PadicField.{uJ} p)
  (α : K.Carrier ≃ₐ[Padic p] J.Carrier)

set_option maxHeartbeats 1600000 in
/-- Let `ρ` be a smooth representation of `GL_{t+1}(K)` with supercuspidal support `s`,
and `π` a representation of `GL_{t+1}(J)` whose pullback along `α : K ≃ J` is
equivalent to `ρ`. Then `π` is an irreducible component of a normalized product
`A₁ × ⋯ × A_k` of supercuspidal representations of `GL(J)` whose pullbacks along `α`
enumerate `s`. -/
theorem exists_irreducibleComponent_of_fieldEquiv_support {t : ℕ}
    (ρ : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uK, max uK uV} ℂ (GeneralLinear (t + 1) K.Carrier))
    (s : Multiset (Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K r.succPNat))
    (hs : K.canonicalTopologicalData.IsSupercuspidalSupport ρ
      (s.map (supercuspidalSupportDatum K)))
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (t + 1) J.Carrier) W)
    (e : letI := K.canonicalTopologicalData.topology
      letI := J.canonicalTopologicalData.topology
      Representation.Equiv (π.comp (GeneralLinear.fieldEquiv (t + 1) α.toRingEquiv
        (continuous_algEquiv K J α) (continuous_algEquiv J K α.symm)).toMonoidHom)
        ρ.representation) :
    letI := K.canonicalTopologicalData.topology
    letI := J.canonicalTopologicalData.topology
    ∃ (k : ℕ) (a : Fin k → Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K r.succPNat)
      (h : ∑ i, ((a i).1 + 1) = t + 1)
      (A : ∀ i, SupercuspidalRep.{uJ, uV} (F := J.Carrier) (n := (a i).1 + 1)),
      (List.ofFn a : Multiset _) = s ∧
      (∀ i, (SupercuspidalRep.fieldPullback (σ := α.toRingEquiv)
        (hσ := continuous_algEquiv K J α) (hσs := continuous_algEquiv J K α.symm)
          (A i)).isoClass = (a i).2) ∧
      IsIrreducibleComponent
        (J.canonicalNormalizedProductInduced (succBlockShape (fun i => (a i).1) h)
          (fun i => (A i).obj.representation)) π := by
  let := K.canonicalTopologicalData.topology
  let := J.canonicalTopologicalData.topology
  obtain ⟨k, ρ', hρ', h, Aρ, hA, hirr, hsub⟩ := hs
  obtain ⟨a, rfl⟩ : ∃ a : Fin k → Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K r.succPNat,
      ρ' = fun i => supercuspidalSupportDatum K (a i) :=
    ⟨fun i => (Automorphic.IsobaricData.supportDatumEquiv K).symm (ρ' i),
      funext fun i =>
        ((Automorphic.IsobaricData.supportDatumEquiv K).apply_symm_apply (ρ' i)).symm⟩
  have ha : (List.ofFn a : Multiset _) = s := by
    apply Multiset.map_injective (Automorphic.IsobaricData.supportDatumEquiv K).injective
    simp only [Multiset.map_coe, List.map_ofFn]
    exact hρ'
  let g := GeneralLinear.fieldEquiv (t + 1) α.toRingEquiv (continuous_algEquiv K J α)
    (continuous_algEquiv J K α.symm)
  let g' := GeneralLinear.fieldEquiv (t + 1) α.symm.toRingEquiv (continuous_algEquiv J K α.symm)
    (continuous_algEquiv K J α.symm.symm)
  let A : ∀ i, SupercuspidalRep.{uJ, uV} (F := J.Carrier) (n := (a i).1 + 1) := fun i =>
    SupercuspidalRep.fieldPullback (σ := α.symm.toRingEquiv)
      (hσ := continuous_algEquiv J K α.symm) (hσs := continuous_algEquiv K J α.symm.symm) (Aρ i)
  refine ⟨k, a, h, A, ha, fun i => ?_, ?_, ?_⟩
  · exact ((SupercuspidalRep.isoClass_eq_iff _ _).mpr
      ⟨SupercuspidalRep.fieldPullbackSymmIso α.symm.toRingEquiv
        (continuous_algEquiv J K α.symm) (continuous_algEquiv K J α.symm.symm) (Aρ i)⟩).trans
      (hA i)
  · exact (isIrreducible_comp_continuousMulEquiv_iff π g).mp
      ((Langlands.isIrreducible_iff_of_equiv e).mpr hirr)
  · have hπ : (π.comp g.toMonoidHom).comp g'.toMonoidHom = π := by
      ext x w
      change π (g (g.symm x)) w = π x w
      rw [ContinuousMulEquiv.apply_symm_apply]
    have h1 : WeylBranchPieces.IsSubquotient
        (K.canonicalNormalizedProductInduced (succBlockShape (fun i => (a i).1) h)
          (fun i => (Aρ i).obj.representation)) ρ.representation :=
      SmoothRep.isSubquotient_iff_representation.mp hsub
    have h2 : WeylBranchPieces.IsSubquotient
        ((K.canonicalNormalizedProductInduced (succBlockShape (fun i => (a i).1) h)
          (fun i => (Aρ i).obj.representation)).comp g'.toMonoidHom) π := by
      have h3 := (h1.of_equiv_right e.symm).comp g'.toMonoidHom
      rwa [hπ] at h3
    exact WeylBranchPieces.IsSubquotient.of_equiv_left
      (PadicField.canonicalNormalizedProductInducedFieldEquiv J K α.symm
        (succBlockShape (fun i => (a i).1) h) (fun i => (Aρ i).obj.representation)).symm h2

set_option maxHeartbeats 1600000 in
/-- Let `A`, `B` be supercuspidal representations of `GL_{r+1}(J)` and `GL_{n+1}(J)`,
and `x`, `y` the classes of their pullbacks along `α : K ≃ J`. Then `A` is equivalent
to the smooth contragredient of `B` (with equal ranks) exactly when the rank-tagged
class `(r, x)` is `(n, y^∨)`. -/
theorem isRankContragredient_iff_fieldPullback_eq_dual {r n : ℕ}
    (A : letI := J.canonicalTopologicalData.topology
      SupercuspidalRep.{uJ, uV} (F := J.Carrier) (n := r + 1))
    (B : letI := J.canonicalTopologicalData.topology
      SupercuspidalRep.{uJ, uV} (F := J.Carrier) (n := n + 1))
    (x : SupercuspidalAutomorphicClass.{uK, uV} K r.succPNat)
    (y : SupercuspidalAutomorphicClass.{uK, uV} K n.succPNat)
    (hx : letI := K.canonicalTopologicalData.topology
      letI := J.canonicalTopologicalData.topology
      (SupercuspidalRep.fieldPullback (σ := α.toRingEquiv)
        (hσ := continuous_algEquiv K J α) (hσs := continuous_algEquiv J K α.symm) A).isoClass =
        x)
    (hy : letI := K.canonicalTopologicalData.topology
      letI := J.canonicalTopologicalData.topology
      (SupercuspidalRep.fieldPullback (σ := α.toRingEquiv)
        (hσ := continuous_algEquiv K J α) (hσs := continuous_algEquiv J K α.symm) B).isoClass =
        y) :
    letI := K.canonicalTopologicalData.topology
    letI := J.canonicalTopologicalData.topology
    IsRankContragredient (F := J) A.obj.representation B.obj.representation ↔
      (⟨r, x⟩ : Σ m : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K m.succPNat) =
        ⟨n, supercuspidalDual K y⟩ := by
  let := K.canonicalTopologicalData.topology
  let := J.canonicalTopologicalData.topology
  have := K.canonicalTopologicalData.generalLinearTopologicalGroup (n + 1)
  have := J.canonicalTopologicalData.generalLinearTopologicalGroup (n + 1)
  have := J.canonicalTopologicalData.generalLinearTopologicalGroup (r + 1)
  subst hx hy
  -- pullback along `α` carries the `J`-contragredient of `B` to the dual of its pullback
  have hcomm := GeneralLinear.SupercuspidalClass.fieldPullback_contragredient
    α.toRingEquiv (continuous_algEquiv K J α) (continuous_algEquiv J K α.symm)
    (compactOpen_cofinal K K.canonicalTopologicalData (n + 1))
    (K.canonicalTopologicalData.supercuspidalContragredientClosed
      GeneralLinear.supercuspidalContragredient (n + 1))
    (compactOpen_cofinal J J.canonicalTopologicalData (n + 1))
    (J.canonicalTopologicalData.supercuspidalContragredientClosed
      GeneralLinear.supercuspidalContragredient (n + 1)) B.isoClass
  constructor
  · rintro ⟨h, he⟩
    subst h
    obtain ⟨e⟩ := he
    have hAB : SupercuspidalClass.contragredient
        (compactOpen_cofinal J J.canonicalTopologicalData (r + 1))
        (J.canonicalTopologicalData.supercuspidalContragredientClosed
          GeneralLinear.supercuspidalContragredient (r + 1)) B.isoClass = A.isoClass :=
      (SupercuspidalClass.contragredient_isoClass_eq_isoClass_iff _ _ B A).mpr ⟨e.symm⟩
    refine congrArg (Sigma.mk r) ?_
    exact (congrArg (SupercuspidalClass.fieldPullback α.toRingEquiv (continuous_algEquiv K J α)
      (continuous_algEquiv J K α.symm)) hAB.symm).trans hcomm
  · intro h
    have hr : r = n := congrArg Sigma.fst h
    subst hr
    have he : SupercuspidalClass.fieldPullback α.toRingEquiv (continuous_algEquiv K J α)
        (continuous_algEquiv J K α.symm) A.isoClass =
      SupercuspidalClass.fieldPullback α.toRingEquiv (continuous_algEquiv K J α)
        (continuous_algEquiv J K α.symm) (SupercuspidalClass.contragredient
          (compactOpen_cofinal J J.canonicalTopologicalData (r + 1))
          (J.canonicalTopologicalData.supercuspidalContragredientClosed
            GeneralLinear.supercuspidalContragredient (r + 1)) B.isoClass) :=
      (eq_of_heq (Sigma.mk.inj_iff.mp h).2).trans hcomm.symm
    obtain ⟨e⟩ := (SupercuspidalClass.contragredient_isoClass_eq_isoClass_iff _ _ B A).mp
      ((SupercuspidalClass.fieldPullbackEquiv α.toRingEquiv (continuous_algEquiv K J α)
        (continuous_algEquiv J K α.symm) (r + 1)).injective he).symm
    exact ⟨rfl, ⟨e.symm⟩⟩

end Langlands.RankinSelberg
