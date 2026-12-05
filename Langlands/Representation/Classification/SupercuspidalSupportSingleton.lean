import Langlands.Representation.Classification.SegmentSocleDerivativesProof
import Langlands.Representation.Classification.SingletonSegmentSocle
import Langlands.Representation.Classification.LeftCuspidalDerivative.Segments
import Langlands.Representation.Classification.SupercuspidalSupportUniquenessProof

/-! # Supercuspidal supports with one member -/

noncomputable section

universe uF uV

set_option autoImplicit false

namespace Langlands.PadicField.TopologicalData

open GeneralLinear

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

variable {T} in
/-- A representation with a supercuspidal support is irreducible. -/
theorem IsSupercuspidalSupport.isIrreducible {n : ℕ}
    {π : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {s : Multiset (CuspidalDatum.{uV, uF} T)} (h : T.IsSupercuspidalSupport π s) :
    letI := T.topology; π.IsIrreducible := by
  obtain ⟨_, _, _, _, _, _, hI, _⟩ := h
  exact hI

/-- An irreducible representation whose supercuspidal support has a single member is
supercuspidal: it is an irreducible subquotient of the product of one supercuspidal
representative, which is irreducible, hence isomorphic to that representative. -/
theorem isSupercuspidal_of_isSupercuspidalSupport_singleton {n : ℕ}
    {π : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {d : CuspidalDatum.{uV, uF} T} (h : T.IsSupercuspidalSupport π {d}) :
    letI := T.topology; GeneralLinear.IsSupercuspidal π.representation := by
  let := T.topology
  obtain ⟨k, ρ, hρ, hsum, A, -, hπ, hsub⟩ := h
  have hk : k = 1 := by simpa using congrArg Multiset.card hρ
  subst hk
  let B := T.cuspidalShape ρ hsum
  have hB : B.length = 1 := rfl
  let e₂ := T.singleBlockNormalizedProductEquiv B hB (fun i => (A i).obj.representation)
    (fun i => (A i).obj.isSmooth) (0 : Fin 1)
  let e₃ := T.castRankEquiv (B.singleBlock_size hB (0 : Fin 1)) (A 0).obj
  let X := T.cuspidalProductInduced ρ hsum A
  let e : X.representation.Equiv
      (T.castRank (B.singleBlock_size hB (0 : Fin 1)) (A 0).obj).representation :=
    e₂.trans e₃
  have hXI : X.IsIrreducible :=
    (isIrreducible_iff_of_equiv e).mpr
      (T.isIrreducible_castRank _ (A 0).obj (A 0).property.1)
  have hXS : GeneralLinear.IsSupercuspidal X.representation :=
    isSupercuspidal_of_equiv e.symm
      (Classification.SegmentSocleDerivativesProof.isSupercuspidal_castRank
        T _ (A 0).obj (A 0).property.2)
  obtain ⟨f⟩ := Classification.LeftCuspidalDerivative.nonempty_equiv_of_isSubquotient_irreducible
    F T X π hXI hπ hsub
  exact isSupercuspidal_of_equiv f hXS

/-- An irreducible supercuspidal representation of `GL_n`, `n > 0`, has a supercuspidal
support with a single member, and by uniqueness of supports every supercuspidal support of
it has exactly one member. -/
theorem card_eq_one_of_isSupercuspidalSupport_of_isSupercuspidal {n : ℕ} (hn : 0 < n)
    {π : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    (hπ : letI := T.topology; π.IsIrreducible)
    (hsc : letI := T.topology; GeneralLinear.IsSupercuspidal π.representation)
    {s : Multiset (CuspidalDatum.{max uF uV, uF} T)} (hs : T.IsSupercuspidalSupport π s) :
    Multiset.card s = 1 := by
  let := T.topology
  let A : SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := n) := ⟨π, hπ, hsc⟩
  have hd := Classification.SegmentSocleDerivativesProof.isSupercuspidalSupport_singleton
    T hn rfl A π hπ (Representation.Equiv.refl π.representation)
  rw [glSupercuspidalSupportUniqueness.{max uF uV, uF} p F T n hn π hπ s _ hs hd]
  rfl

end Langlands.PadicField.TopologicalData
