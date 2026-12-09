import Langlands.Automorphic.ConstantTerm
import Langlands.Global.AdelicUnipotentStrongApproximation

/-! # Cut representatives with small finite component

For the additive matrix quotient used in the average along a maximal block radical, one can
choose adelic representatives from a compact set subject to an arbitrary neighborhood constraint
on their finite components. In particular their archimedean components range over a compact set.
-/

noncomputable section

universe u

open Filter Set Topology Langlands.Automorphic Langlands.Global

namespace Langlands.Covering.GenuineAutomorphic

/-- Project the entries of an adelic cut matrix to the finite adeles. -/
def cutFinitePart {K : Type u} [Field K] [NumberField K] {a b : ℕ} :
    Matrix (Fin a) (Fin b) (Adeles K) →ₜ+ Matrix (Fin a) (Fin b) (FiniteAdeles K) where
  toFun X := X.map Prod.snd
  map_zero' := rfl
  map_add' _ _ := rfl
  continuous_toFun := continuous_id.matrix_map continuous_snd

/-- In the additive quotient for an `a × b` cut, every class has a representative in a single
compact set of adelic matrices whose finite components all belong to `V`. -/
theorem exists_compact_cut_representatives {K : Type u} [Field K] [NumberField K]
    [CompactSpace (AdeleQuotient K)] {a b : ℕ}
    {V : Set (Matrix (Fin a) (Fin b) (FiniteAdeles K))} (hV : V ∈ 𝓝 0) :
    ∃ C : Set (Matrix (Fin a) (Fin b) (Adeles K)), IsCompact C ∧
      (∀ X ∈ C, cutFinitePart X ∈ V) ∧
      ∀ q : Matrix (Fin a) (Fin b) (AdeleQuotient K), ∃ X ∈ C, matrixQuotientMap X = q := by
  classical
  let M (R : Type u) := Matrix (Fin a) (Fin b) R
  have : LocallyCompactSpace (Adeles K) := adelesLocallyCompact K
  have : LocallyCompactSpace (M (Adeles K)) :=
    inferInstanceAs (LocallyCompactSpace (Fin a → Fin b → Adeles K))
  obtain ⟨W, hWV, hWopen, hW0⟩ := mem_nhds_iff.mp hV
  let finite := cutFinitePart (K := K) (a := a) (b := b)
  have hd : DenseRange (fun R : M K => R.map (algebraMap K (FiniteAdeles K))) :=
    DenseRange.piMap fun _ : Fin a =>
      DenseRange.piMap fun _ : Fin b => AdelicGroupPoints.denseRange_finiteAdeles_algebraMap K
  have hrep (q : M (AdeleQuotient K)) :
      ∃ X : M (Adeles K), finite X ∈ W ∧ matrixQuotientMap X = q := by
    let X := matrixLift q
    let O := (fun Y : M (FiniteAdeles K) => Y + finite X) ⁻¹' W
    have hO : IsOpen O := hWopen.preimage (continuous_id.add continuous_const)
    have hne : O.Nonempty := ⟨-finite X, by
      change -finite X + finite X ∈ W
      rwa [neg_add_cancel]⟩
    obtain ⟨R, hR⟩ := hd.exists_mem_open hO hne
    refine ⟨R.map (diagonal K) + X, hR, ?_⟩
    rw [← matrixQuotientMap_matrixLift q]
    apply Matrix.ext
    intro i j
    change (QuotientAddGroup.mk (diagonal K (R i j) + X i j) : AdeleQuotient K) =
      QuotientAddGroup.mk (X i j)
    apply QuotientAddGroup.eq.mpr
    have hr : diagonal K (-(R i j)) ∈ principalAdeles K := ⟨-(R i j), rfl⟩
    convert hr using 1
    rw [map_neg]
    abel
  choose X hX hXq using hrep
  have hn (q : M (AdeleQuotient K)) : finite ⁻¹' W ∈ 𝓝 (X q) :=
    (hWopen.preimage finite.continuous).mem_nhds (hX q)
  choose C hCnh hCW hC using fun q => local_compact_nhds (hn q)
  let O (q : M (AdeleQuotient K)) := matrixQuotientMap '' interior (C q)
  have hO (q : M (AdeleQuotient K)) : IsOpen (O q) :=
    (isOpenQuotientMap_matrixQuotientMap (K := K) a b).isOpenMap _ isOpen_interior
  have hcover : (univ : Set (M (AdeleQuotient K))) ⊆ ⋃ q, O q := by
    intro q _
    exact mem_iUnion.mpr ⟨q, X q, mem_interior_iff_mem_nhds.mpr (hCnh q), hXq q⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover O hO hcover
  refine ⟨⋃ q ∈ T, C q, T.isCompact_biUnion (fun q _ => hC q), ?_, ?_⟩
  · intro Y hY
    obtain ⟨q, _, hYq⟩ := mem_iUnion₂.mp hY
    exact hWV (hCW q hYq)
  · intro q
    obtain ⟨q', hq', Y, hY, rfl⟩ := mem_iUnion₂.mp (hT (mem_univ q))
    exact ⟨Y, mem_iUnion₂.mpr ⟨q', hq', interior_subset hY⟩, rfl⟩

end Langlands.Covering.GenuineAutomorphic
