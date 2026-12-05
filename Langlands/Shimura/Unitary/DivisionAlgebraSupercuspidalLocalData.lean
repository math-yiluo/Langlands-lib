import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalTransferRelations
import Langlands.JacquetLanglands.JacquetLanglandsPairTransport
import Langlands.TraceFormula.DivisionLocalChartTopology
import Langlands.TraceFormula.TwoPlaceBaseSummand
import Langlands.Global.AdelicGroupDiscreteSpectrumReduction

/-! # Local data of a summand of the supercuspidal division class

For a closed subrepresentation `T` of the canonical quotient `L²` of the unit group of a central
algebra `A` over a number field:

* `isJacquetLanglandsPair_of_isDivisionLocalTransfer`: the local transfer relation at a division
  place gives a Jacquet–Langlands pair in the chart of any local model `Δ` of `E_v ⊗ A`;
* `norm_eq_one_of_isFiniteConstituent`: an element of a local group acting by a scalar on a
  finite constituent of `T` acts by a scalar of absolute value one;
* `starProjection_injective_of_ne_zero` and `le_of_starProjection_eq_zero`: projections of a
  closed irreducible invariant subspace onto the members of a Hilbert sum;
* `exists_equiv_of_isFiniteConstituent`: a finite constituent of `T` is equivalent to the local
  component of every summand of a Hilbert sum onto which the projection is injective on `T`;
* `isFiniteConstituent_of_starProjection_ne_zero` and `exists_isFiniteConstituent`: a closed
  irreducible `T` has the components of such a summand as finite constituents, hence a finite
  constituent at every finite place.

See the paired Markdown. -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open Langlands.Automorphic Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Shimura.FiniteUnitary
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Shimura.HarrisClozel

section Chart

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A]

/-- The chart of a local model is the unit map of the algebra chart after the identification of
the local points with the units of `E_v ⊗ A`. -/
theorem finiteAlgebraLocalChartContinuousEquiv_apply (v : Langlands.Global.FinitePlace E)
    {B : Type} [Ring B] [Algebra (FiniteCompletion E v) B] [TopologicalSpace B]
    [IsModuleTopology (FiniteCompletion E v) B]
    (t : FiniteCompletion E v ⊗[E] A ≃ₐ[FiniteCompletion E v] B)
    (x : PlaceGroupPoints E (divisionGroup (E := E) (A := A)) (.inr v)) :
    Langlands.TraceFormula.finiteAlgebraLocalChartContinuousEquiv E A v t x =
      Units.mapEquiv t.toRingEquiv.toMulEquiv
        (Langlands.TraceFormula.finiteAlgebraPlaceUnitEquiv E A v x) :=
  rfl

set_option maxHeartbeats 1600000 in
/-- **The local transfer in a chosen chart.** If the component `τ` at the division place `v` is
in the relation `IsDivisionLocalTransfer` with `π`, then for every local model `Δ` of
`E_v ⊗ A` with chart `t`, `π` and `τ` transported to `Δˣ` form a Jacquet–Langlands pair. -/
theorem isJacquetLanglandsPair_of_isDivisionLocalTransfer {r : ℕ}
    (v : Langlands.Global.FinitePlace E) {X Y : ModuleCat ℂ}
    {π : Representation ℂ (FiniteLocalGL E (r + 1) v) X}
    {τ : Representation ℂ (PlaceGroupPoints E (divisionGroup (E := E) (A := A)) (.inr v)) Y}
    (h : IsDivisionLocalTransfer (A := A) v X π Y τ)
    (Δ : Type) [DivisionRing Δ] [Algebra (FiniteCompletion E v) Δ]
    [FiniteDimensional (FiniteCompletion E v) Δ] [Algebra.IsCentral (FiniteCompletion E v) Δ]
    [TopologicalSpace Δ] [IsModuleTopology (FiniteCompletion E v) Δ]
    (t : FiniteCompletion E v ⊗[E] A ≃ₐ[FiniteCompletion E v] Δ) :
    letI : ValuativeRel (FiniteCompletion E v) := (CompletionPadic.topologicalData v).valuativeRel
    haveI : IsNonarchimedeanLocalField (FiniteCompletion E v) :=
      (CompletionPadic.topologicalData v).localField
    haveI : CharZero (FiniteCompletion E v) := Algebra.charZero_of_charZero E _
    JacquetLanglands.IsJacquetLanglandsPair (FiniteCompletion E v) Δ (r + 1) π
      (τ.comp (Langlands.TraceFormula.finiteAlgebraLocalChartContinuousEquiv E A v t).symm.toMonoidHom) := by
  let : ValuativeRel (FiniteCompletion E v) := (CompletionPadic.topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField (FiniteCompletion E v) :=
    (CompletionPadic.topologicalData v).localField
  have : CharZero (FiniteCompletion E v) := Algebra.charZero_of_charZero E _
  obtain ⟨Δ', dr, alg, hfd, hcen, t', hpair⟩ := h
  let : DivisionRing Δ' := dr
  let : Algebra (FiniteCompletion E v) Δ' := alg
  have : FiniteDimensional (FiniteCompletion E v) Δ' := hfd
  have : Algebra.IsCentral (FiniteCompletion E v) Δ' := hcen
  let : TopologicalSpace Δ' := moduleTopology (FiniteCompletion E v) Δ'
  have : IsModuleTopology (FiniteCompletion E v) Δ' := ⟨rfl⟩
  let φ : Δ ≃ₐ[FiniteCompletion E v] Δ' := t.symm.trans t'
  have hpair' : JacquetLanglands.IsJacquetLanglandsPair (FiniteCompletion E v) Δ' (r + 1) π
      (τ.comp (((Langlands.TraceFormula.finiteAlgebraPlaceUnitEquiv E A v).trans
        (Units.mapEquiv t'.toRingEquiv.toMulEquiv)).symm.toMonoidHom)) := hpair
  have h := hpair'.comp_algEquiv φ
  have heq : (τ.comp (((Langlands.TraceFormula.finiteAlgebraPlaceUnitEquiv E A v).trans
        (Units.mapEquiv t'.toRingEquiv.toMulEquiv)).symm.toMonoidHom)).comp
        (JacquetLanglands.unitsContinuousMulEquivOfAlgEquiv φ).toMonoidHom =
      τ.comp (Langlands.TraceFormula.finiteAlgebraLocalChartContinuousEquiv E A v t).symm.toMonoidHom := by
    ext y : 1
    change τ _ = τ _
    congr 1
    apply (Langlands.TraceFormula.finiteAlgebraLocalChartContinuousEquiv E A v t).injective
    rw [finiteAlgebraLocalChartContinuousEquiv_apply v t]
    change Units.mapEquiv t.toRingEquiv.toMulEquiv
        (Langlands.TraceFormula.finiteAlgebraPlaceUnitEquiv E A v
          ((Langlands.TraceFormula.finiteAlgebraPlaceUnitEquiv E A v).symm
            ((Units.mapEquiv t'.toRingEquiv.toMulEquiv).symm
              (JacquetLanglands.unitsContinuousMulEquivOfAlgEquiv φ y)))) =
      Langlands.TraceFormula.finiteAlgebraLocalChartContinuousEquiv E A v t
        ((Langlands.TraceFormula.finiteAlgebraLocalChartContinuousEquiv E A v t).symm y)
    rw [MulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]
    apply Units.ext
    change t (t'.symm (t' (t.symm (y : Δ)))) = (y : Δ)
    rw [AlgEquiv.symm_apply_apply, AlgEquiv.apply_symm_apply]
  rw [heq] at h
  exact h

end Chart

section Unitary

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- **Unitary scalars on a finite constituent.** If an element of the local group at a finite
place acts by the scalar `c` on a nonzero vector of a finite constituent of a closed
subrepresentation of the canonical quotient `L²`, then `‖c‖ = 1`. -/
theorem norm_eq_one_of_isFiniteConstituent (hG : IsConnectedReductive G)
    {T : Subrepresentation (canonicalL2RightAction F G centralSplitTorusCharacter hG)}
    {v : Langlands.Global.FinitePlace F} {Y : ModuleCat.{0} ℂ}
    {τ : Representation ℂ (PlaceGroupPoints F G (.inr v)) Y}
    (hT : IsFiniteConstituent T.toRepresentation v Y τ) (g : PlaceGroupPoints F G (.inr v))
    (c : ℂ) (w : Y) (hw : w ≠ 0) (hgw : τ g w = c • w) : ‖c‖ = 1 := by
  obtain ⟨-, -, f, hf⟩ := hT
  have hfw : f w ≠ 0 := fun h0 => hw (hf (h0.trans (map_zero f).symm))
  have h1 : f (τ g w) = T.toRepresentation (AdelicGroupPoints.ofPlace F G (.inr v) g) (f w) :=
    LinearMap.congr_fun (f.isIntertwining' g) w
  rw [hgw, map_smul] at h1
  have h2 : ‖((c • f w : T.toSubmodule) : Lp ℂ 2 (canonicalMeasure F G))‖ =
      ‖(f w : Lp ℂ 2 (canonicalMeasure F G))‖ := by
    rw [h1]
    exact norm_canonicalL2RightAction hG _ _
  have hne : ‖(f w : Lp ℂ 2 (canonicalMeasure F G))‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    exact fun h0 => hfw (Subtype.ext h0)
  change ‖c • (f w : Lp ℂ 2 (canonicalMeasure F G))‖ = _ at h2
  rw [norm_smul] at h2
  exact (mul_eq_right₀ hne).mp h2

end Unitary

section Projection

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)

/-- The orthogonal projection onto an invariant closed subspace `W` of a closed irreducible
invariant subspace `P` is injective on `P` as soon as it does not vanish on `P`. -/
theorem starProjection_injective_of_ne_zero
    (W : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))) [CompleteSpace W]
    (hWinv : ∀ g x, x ∈ W → canonicalL2RightAction F G centralSplitTorusCharacter hG g x ∈ W)
    (P : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G)))
    (hPc : IsClosed (P : Set (Lp ℂ 2 (canonicalMeasure F G))))
    (hPinv : ∀ g x, x ∈ P → canonicalL2RightAction F G centralSplitTorusCharacter hG g x ∈ P)
    (hPirr : ∀ Q : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G)), Q ≤ P →
      IsClosed (Q : Set (Lp ℂ 2 (canonicalMeasure F G))) →
      (∀ g x, x ∈ Q → canonicalL2RightAction F G centralSplitTorusCharacter hG g x ∈ Q) →
        Q = ⊥ ∨ Q = P)
    {x₀ : Lp ℂ 2 (canonicalMeasure F G)} (hx₀ : x₀ ∈ P) (hx₀W : W.starProjection x₀ ≠ 0) :
    ∀ x ∈ P, W.starProjection x = 0 → x = 0 := by
  let K : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G)) :=
    P ⊓ LinearMap.ker ((W.starProjection :
      Lp ℂ 2 (canonicalMeasure F G) →L[ℂ] _).toLinearMap)
  have hKc : IsClosed (K : Set (Lp ℂ 2 (canonicalMeasure F G))) :=
    hPc.inter W.starProjection.isClosed_ker
  have hKinv : ∀ g y, y ∈ K →
      canonicalL2RightAction F G centralSplitTorusCharacter hG g y ∈ K := by
    rintro g y ⟨hyP, hy⟩
    refine ⟨hPinv g y hyP, ?_⟩
    change W.starProjection _ = 0
    rw [starProjection_canonicalL2RightAction hG W (fun g x hx => hWinv g x hx) g y]
    change _ = (0 : Lp ℂ 2 (canonicalMeasure F G)) at hy
    rw [show W.starProjection y = 0 from hy, map_zero]
  rcases hPirr K inf_le_left hKc hKinv with hK | hK
  · intro y hyP hy
    have hyK : y ∈ K := ⟨hyP, hy⟩
    rw [hK] at hyK
    exact hyK
  · exfalso
    have hxK : x₀ ∈ K := hK ▸ hx₀
    exact hx₀W hxK.2

/-- In a Hilbert sum, a subspace on which the projections onto all members but `W i₀` vanish
lies in `W i₀`. -/
theorem le_of_starProjection_eq_zero {I : Type} (W : I → Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G)))
    [∀ i, CompleteSpace (W i)]
    (hW : IsHilbertSum ℂ (fun i => W i) (fun i => (W i).subtypeₗᵢ))
    (P : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))) (i₀ : I)
    (h : ∀ i, i ≠ i₀ → ∀ x ∈ P, (W i).starProjection x = 0) : P ≤ W i₀ := by
  classical
  intro x hx
  by_contra hxW
  have hy : x - (W i₀).starProjection x ≠ 0 := by
    intro h0
    apply hxW
    rw [sub_eq_zero.mp h0]
    exact (W i₀).starProjection_apply_mem x
  obtain ⟨i, hi⟩ := Langlands.TraceFormula.exists_starProjection_ne_zero_of_isHilbertSum W hW hy
  apply hi
  rw [map_sub]
  by_cases hii : i = i₀
  · subst hii
    rw [Submodule.starProjection_eq_self_iff.mpr ((W i).starProjection_apply_mem x), sub_self]
  · rw [h i hii x hx, zero_sub, neg_eq_zero]
    have h0 := DFunLike.congr_fun
      ((hW.OrthogonalFamily.isOrtho hii).starProjection_comp_starProjection) x
    exact h0


/-- A finite constituent of a closed subrepresentation `T` is equivalent to the local component
of every summand of a family onto which the orthogonal projection is injective on `T`. -/
theorem exists_equiv_of_isFiniteConstituent [∀ v : Langlands.Global.FinitePlace F,
      TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
    {U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v))}
    {hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v)))}
    {μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v))}
    [∀ v, (μp v).IsHaarMeasure] {μinf : Measure (InfiniteAdelicGroupPoints F G)}
    {I : Type} (W : I → Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))) [∀ i, CompleteSpace (W i)]
    (hWinv : ∀ i g x, x ∈ W i → canonicalL2RightAction F G centralSplitTorusCharacter hG g x ∈ W i)
    {T : Subrepresentation (canonicalL2RightAction F G centralSplitTorusCharacter hG)} (i : I)
    (hinj : ∀ x ∈ T.toSubmodule, (W i).starProjection x = 0 → x = 0)
    (D : Langlands.TraceFormula.SummandFactorization hG U hU μp μinf (W i))
    {v : Langlands.Global.FinitePlace F} {Y : ModuleCat.{0} ℂ}
    {τ : Representation ℂ (PlaceGroupPoints F G (.inr v)) Y}
    (hT : IsFiniteConstituent T.toRepresentation v Y τ) :
    Nonempty (Representation.Equiv τ (D.ρ v)) := by
  obtain ⟨hirr, hadm, f, hf⟩ := hT
  let j : Y →ₗ[ℂ] Lp ℂ 2 (canonicalMeasure F G) := T.toSubmodule.subtype ∘ₗ f.toLinearMap
  have hj0 : j ≠ 0 := by
    let := hirr
    let : Nontrivial Y :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ (PlaceGroupPoints F G (.inr v))) τ.asModule
    obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    intro h0
    apply hy
    apply hf
    apply Subtype.ext
    change j y = _
    rw [h0, map_zero]
    rfl
  have hjP : LinearMap.range j ≤ T.toSubmodule := by
    rintro _ ⟨y, rfl⟩
    exact (f y).2
  have hj : ∀ g x, j (τ g x) = canonicalL2RightAction F G centralSplitTorusCharacter hG
      (AdelicGroupPoints.ofPlace F G (.inr v) g) (j x) := fun g x =>
    congrArg Subtype.val (LinearMap.congr_fun (f.isIntertwining' g) x)
  obtain ⟨e, he⟩ := Langlands.TraceFormula.SummandFactorization.exists_equiv_of_embedding
    (V := ↑Y) hG W hWinv T.toSubmodule i hinj D v τ hadm.1 hirr j hj0 hjP hj
  exact ⟨Representation.Equiv.mk e fun g => LinearMap.ext fun x => he g x⟩


/-- **Finite constituents at every place.** A nonzero closed irreducible subrepresentation `T`
of the canonical quotient `L²` has, at every finite place, the local component of every member
of a Hilbert sum family onto which it projects nontrivially as a finite constituent: the
projection onto `T` of the embedding of that component is injective. -/
theorem isFiniteConstituent_of_starProjection_ne_zero [∀ v : Langlands.Global.FinitePlace F,
      TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
    {U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v))}
    {hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v)))}
    {μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v))}
    [∀ v, (μp v).IsHaarMeasure] {μinf : Measure (InfiniteAdelicGroupPoints F G)}
    (W : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))) [CompleteSpace W]
    (hW : Langlands.Analysis.IsIrreducibleSubrepresentation
      (canonicalL2RightAction F G centralSplitTorusCharacter hG) W)
    (D : Langlands.TraceFormula.SummandFactorization hG U hU μp μinf W)
    (T : Subrepresentation (canonicalL2RightAction F G centralSplitTorusCharacter hG))
    (hTc : IsClosed (T.toSubmodule : Set (Lp ℂ 2 (canonicalMeasure F G))))
    (hTW : ∀ x ∈ T.toSubmodule, W.starProjection x = 0 → x = 0) (hT0 : T.toSubmodule ≠ ⊥)
    (p : Langlands.Global.FinitePlace F) :
    IsFiniteConstituent T.toRepresentation p (ModuleCat.of ℂ (D.V p)) (D.ρ p) := by
  have : CompleteSpace T.toSubmodule := hTc.completeSpace_coe
  have hTinv : ∀ (g : AdelicGroupPoints F G), ∀ x ∈ T.toSubmodule,
      canonicalL2RightAction F G centralSplitTorusCharacter hG g x ∈ T.toSubmodule :=
    fun g x hx => T.apply_mem_toSubmodule g hx
  obtain ⟨j₀, hj₀0, hj₀W, hj₀⟩ := D.embedding p
  -- the projection onto `T` of the embedding
  let f₀ : D.V p →ₗ[ℂ] T.toSubmodule :=
    { toFun := fun x => ⟨T.toSubmodule.starProjection (j₀ x),
        T.toSubmodule.starProjection_apply_mem _⟩
      map_add' := fun x y => Subtype.ext (by simp only [map_add]; rfl)
      map_smul' := fun c x => Subtype.ext (by simp only [map_smul]; rfl) }
  have hf₀ : ∀ (y : PlaceGroupPoints F G (.inr p)) (x : D.V p),
      f₀ (D.ρ p y x) = (T.toRepresentation.comp (AdelicGroupPoints.ofPlace F G (.inr p))) y
        (f₀ x) := by
    intro y x
    apply Subtype.ext
    change T.toSubmodule.starProjection (j₀ (D.ρ p y x)) =
      canonicalL2RightAction F G centralSplitTorusCharacter hG
        (AdelicGroupPoints.ofPlace F G (.inr p) y) (T.toSubmodule.starProjection (j₀ x))
    rw [hj₀]
    exact starProjection_canonicalL2RightAction hG T.toSubmodule hTinv _ _
  let f : (D.ρ p).IntertwiningMap (T.toRepresentation.comp
      (AdelicGroupPoints.ofPlace F G (.inr p))) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap (D.ρ p) _ f₀ hf₀
  -- the projection is not zero
  have hfne : f ≠ 0 := by
    intro hf0
    have hzero : ∀ x, T.toSubmodule.starProjection (j₀ x) = 0 := fun x =>
      congrArg Subtype.val (congrArg (fun φ : (D.ρ p).IntertwiningMap _ => φ x) hf0)
    let K : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G)) :=
      W ⊓ LinearMap.ker ((T.toSubmodule.starProjection :
        Lp ℂ 2 (canonicalMeasure F G) →L[ℂ] _).toLinearMap)
    have hKc : IsClosed (K : Set (Lp ℂ 2 (canonicalMeasure F G))) :=
      hW.1.inter T.toSubmodule.starProjection.isClosed_ker
    have hKinv : ∀ (g : AdelicGroupPoints F G), ∀ y ∈ K,
        canonicalL2RightAction F G centralSplitTorusCharacter hG g y ∈ K := by
      rintro g y ⟨hyW, hy⟩
      refine ⟨hW.2.2.1 g y hyW, ?_⟩
      change T.toSubmodule.starProjection _ = 0
      rw [starProjection_canonicalL2RightAction hG T.toSubmodule hTinv g y]
      change _ = (0 : Lp ℂ 2 (canonicalMeasure F G)) at hy
      rw [show T.toSubmodule.starProjection y = 0 from hy, map_zero]
    obtain ⟨x₀, hx₀⟩ : ∃ x, j₀ x ≠ 0 := by
      by_contra! h
      exact hj₀0 (LinearMap.ext h)
    have hKW : K = W := by
      rcases hW.2.2.2 K inf_le_left hKc hKinv with h | h
      · exfalso
        have hmem : j₀ x₀ ∈ K := ⟨hj₀W ⟨x₀, rfl⟩, hzero x₀⟩
        rw [h] at hmem
        exact hx₀ hmem
      · exact h
    apply hT0
    rw [Submodule.eq_bot_iff]
    intro t ht
    apply hTW t ht
    rw [Submodule.starProjection_apply_eq_zero_iff]
    intro w hw
    have hwK : w ∈ K := hKW ▸ hw
    have hwT : T.toSubmodule.starProjection w = 0 := hwK.2
    rw [Submodule.starProjection_apply_eq_zero_iff] at hwT
    exact inner_eq_zero_symm.mp (hwT t ht)
  -- hence injective
  have : (D.ρ p).IsIrreducible := D.irreducible p
  have hinj : Function.Injective f :=
    (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hfne
  exact ⟨D.irreducible p, D.admissible p, f, hinj⟩


/-- **Finite constituents of a closed irreducible subrepresentation.** In the presence of a
Hilbert sum family of irreducible summands with factorization data, a closed irreducible
subrepresentation of the canonical quotient `L²` has an irreducible admissible finite
constituent at every finite place. -/
theorem exists_isFiniteConstituent [∀ v : Langlands.Global.FinitePlace F,
      TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
    {U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v))}
    {hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v)))}
    {μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v))}
    [∀ v, (μp v).IsHaarMeasure] {μinf : Measure (InfiniteAdelicGroupPoints F G)}
    {I : Type} (W : I → Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))) [∀ i, CompleteSpace (W i)]
    (hsum : IsHilbertSum ℂ (fun i => W i) (fun i => (W i).subtypeₗᵢ))
    (hirr : ∀ i, Langlands.Analysis.IsIrreducibleSubrepresentation
      (canonicalL2RightAction F G centralSplitTorusCharacter hG) (W i))
    (D : ∀ i, Langlands.TraceFormula.SummandFactorization hG U hU μp μinf (W i))
    (T : Subrepresentation (canonicalL2RightAction F G centralSplitTorusCharacter hG))
    (hT : IsClosedIrreducible T) (p : Langlands.Global.FinitePlace F) :
    ∃ (Z : ModuleCat.{0} ℂ) (ζ : Representation ℂ (PlaceGroupPoints F G (.inr p)) Z),
      IsFiniteConstituent T.toRepresentation p Z ζ := by
  obtain ⟨hT0, hTc, hTirr⟩ := hT
  obtain ⟨i, hi⟩ := Langlands.TraceFormula.exists_summand_starProjection_injective hG W hsum
    (fun i g x hx => (hirr i).2.2.1 g x hx) T.toSubmodule hT0 hTc
    (fun g x hx => T.apply_mem_toSubmodule g hx)
    (fun Q hQ hQc hQinv => hTirr ⟨Q, fun g x hx => hQinv g x hx⟩ hQ hQc)
  exact ⟨_, _, isFiniteConstituent_of_starProjection_ne_zero hG (W i) (hirr i) (D i) T hTc hi
    hT0 p⟩

end Projection

end Langlands.Shimura.HarrisClozel
