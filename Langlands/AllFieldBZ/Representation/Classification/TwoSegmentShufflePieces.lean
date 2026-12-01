import Langlands.AllFieldBZ.Representation.Classification.TwoSegmentSocleShuffleJacquetStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentFullJacquetAssembly
import Langlands.AllFieldBZ.Representation.Classification.SegmentFullJacquetStatement
import Langlands.AllFieldBZ.Representation.Classification.UniformRefinementLeviTransport
import Langlands.AllFieldBZ.Representation.Geometric.WholeLeviPieceTransport
import Langlands.Representation.Classification.SegmentSocleJacquetReduction
import Langlands.Representation.Parabolic.LocalFieldRefinedJacquetTensorProof

/-! The surviving geometric pieces for two segment socles. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AllFieldBZ.Classification.TwoSegmentShuffle

open Langlands.GeneralLinear Langlands.Geometric Langlands.CuspidalSupport CategoryTheory
open LocalFieldPackage.TopologicalData
open Langlands.AllFieldBZ.Classification.SegmentFullJacquet (twistedFactor)
open Langlands.Classification.SegmentSocleJacquetReduction (eq_uniform_of_size_eq)
open Langlands.AllFieldBZ.Geometric (wholeLeviGeometricPieceEquiv)

universe uF uV

variable (F : LocalFieldPackage.{uF}) (T : F.TopologicalData)

/-- An actual increasing segment factor is isomorphic to the corresponding
twist of a representative of its cuspidal line. -/
theorem nonempty_cast_segmentFactor_iso
    {ρ : CuspidalDatum.{uV,uF} T}
    (A : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := ρ.rank))
    (hA : ρ.IsRepresentedBy A) (a : ℝ) (Δ : Segment.{uV,uF} T)
    (hbase : Δ.base = ρ.twist a)
    (A' : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := Δ.rank))
    (hA' : Δ.base.IsRepresentedBy A') (i : Fin Δ.length)
    (hr : ρ.rank = Δ.rank)
    (X : letI := T.topology; SmoothRep.{0,uF,uV} ℂ (GeneralLinear ρ.rank F.Carrier))
    (eX : letI := T.topology; X ≅ (twistedFactor T A (a + (i.val : ℝ))).obj) :
    letI := T.topology
    Nonempty (((hr ▸ X) : SmoothRep.{0,uF,uV} ℂ (GeneralLinear Δ.rank F.Carrier)) ≅
      (T.segmentFactor Δ A' i).obj) := by
  let _ := T.topology
  obtain ⟨base, len, hlen⟩ := Δ
  change base = ρ.twist a at hbase
  subst base
  let Δ : Segment.{uV,uF} T := ⟨ρ.twist a, len, hlen⟩
  have hleft := T.segmentFactor_isRepresentedBy Δ hA' i
  change (T.segmentFactor Δ A' i).isoClass =
    T.supercuspidalClassRealPowerTwist ρ.rank (i.val : ℝ)
      (T.supercuspidalClassRealPowerTwist ρ.rank a ρ.cls) at hleft
  rw [T.supercuspidalClassRealPowerTwist_add, add_comm (i.val : ℝ) a] at hleft
  have hright : (twistedFactor T A (a + (i.val : ℝ))).isoClass =
      (ρ.twist (a + (i.val : ℝ))).cls :=
    congrArg (T.supercuspidalClassRealPowerTwist ρ.rank (a + (i.val : ℝ))) hA
  obtain ⟨e⟩ := (SupercuspidalRep.isoClass_eq_iff _ _).mp (hright.trans hleft.symm)
  exact ⟨eX ≪≫ (supercuspidalProperty (F := F.Carrier) (n := ρ.rank)).ι.mapIso e⟩

/-- Jacquet restriction to any equal-block shape of the segment's cuspidal
rank gives the specified increasing family of factors. -/
theorem segment_jacquet_equiv
    (h31 : SegmentFullJacquetStatement.{uF,uV} F T)
    {ρ : CuspidalDatum.{uV,uF} T}
    (A : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := ρ.rank))
    (hA : ρ.IsRepresentedBy A) (a : ℝ) (Δ : Segment.{uV,uF} T)
    (hbase : Δ.base = ρ.twist a)
    (Y : letI := T.topology;
      SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hY : T.IsSegmentSocle Δ Y)
    (D : BlockShape Δ.degree) (hD : ∀ i, D.size i = ρ.rank)
    (X : letI := T.topology;
      Fin D.length → SmoothRep.{0,uF,uV} ℂ (GeneralLinear ρ.rank F.Carrier))
    (hX : letI := T.topology;
      ∀ i, Nonempty (X i ≅ (twistedFactor T A (a + ((i : ℕ) : ℝ))).obj)) :
    letI := T.topology
    Nonempty (((T.normalizedJacquetFunctor D).obj Y).representation.Equiv
      (FiniteTensor.external (fun i => ((hD i).symm ▸ X i :
        SmoothRep.{0,uF,uV} ℂ (GeneralLinear (D.size i) F.Carrier)).representation))) := by
  let _ := T.topology
  obtain ⟨base, len, hlen⟩ := Δ
  change base = ρ.twist a at hbase
  subst base
  obtain rfl := eq_uniform_of_size_eq ρ.rank_pos D hD
  let Δ : Segment.{uV,uF} T := ⟨ρ.twist a, len, hlen⟩
  obtain ⟨A', hA', hI, j, hj, _⟩ := hY
  obtain ⟨e31⟩ := (h31 Δ A' Y hA').1 ⟨hI, j, hj⟩
  have hf : ∀ i : Fin len, Nonempty ((T.segmentFactor Δ A' i).obj.representation.Equiv
      (X i).representation) := by
    intro i
    obtain ⟨e⟩ := nonempty_cast_segmentFactor_iso F T A hA a Δ rfl A' hA' i rfl (X i)
      (hX i).some
    exact ⟨SmoothRep.equivOfIso e.symm⟩
  exact ⟨e31.trans (FiniteTensorFiltration.externalCongr fun i => (hf i).some)⟩

set_option maxHeartbeats 1000000 in
/-- The increasing segment Jacquet formula identifies the geometric piece of a
minimal representative with divisible refinement sizes with a target tensor.
The factor at the image of piece `i` of block `j` is isomorphic to
`ν^(a_j + i) A`. -/
def pieceEquiv
    (h31 : SegmentFullJacquetStatement.{uF, uV} F T)
    {ρ : CuspidalDatum.{uV, uF} T}
    (A : letI := T.topology; SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := ρ.rank))
    (hA : ρ.IsRepresentedBy A) {m : ℕ}
    (d : T.SegmentProductDatum.{uV, uF} (m * ρ.rank))
    (a : Fin d.length → ℝ) (hbase : ∀ j, (d.segments j).base = ρ.twist (a j))
    (hsub : ∀ j, T.IsSegmentSocle (d.segments j) (d.blocks j))
    (w : Equiv.Perm (Fin (m * ρ.rank)))
    (hw : IsMinimalRepresentative d.shape (BlockShape.uniform m ρ.rank ρ.rank_pos) w)
    (S : BlockRefinement d.shape) (R : BlockRefinement (BlockShape.uniform m ρ.rank ρ.rank_pos))
    (hS : sourceLevi F.Carrier d.shape (BlockShape.uniform m ρ.rank ρ.rank_pos) w =
      refinedLevi F.Carrier d.shape S)
    (hR : sourceLevi F.Carrier (BlockShape.uniform m ρ.rank ρ.rank_pos) d.shape w⁻¹ =
      refinedLevi F.Carrier (BlockShape.uniform m ρ.rank ρ.rank_pos) R)
    (hdiv : ∀ j i, ρ.rank ∣ (S j).size i)
    (X : letI := T.topology;
      Fin m → SmoothRep.{0, uF, uV} ℂ (GeneralLinear ρ.rank F.Carrier))
    (hX : letI := T.topology; ∀ j i,
      Nonempty (X (Langlands.Classification.ShuffleRefinement.refinementTargetIndex ρ.rank_pos d.shape w S j i) ≅
        (twistedFactor T A (a j + ((i : ℕ) : ℝ))).obj)) :
    letI := T.topology
    ((Langlands.AllFieldBZ.Geometric.geometricPieceFunctor T d.shape (BlockShape.uniform m ρ.rank ρ.rank_pos)
        w S R hS hR).obj (FiniteTensor.externalSmoothObject d.blocks)).ρ.Equiv
      (FiniteTensor.external (fun t => (X t).representation)) := by
  let := T.topology
  let C := BlockShape.uniform m ρ.rank ρ.rank_pos
  have hc := Langlands.Classification.ShuffleRefinement.conjugatesLevi_flatten_uniform ρ.rank_pos d.shape w S hS hdiv
  let τ := fun j i =>
    ((Langlands.Classification.ShuffleRefinement.source_size_eq_of_dvd ρ.rank_pos d.shape w S hS j i (hdiv j i)).symm ▸
      X (Langlands.Classification.ShuffleRefinement.refinementTargetIndex ρ.rank_pos d.shape w S j i) :
        SmoothRep.{0, uF, uV} ℂ (GeneralLinear ((S j).size i) F.Carrier))
  have H : ∀ j, (T.normalizedJacquet (S j) (d.blocks j).obj.ρ).Equiv
      (FiniteTensor.external (fun i => (τ j i).representation)) := fun j =>
    (segment_jacquet_equiv F T h31 A hA (a j) (d.segments j) (hbase j) (d.blocks j) (hsub j)
      (S j) (fun i => Langlands.Classification.ShuffleRefinement.source_size_eq_of_dvd ρ.rank_pos d.shape w S hS j i
        (hdiv j i))
      (fun i => X (Langlands.Classification.ShuffleRefinement.refinementTargetIndex ρ.rank_pos d.shape w S j i))
      (hX j)).some
  let X' := FiniteTensor.external
    (fun j => FiniteTensor.external (fun i => (τ j i).representation))
  let e1 := wholeLeviGeometricPieceEquiv T d.shape C w S R hS hR hc
    (FiniteTensor.externalSmoothObject d.blocks)
  let e2 := (RefinedJacquetTensor.localFieldRefinedJacquetTensor F.Carrier T (m * ρ.rank)
    d.shape S (fun j => (d.blocks j).obj)).some.val.trans
    (FiniteTensorFiltration.compCongr (FiniteTensorFiltration.externalCongr H)
      (refinedLeviEquiv F.Carrier d.shape S).symm.toMonoidHom)
  let e3 : Representation.Equiv ((X'.comp (refinedLeviEquiv F.Carrier d.shape S).symm.toMonoidHom).comp
      (flattenedLeviEquiv F.Carrier d.shape S).toMonoidHom)
      (X'.comp (flattenedLeviProductEquiv F.Carrier d.shape S).toMonoidHom) :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ _) (fun g => by
      apply LinearMap.ext
      intro v
      simp [flattenedLeviEquiv])
  let e4 := CuspidalSupport.transportEquiv w hc
    ((FiniteTensorFiltration.compCongr e2
      (flattenedLeviEquiv F.Carrier d.shape S).toMonoidHom).trans e3)
  let e5 := (Langlands.AllFieldBZ.Classification.ShuffleRefinement.uniformRefinementTensorEquiv F T ρ.rank_pos d.shape w S hS hw
    hdiv X).symm
  exact e1.trans (e4.trans e5)

/-- For two segment socles, the increasing segment Jacquet formula identifies
the geometric piece of a minimal representative with divisible refinement sizes
with the tensor of its shuffle. -/
theorem surviving_piece_equiv
    (h31 : SegmentFullJacquetStatement.{uF, uV} F T)
    {ρ : CuspidalDatum.{uV, uF} T}
    (A : letI := T.topology; SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := ρ.rank))
    (hA : ρ.IsRepresentedBy A) (a₀ a₁ : ℝ) {m₀ m₁ : ℕ}
    (d : T.SegmentProductDatum.{uV, uF} ((m₀ + m₁) * ρ.rank)) (h₂ : d.length = 2)
    (hsoc : d.HasSegmentSocles)
    (hbase0 : (d.segments ⟨0, by omega⟩).base = ρ.twist a₀)
    (hbase1 : (d.segments ⟨1, by omega⟩).base = ρ.twist a₁)
    (h₀ : d.shape.size (Fin.cast h₂.symm 0) = m₀ * ρ.rank)
    (h₁ : d.shape.size (Fin.cast h₂.symm 1) = m₁ * ρ.rank)
    (w : MinimalRepresentatives d.shape (BlockShape.uniform (m₀ + m₁) ρ.rank ρ.rank_pos))
    (S : BlockRefinement d.shape)
    (R : BlockRefinement (BlockShape.uniform (m₀ + m₁) ρ.rank ρ.rank_pos))
    (hS : IsIntersectionRefinement (F := F.Carrier) d.shape
      (BlockShape.uniform (m₀ + m₁) ρ.rank ρ.rank_pos) w.val S)
    (hR : IsIntersectionRefinement (F := F.Carrier)
      (BlockShape.uniform (m₀ + m₁) ρ.rank ρ.rank_pos) d.shape w.val⁻¹ R)
    (hdiv : ∀ j i, ρ.rank ∣ (S j).size i) :
    letI := T.topology
    Nonempty (((Langlands.AllFieldBZ.Geometric.geometricPieceFunctor T d.shape (BlockShape.uniform (m₀ + m₁) ρ.rank ρ.rank_pos)
        w.val S R hS.2.1 hR.2.1).obj (FiniteTensor.externalSmoothObject d.blocks)).ρ.Equiv
      (FiniteTensor.externalSmoothObject (shuffleFactors T A
        (Langlands.Classification.ShuffleRefinement.refinementShuffle ρ.rank_pos d.shape h₂ h₀ h₁ w.val S hS.2.1
          w.property hdiv).val a₀ a₁)).representation) := by
  let := T.topology
  have hj : ∀ j : Fin d.length, j = Fin.cast h₂.symm 0 ∨ j = Fin.cast h₂.symm 1 := by
    intro j
    rcases j with ⟨j, hj⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp (h₂ ▸ hj : j < 2) with h | h
    · exact Or.inl (Fin.ext (by simp; omega))
    · exact Or.inr (Fin.ext (by simp [h]))
  let a : Fin d.length → ℝ := fun j => if (j : ℕ) = 0 then a₀ else a₁
  have hbase : ∀ j, (d.segments j).base = ρ.twist (a j) := by
    intro j
    rcases hj j with rfl | rfl
    · exact hbase0
    · exact hbase1
  exact ⟨pieceEquiv F T h31 A hA d a hbase hsoc
    w.val w.property S R hS.2.1 hR.2.1 hdiv _ (by
      intro j i
      rcases hj j with rfl | rfl
      · exact ⟨eqToIso (congrArg (fun s => (twistedFactor T A s).obj)
          (Langlands.Classification.ShuffleRefinement.shuffleExponent_refinementTargetIndex_zero ρ.rank_pos d.shape h₂
            h₀ h₁ w.val S hS.2.1 w.property hdiv a₀ a₁ i))⟩
      · exact ⟨eqToIso (congrArg (fun s => (twistedFactor T A s).obj)
          (Langlands.Classification.ShuffleRefinement.shuffleExponent_refinementTargetIndex_one ρ.rank_pos d.shape h₂
            h₀ h₁ w.val S hS.2.1 w.property hdiv a₀ a₁ i))⟩)⟩

end Langlands.AllFieldBZ.Classification.TwoSegmentShuffle
