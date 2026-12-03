import Langlands.AbelianScheme.ConnectedMultiplicationPreimageCurveStatement
import Langlands.AbelianScheme.FieldMultiplicationFiniteEtale
import Langlands.AbelianScheme.FieldAmpleExistenceProof
import Langlands.AlgebraicGeometry.SmoothConnectedRelativeDimensionProof
import Langlands.GroupScheme.SmoothConnectedZeroDimensional
import Langlands.AlgebraicGeometry.Picard.ClosedImmersionPullbackAmpleProof
import Langlands.AlgebraicGeometry.Picard.InfiniteFieldBertiniSmoothSectionStatement
import Langlands.AlgebraicGeometry.Picard.QuasiFiniteAmplePullbackProof
import Langlands.AlgebraicGeometry.Picard.AmpleDivisorGeometricallyConnectedStatement
import Langlands.AlgebraicGeometry.ProjectiveSpace.Structure
import Langlands.AlgebraicGeometry.ProjectiveSpace.SmoothGeometricallyConnected

/-! # Curves with connected preimages from Bertini's theorem and connectedness of ample divisors -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard

/-- Geometric connectedness as a property of morphisms of schemes. -/
private abbrev gc : MorphismProperty Scheme.{u} := @GeometricallyConnected

private instance : (gc.{u}).RespectsIso :=
  MorphismProperty.IsStableUnderBaseChange.respectsIso

/-- Geometric connectedness is unchanged by precomposition with an isomorphism. -/
private theorem geometricallyConnected_iso_comp_iff {X Y Z : Scheme.{u}} (e : X ⟶ Y) [IsIso e]
    (f : Y ⟶ Z) : GeometricallyConnected (e ≫ f) ↔ GeometricallyConnected f :=
  MorphismProperty.cancel_left_of_respectsIso gc e f

/-- The preimage of the support of an effective ample divisor under a finite morphism from a
smooth proper geometrically connected scheme of dimension at least two is geometrically
connected: the pulled-back line bundle is ample, and the preimage is the vanishing locus of the
pulled-back section. -/
theorem geometricallyConnected_finite_preimage_of_ampleDivisor
    (hB : AmpleDivisorGeometricallyConnectedStatement.{u})
    {k : Type u} [Field k] {X W Y : Scheme.{u}} (p : X ⟶ Spec (.of k)) (π : W ⟶ X)
    (j : Y ⟶ X) (d : ℕ) [IsFinite π] [SmoothOfRelativeDimension (d + 2) (π ≫ p)]
    [IsProper (π ≫ p)] [GeometricallyConnected (π ≫ p)]
    (L : LineBundle X) (hL : L.IsAmple) (n : ℕ) (hn : 1 ≤ n) (s : L.powSections n)
    [IsClosedImmersion j] (hrange : Set.range j = (L.sectionOpen s : Set X)ᶜ) :
    GeometricallyConnected (pullback.snd π j ≫ j ≫ p) := by
  have hamp : ((LineBundle.pullback π).obj L).IsAmple :=
    quasiFiniteAmplePullback W X π L inferInstance inferInstance inferInstance inferInstance hL
  have h := hB k W (pullback π j) (π ≫ p) (pullback.fst π j) d inferInstance inferInstance
    inferInstance _ hamp n hn (L.pullbackPowSection π s) inferInstance (by
      rw [Scheme.Pullback.range_fst, hrange, LineBundle.sectionOpen_pullbackPowSection,
        Set.preimage_compl]
      rfl)
  rw [← Category.assoc, ← pullback.condition, Category.assoc]
  exact h

/-- Repeated smooth ample sections cut a smooth proper geometrically connected curve out of a
smooth proper geometrically connected scheme of dimension `d + 1` with an ample line bundle,
such that the preimage of the curve under every finite étale morphism with geometrically
connected source is geometrically connected. -/
theorem exists_curve_of_bertini_of_ampleDivisorConnected
    (hA : InfiniteFieldBertiniSmoothSectionStatement.{u})
    (hB : AmpleDivisorGeometricallyConnectedStatement.{u})
    (k : Type u) [Field k] [Infinite k] (d : ℕ) :
    ∀ (X : Scheme.{u}) (p : X ⟶ Spec (.of k)), SmoothOfRelativeDimension (d + 1) p →
      IsProper p → GeometricallyConnected p → ∀ L : LineBundle X, L.IsAmple →
        ∃ (C : Scheme.{u}) (c : C ⟶ Spec (.of k)) (i : C ⟶ X),
          IsSmoothProperCurve c ∧ i ≫ p = c ∧
            ∀ (W : Scheme.{u}) (π : W ⟶ X), IsFinite π → Etale π →
              GeometricallyConnected (π ≫ p) →
                GeometricallyConnected (pullback.snd π i ≫ c) := by
  induction d with
  | zero =>
    intro X p hp hproper hconn L _
    refine ⟨X, p, 𝟙 X, ⟨by simpa using hp, hproper, hconn⟩, Category.id_comp p, ?_⟩
    intro W π _ _ hW
    have hsnd : pullback.snd π (𝟙 X) ≫ p = pullback.fst π (𝟙 X) ≫ π ≫ p := by
      rw [← Category.assoc, pullback.condition, Category.comp_id]
    rw [hsnd, geometricallyConnected_iso_comp_iff]
    exact hW
  | succ d ih =>
    intro X p hp hproper hconn L hL
    obtain ⟨n, hn, s, Y, j, hj, hrange, hY⟩ := hA k X p (d + 1) hp hproper L hL
    have hpY : GeometricallyConnected (j ≫ p) :=
      hB k X Y p j d hp hproper hconn L hL n hn s hj hrange
    have hYproper : IsProper (j ≫ p) := by
      have := hj
      infer_instance
    obtain ⟨C, c, i, hc, hi, hpre⟩ :=
      ih Y (j ≫ p) hY hYproper hpY _ (closedImmersionPullbackAmple X Y j L hj hL)
    refine ⟨C, c, i ≫ j, hc, by rw [Category.assoc, hi], ?_⟩
    intro W π hπ hπe hW
    have hW' : GeometricallyConnected (pullback.snd π j ≫ j ≫ p) := by
      have hsm : SmoothOfRelativeDimension (d + 1 + 1) (π ≫ p) := by
        have := hp
        have := hπe
        simpa using (inferInstance : SmoothOfRelativeDimension (0 + (d + 1 + 1)) (π ≫ p))
      have hpr : IsProper (π ≫ p) := by
        have := hπ
        have := hproper
        infer_instance
      have := hj
      exact geometricallyConnected_finite_preimage_of_ampleDivisor hB p π j d L hL n hn s hrange
    have h := hpre (pullback π j) (pullback.snd π j)
      (by have := hπ; infer_instance) (by have := hπe; infer_instance) hW'
    rw [← pullbackLeftPullbackSndIso_hom_snd π j i, Category.assoc,
      geometricallyConnected_iso_comp_iff] at h
    exact h

/-- The projective line over a field is a smooth proper geometrically connected curve. -/
theorem isSmoothProperCurve_projectiveLine (k : Type u) [Field k] :
    IsSmoothProperCurve (Langlands.AlgebraicGeometry.projectiveSpaceToSpec k 1) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The target proposition follows from Bertini's theorem over an infinite field and the
connectedness of ample divisors; in dimension zero the projective line serves as the curve. -/
theorem connectedMultiplicationPreimageCurve_of_bertini_of_ampleDivisorConnected
    (hA : InfiniteFieldBertiniSmoothSectionStatement.{u})
    (hB : AmpleDivisorGeometricallyConnectedStatement.{u}) :
    ConnectedMultiplicationPreimageCurveStatement.{u} := by
  intro k _ _ A
  have : ConnectedSpace A.X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := A.X.hom)
  obtain ⟨d, hd⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension _ _ A.X.hom
    inferInstance inferInstance
  have hw : ∀ n : ℕ, hom (multiplication A n) ≫ A.X.hom = A.X.hom := fun n ↦
    Over.w (GroupScheme.multiplication A.toGrp (n : ℤ)).hom.hom
  cases d with
  | zero =>
    have : Etale A.X.hom := (Etale.iff_smoothOfRelativeDimension_zero _).mpr hd
    have hη : η[A.X].left ≫ A.X.hom = 𝟙 (Spec (.of k)) := Over.w η[A.X]
    have : IsIso A.X.hom :=
      Langlands.AlgebraicGeometry.isIso_of_connected_etale_section A.X.hom _ hη
    have hc := isSmoothProperCurve_projectiveLine k
    set c := Langlands.AlgebraicGeometry.projectiveSpaceToSpec k 1
    refine ⟨_, c, c ≫ η[A.X].left, hc, by rw [Category.assoc, hη, Category.comp_id], ?_⟩
    intro n _
    have hn : hom (multiplication A n) = 𝟙 _ := by
      rw [← cancel_mono A.X.hom, hw, Category.id_comp]
    have : IsIso (hom (multiplication A n)) := by rw [hn]; infer_instance
    rw [geometricallyConnected_iso_comp_iff]
    exact hc.2.2
  | succ d =>
    obtain ⟨L, hL⟩ := GroupScheme.fieldAmpleExistence k A.toGrp A.smooth A.proper
      A.geometricallyConnected
    obtain ⟨C, c, i, hc, hi, hpre⟩ :=
      exists_curve_of_bertini_of_ampleDivisorConnected hA hB k d A.X.left A.X.hom hd
        inferInstance inferInstance L hL
    refine ⟨C, c, i, hc, hi, ?_⟩
    intro n hn
    apply hpre
    · exact multiplication_isFinite_of_ne_zero A n hn
    · exact multiplication_etale_of_field A n hn
    · rw [hw]
      infer_instance

end Langlands.AbelianScheme
