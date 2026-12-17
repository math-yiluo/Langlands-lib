import Langlands.Covering.KazhdanPatterson.KPOrdinaryComponentWeightStatement
import Langlands.Analysis.CompressionSubspace
import Langlands.Representation.Character.ProportionalSeparation
import Langlands.TraceFormula.IsotypicTrace.PlaceProduct

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation CompletionPadic
open Langlands.Unramified Langlands.Correspondence
open RankTwoMoments Langlands.BaseChange
open OperatorDeterminantSlice

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

open NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity RestrictedTensor
open HarmonicAnalysis
open scoped Classical
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace LocalFieldTopology.generalLinear_secondCountableTopology
open IsotypicTrace

private theorem project_finite_product {A E S : Type} [Group A]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Fintype S] [DecidableEq S] {G : S → Type} [∀ p, Group (G p)] [∀ p, TopologicalSpace (G p)]
    [∀ p, IsTopologicalGroup (G p)] [∀ p, MeasurableSpace (G p)] [∀ p, BorelSpace (G p)]
    [∀ p, SecondCountableTopology (G p)] (m : ∀ p, Measure (G p)) [∀ p, (m p).IsHaarMeasure]
    (R : A →* (E →L[ℂ] E)) (j : ∀ p, G p →* A) (hn : ∀ a x, ‖R a x‖ = ‖x‖)
    (hc : ∀ p x, Continuous fun g => R (j p g) x)
    (P : Submodule ℂ E) [CompleteSpace P] (hp : ∀ a, ∀ x ∈ P, R a x ∈ P)
    (hq : ∀ a x, P.starProjection (R a x) = R a (P.starProjection x))
    (L : E →L[ℂ] E) (f : ∀ p, SchwartzBruhat (G p)) :
    P.orthogonalProjectionOnto ∘L (kpFiniteTestProduct m R j hn hc f ∘L L) ∘L P.subtypeL =
      kpFiniteTestProduct m (restrictAction R P hp) j (fun a x => hn a x.val)
        (fun p x => (hc p x.val).subtype_mk _) f ∘L
        (P.orthogonalProjectionOnto ∘L L ∘L P.subtypeL) := by
  let π := restrictAction R P hp
  let Q := P.orthogonalProjectionOnto
  let B := fun p => heckeOperator (m p) R (j p) hn (hc p) (f p)
  let C := fun p => heckeOperator (m p) π (j p) (fun a x => hn a x.val)
    (fun x => (hc p x.val).subtype_mk _) (f p)
  have he (p) (x : E) : Q (B p x) = C p (Q x) := by
    have h := testFunction_orbit_integrable (R.comp (j p)) (m p) (hc p) (f p) x
    change Q (∫ g, f p g • R (j p g) x ∂m p) = ∫ g, f p g • π (j p g) (Q x) ∂m p
    refine (Q.integral_comp_comm h).symm.trans ?_
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => by
      dsimp only
      rw [map_smul]
      exact congrArg (fun z : P => f p g • z) (Subtype.ext (hq (j p g) x)))
  have aux (l : List S) (x : E) : Q ((l.map B).prod x) = (l.map C).prod (Q x) := by
    induction l with
    | nil => rfl
    | cons p t ih => simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, he, ih]
  exact ContinuousLinearMap.ext fun x => aux Finset.univ.toList (L x.val)

/-- Factorization at an arbitrary ordinary discrete summand with one
normalization for all commuting operators. -/
theorem kpOrdinaryComponentWeight : KPOrdinaryComponentWeightStatement := by
  intro K _ _ V H R Fv G e he j
  let : ∀ p, MeasurableSpace (G p) := fun _ => borel _
  have : ∀ p, BorelSpace (G p) := fun _ => ⟨rfl⟩
  intro m hm A P hPA hi W _ _ τ hτ hI ho T
  have hunit (p : V) : ∃ f : SchwartzBruhat (G p), Character.distribution (m p) (τ p) (hτ p) f = 1 := by
    obtain ⟨f,hf⟩ := CharacterSeparation.exists_distribution_ne_zero (m p) (hτ p) (hI p)
    refine ⟨(Character.distribution (m p) (τ p) (hτ p) f)⁻¹ • f, ?_⟩
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hf]
  choose f₀ hf₀ using hunit
  refine ⟨f₀, hf₀, ?_⟩
  intro L hL ht
  let GLG := GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K)
  let hGL := isConnectedReductive_generalLinear K (Fin (1 + 1))
  have : CompleteSpace P := hi.1.completeSpace_coe
  have hp : ∀ a, ∀ x ∈ P, R a x ∈ P := hi.2.2.1
  let π := restrictAction R P hp
  have hn : ∀ a x, ‖R a x‖ = ‖x‖ := norm_canonicalL2RightAction hGL
  have hc : ∀ p x, Continuous fun g => R (j p g) x :=
    fun p => kpAmbientTestPlace_continuous K 1 p.val (e p.val) (he p.val)
  have hq : ∀ a x, P.starProjection (R a x) = R a (P.starProjection x) :=
    starProjection_map_comm (E := ↥H) (Q := P) (canonicalAction K 1) hn hp
  have hsep (p : V) : OccurrencesSeparate π (j p) (τ p) := by
    obtain ⟨J, hne, hJP, hJ⟩ := ho p
    let J₀ := J.codRestrict P fun x => hJP ⟨x, rfl⟩
    refine occurrencesSeparate π (j p) (τ p)
      (restrictAction_inner R P hp (inner_canonicalL2RightAction hGL)) ?_
      (restrictAction_irreducible R P hp hi.2.2.2) (hI p) J₀
      (fun g x => Subtype.ext (hJ g x)) ?_
    · intro a
      obtain ⟨y,c,hac,hc'⟩ := exists_split K GLG p.val a
      let z := localGLEquiv K 2 (.inr p.val) y
      let g := Matrix.GeneralLinearGroup.map (e p.val).toRingHom z
      have hz : Matrix.GeneralLinearGroup.map (e p.val).symm.toRingHom g = z := by
        apply Units.ext
        apply Matrix.ext
        intro i k
        exact (e p.val).symm_apply_apply (z.val i k)
      have hg : j p g = ofPlace K GLG (.inr p.val) y := by
        change ofPlace K GLG (.inr p.val) ((localGLEquiv K 2 (.inr p.val)).symm
          (Matrix.GeneralLinearGroup.map (e p.val).symm.toRingHom g)) = _
        rw [hz, show (localGLEquiv K 2 (.inr p.val)).symm z = y from
          (localGLEquiv K 2 (.inr p.val)).symm_apply_apply y]
      exact ⟨g,c,hac.trans (congrArg (· * c) hg.symm),fun _ => hc' _⟩
    · intro hz
      exact hne (LinearMap.ext fun x => congrArg Subtype.val (LinearMap.congr_fun hz x))
  have hcomm (p q : V) (hpq : p ≠ q) (g : G p) (h : G q) :
      π (j p g) ∘L π (j q h) = π (j q h) ∘L π (j p g) :=
    ofPlace_act_comm (F := K) (G := GLG) (π := π) p.val q.val (fun h => hpq (Subtype.ext h))
      ((localGLEquiv K 2 (.inr p.val)).symm (Matrix.GeneralLinearGroup.map (e p.val).symm.toRingHom g))
      ((localGLEquiv K 2 (.inr q.val)).symm (Matrix.GeneralLinearGroup.map (e q.val).symm.toRingHom h))
  let B := P.orthogonalProjectionOnto ∘L L ∘L P.subtypeL
  have hB (p) (g : G p) : B ∘L π (j p g) = π (j p g) ∘L B := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change P.starProjection (L (R (j p g) x.val)) = R (j p g) (P.starProjection (L x.val))
    rw [← hq]
    exact congrArg P.starProjection (DFunLike.congr_fun (hL p g).eq x.val)
  let Y := kpFiniteTestProduct (G := G) m π j (fun a x => hn a x.val) (fun p x => (hc p x.val).subtype_mk _)
  have htest (f) : P.orthogonalProjectionOnto ∘L (T f ∘L L) ∘L P.subtypeL = Y f ∘L B :=
    project_finite_product (G := G) m R j hn hc P hp hq L f
  have htc (f) : IsTraceClass (Y f ∘L B) := by
    rw [← htest]
    let D := discreteSpectrum K GLG hGL
    have : CompleteSpace (P.comap D.subtype) := (hi.1.preimage D.subtypeL.continuous).completeSpace_coe
    have hPD : P ≤ D := (le_sSup (s := {X | IsIrreducibleSubrepresentation (canonicalAction K 1) X}) hi).trans
      (Submodule.le_topologicalClosure _)
    exact (compression_traceClass_of_comap D P hPD _ (isTraceClass_compression _ _
      ((tcDisc (K := K) _).mp (ht f)))).1
  obtain ⟨b,hb⟩ := exists_kpFiniteTestProduct_trace (G := G) (ρ := τ) m π j (fun a x => hn a x.val)
    (fun p x => (hc p x.val).subtype_mk _) hτ hI hsep hcomm B hB htc
  have eq (f) : kpDiscreteTraceWeight A (T f ∘L L) P =
      b * ∏ p, Character.distribution (m p) (τ p) (hτ p) (f p) := by
    have hw : kpDiscreteTraceWeight A (T f ∘L L) P =
        operatorTrace (P.orthogonalProjectionOnto ∘L (T f ∘L L) ∘L P.subtypeL) :=
      dite_eq_left (And.intro hPA hi.1)
    exact hw.trans ((congrArg operatorTrace (htest f)).trans (hb f))
  intro f
  rw [eq f, eq f₀]
  simp only [hf₀, Finset.prod_const_one, mul_one]

end Langlands.KazhdanPatterson
