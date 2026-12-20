import Langlands.Covering.KazhdanPatterson.KPArchRegularPacketStatement
import Langlands.Covering.KazhdanPatterson.KPArchRegularInterpolationProof
import Langlands.Covering.KazhdanPatterson.KPOrdinaryPacketDetectionProof
import Langlands.Covering.KazhdanPatterson.KPArchTestSquareProof

/-! # From regular word comparisons to discrete square comparisons -/
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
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

open Langlands.HarmonicAnalysis Langlands.Archimedean
open scoped _root_.InnerProductSpace Manifold ContDiff Classical

open Langlands.Global.ArchimedeanGL KPArchRadial JacquetLanglands KTheory NumberField
attribute [local instance] trivialCoefficientAction
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] IsTraceClass operatorTrace

open private pair_of_invariants one_ordinary_term from
  Langlands.Covering.KazhdanPatterson.KPOrdinaryPacketDetectionProof
open private split_signed_zero positive_term from
  Langlands.Covering.KazhdanPatterson.KPDiscreteWordDetectionProof

/-- After isolation the signed sum is zero on one system, so scalar algebras
with no auxiliary terms suffice for all its moments. -/
private theorem moment_on_single_system (W : Type) {I : Type} {a : I → ℂ} {b : ℂ}
    (h : HasSum a b) : KPDiscreteHeckeMoment W (Sum.elim a (fun _ : Unit => -b)) := by
  let s : I ⊕ Unit → ℂ := Sum.elim a (fun _ => -b)
  have hs : HasSum s 0 := by
    have hb : HasSum (fun _ : Unit => -b) (-b) := hasSum_unique _
    simpa only [add_neg_cancel] using HasSum.sum (f := s) h hb
  refine ⟨Empty, fun _ => ℂ, inferInstance, inferInstance, fun _ _ => AlgHom.id ℂ ℂ,
    fun _ => 0, fun _ _ _ => rfl, Empty.elim, fun _ x => ⟨‖x‖, fun _ => le_rfl⟩,
    fun _ x => ⟨starRingEnd ℂ x, fun _ => rfl⟩, ?_⟩
  intro S f
  have hl : HasSum (fun k => s k * ∏ w ∈ S, f w) 0 := by
    simpa only [zero_mul] using hs.mul_right (∏ w ∈ S, f w)
  simpa only [add_zero, s, AlgHom.id_apply] using HasSum.sum
    (f := fun k : (I ⊕ Unit) ⊕ Empty => Sum.elim s (fun _ => (0 : ℂ)) k * ∏ w ∈ S, f w)
    hl hasSum_empty

set_option maxHeartbeats 5000000 in
/-- Use interpolation for the aggregate alone to detect a summand, then for the
aggregate and its proposed matching character together to compare all squares. -/
theorem kpArchRegularPacket : KPArchRegularPacketStatement := by
  intro hres K _ _ _ n _ hζ C
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  let : Fintype (rootsOfUnity n K) := Fintype.ofFinite _
  intro Γ p j U E _ _ _ _ _ _ _ _ _ _ ν _ T B anti matchPair V W H π₀ A hA ho hd
    w₀ D I F i₀ i z y hy d a P hP hpos weight hagg L hL
  let O := {l : A // OutsideSpherical (K := K) V l.val}
  obtain ⟨x, hx, hsum⟩ := kpOrdinaryDiscreteExpansion K V A hA ho hd
  let s := {l : O | ∀ w, RankTwoMoments.trace (x l w) = RankTwoMoments.trace (y w) ∧
    det (x l w) = det (y w)}
  let v (r : ℝ) (f : F) (g : SmoothCompactKernel K 2) (l : O) :=
    kpDiscreteTraceWeight A (L r f g) l.val.val
  have hiso (r f b g) (hm : matchPair b g) : HasSum (weight r f b) (∑' l : s, v r f g l.val) := by
    obtain ⟨hfix, htc, w, S, hs, hi, he, hl⟩ := hL r f b g hm
    have hj : KPDiscreteWordFibre x (v r f g) y (@Subtype.val O s) := by
      refine ⟨Subtype.val_injective, fun k _ => ⟨?_, fun hk => ⟨⟨k, hk⟩, rfl⟩⟩⟩
      rintro ⟨l, rfl⟩
      exact l.property
    apply split_signed_zero
    exact (kpSignedPacketMoment W D O I (↥s) w₀ y hy z x w (v r f g) S _ hs
      (hsum _ hfix htc) hl i Subtype.val hi hj _ (fun k => (he k).symm) (fun _ => rfl)).hasSum
  have hB (t : T) : anti (B t) := (kpArchTestSquare_spec ν j C.ε.val t).2.1
  have interp (r : ℝ) (f : F) (t : T) (J : Type) [Finite J]
      (ρ : J → IrreducibleUnitaryHilbertRepresentation.{0,0} Γ U) :
      ∃ b g, matchPair b g ∧ HasSum (weight r f (B t)) (∑' l : s, v r f g l.val) ∧
        ∀ k, operatorTrace ((ρ k).integratedAction 𝓘(ℝ, E) ν b) =
          operatorTrace ((ρ k).integratedAction 𝓘(ℝ, E) ν (B t)) := by
    obtain ⟨Θ, hΘ, ht⟩ := hagg r f
    obtain ⟨_, _, b, g, -, -, ha, -, hr, hg, hc, hq⟩ := kpArchRegularInterpolation K n hζ C E ν
      (B t) (hB t) Unit J (fun _ => Θ) (fun _ => hΘ) ρ 0
    have hm : matchPair b g := ⟨ha, hr, hg⟩
    refine ⟨b, g, hm, ?_, hq⟩
    rw [(hiso r f b g hm).unique (ht b ha), hc ()]
    exact ht _ (hB t)
  obtain ⟨f₀, c, hc, hf⟩ := hpos
  obtain ⟨t, ht⟩ := ((hP i₀).positive 𝓘(ℝ, E) ν).2
  obtain ⟨b₀, g₀, hm₀, hs₀, -⟩ := interp (d i₀) f₀ t Empty Empty.elim
  have hpos : 0 < (∑' l : s, v (d i₀) f₀ g₀ l.val).re := by
    apply positive_term (Complex.hasSum_re hs₀) _ i₀
    · simp only [weight, ite_true, hf, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        zero_mul, sub_zero]
      exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hc) ht
    · intro k
      simp only [weight, hf]
      split
      · simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
        exact mul_nonneg (by positivity) (((hP k).positive 𝓘(ℝ, E) ν).1 t)
      · exact le_rfl
  have hn : Nonempty (↥s) := by
    by_contra! hempty
    simp only [tsum_empty, Complex.zero_re, lt_self_iff_false] at hpos
  obtain ⟨l⟩ := hn
  obtain ⟨-, hw⟩ := kpOrdinaryPacketMultiplicity hres K V A hA x y hx
  have hev (w : W) : Eigenvalues.ofTuple (x l.val w) = Eigenvalues.ofTuple (y w) :=
    pair_of_invariants _ _ (l.property w)
  obtain ⟨D', hD'⟩ := (hx l.val).2
  refine ⟨l.val.val.val, l.val.val.property, ?_, ⟨D', ?_⟩, ?_, ⟨f₀, b₀, g₀, hm₀, ?_⟩, ?_⟩
  · intro w
    unfold RankTwoMoments.eval
    rw [← hev w]
    exact (hx l.val).1 w
  · rw [← funext hev]
    exact hD'
  · obtain ⟨u, hu, -⟩ := hD'
    exact ⟨fun _ => D', fun _ => u, fun _ _ _ => Subsingleton.elim _ _, fun _ => hu,
      fun _ _ => Filter.Eventually.of_forall fun _ _ _ => rfl⟩
  · rw [← hw l]
    exact hpos
  intro e u q π Q hu hQ hfact
  refine one_ordinary_term a 𝓘(ℝ, E) ν (fun k t => P k (B t)) hP d e u q (fun t => Q (B t))
    hu hQ ?_
  intro r f t'
  obtain ⟨b, g, hm, hs, hq⟩ := interp r f t' Unit (fun _ => π)
  have he : (∑' k : s, v r f g k.val) = if e = r then u * q f * Q (B t') else 0 := by
    refine (hw l (L r f g)).trans ((hfact r f b g hm).trans ?_)
    rw [show Q b = Q (B t') from hq ()]
  rw [he] at hs
  exact moment_on_single_system W hs

end Langlands.KazhdanPatterson
