import Langlands.Stabilization.Global.SimpleJoint
import Langlands.Global.AdelicOpenIwasawaCompact
import Mathlib.LinearAlgebra.Isomorphisms

/-! # From orbital matching to a section at a simple member -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Endoscopy.Archimedean CompactTransfer

namespace Langlands.Stabilization.Global
namespace SimpleSpectrum
open HeckeData

private theorem factorRows {X Y Z : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    (T : X →ₗ[ℂ] Z) (S : Y →ₗ[ℂ] Z) (le : LinearMap.range T ≤ LinearMap.range S) :
    ∃ (l : X →ₗ[ℂ] (Y ⧸ LinearMap.ker S)) (r : (Y ⧸ LinearMap.ker S) →ₗ[ℂ] Z),
      (∀ f g, S g = T f → l f = (LinearMap.ker S).mkQ g) ∧
      (∀ f, T f = r (l f)) ∧ ∀ g, S g = r ((LinearMap.ker S).mkQ g) := by
  let V := T.codRestrict (LinearMap.range S) (fun f => le ⟨f,rfl⟩)
  let e := S.quotKerEquivRange
  refine ⟨e.symm.toLinearMap.comp V, (LinearMap.range S).subtype.comp e.toLinearMap, ?_, ?_,
    fun _ => rfl⟩
  · intro f g h
    apply e.injective
    change e (e.symm (V f)) = _
    rw [e.apply_symm_apply]
    exact Subtype.ext h.symm
  · intro f
    change T f = (e (e.symm (V f))).val
    rw [e.apply_symm_apply]
    rfl

private theorem orbit_equivalence {W X : Type} [Group W] (ρ : W →* Equiv.Perm X) :
    Equivalence (fun p q => ∃ w, ρ w p = q) where
  refl p := ⟨1, by rw [map_one]; rfl⟩
  symm := by
    rintro p q ⟨w,rfl⟩
    exact ⟨w⁻¹, by rw [map_inv]; exact Equiv.symm_apply_apply (ρ w) p⟩
  trans := by
    rintro p q r ⟨w,rfl⟩ ⟨v,rfl⟩
    exact ⟨v * w, by rw [map_mul]; rfl⟩

variable {F : Type} [Field F] [NumberField F]
  {G G' : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine G'.X.left]
  {D : HeckeData F G} {H : HeckeData F G'} {σ : Symmetries F G'} {R : Type}

private theorem fixed_step (g : InfiniteAdelicGroupPoints F G' → ℂ)
    (hg : g ∈ H.infiniteTests σ) {x y : InfiniteAdelicGroupPoints F G'} (h : OuterStep σ x y) :
    g y = g x := by
  obtain ⟨v, hv, hw⟩ := h
  induction hg using Submodule.span_induction with
  | zero => rfl
  | add _ _ _ _ hu ht => exact congrArg₂ (· + ·) hu ht
  | smul a _ _ hu => exact congrArg (a • ·) hu
  | mem _ hu =>
    obtain ⟨f,t,rfl⟩ := hu
    apply f.property.2 (.inl v) (pair F G' x t) (pair F G' y t)
    · change atInfinitePlace F G' v _ = σ (.inl v) (atInfinitePlace F G' v _)
      rw [atInfinitePlace_eq_atPlace_infinite, atInfinitePlace_eq_atPlace_infinite, infinite_pair,
        infinite_pair]
      exact hv
    · rintro (w|p) hne
      · change atInfinitePlace F G' w _ = atInfinitePlace F G' w _
        rw [atInfinitePlace_eq_atPlace_infinite, atInfinitePlace_eq_atPlace_infinite, infinite_pair,
          infinite_pair]
        exact hw w (fun e => hne (congrArg Sum.inl e))
      · change atFinitePlace F G' p _ = atFinitePlace F G' p _
        rw [atFinitePlace_eq_finite, atFinitePlace_eq_finite, finite_pair, finite_pair]

private theorem fixed_change (g : H.infiniteTests σ) {x y : InfiniteAdelicGroupPoints F G'}
    (h : Relation.ReflTransGen (OuterStep σ) x y) : g.val y = g.val x := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact (fixed_step g.val g.property h).trans ih

private theorem joint_model (types : HeckeInfiniteTypesStatement) (trace : SimpleTraceStatement)
    (inf : SimpleInfinityStatement.{0,0,0,0,0,0}) (center : D.X = ⊥)
    (ds : D.SeparatedInfinity) (hs : H.SeparatedInfinity)
    (O : OrbitalPair (D.infiniteTests (fun _ => .refl _)) (H.infiniteTests σ) R)
    (data : JointData D H σ O) :
    ∃ (I J : Type) (P : PW.Data I) (idx : J → I) (C : Charts P idx)
      (S : Type) (_ : AddCommGroup S) (_ : Module ℂ S), Nonempty (Model C O S) := by
  obtain ⟨hc, hd, hh, P, chars⟩ := data
  obtain ⟨τ, hτ, _, s, sv, sr⟩ := types D hd center ds
  obtain ⟨ν, hν, all, _⟩ := types H hh hc hs
  obtain ⟨t, tv, tc⟩ := all σ
  obtain ⟨L⟩ := chars τ ν hτ hν
  let := L.group
  let := L.action
  let E : Setoid (combined L.M).Point := ⟨_, orbit_equivalence L.perm⟩
  let C : Charts (combined L.M) L.idx :=
    { source := E
      target := Setoid.comap (point (combined L.M) L.idx) E
      saturated := by
        rintro p q ⟨w,rfl⟩ hp
        exact L.preserves w p hp
      reflects := fun _ _ h => h }
  obtain ⟨l, r, he, hl, hr⟩ := factorRows P.source P.stable P.matching
  refine ⟨_, _, _, _, C, (P.target hh ν).Stable, inferInstance, inferInstance,
    (trace inf C L.rows O ?_).1⟩
  refine { weyl := fun w p => ⟨L.perm w⁻¹ p, ⟨w⁻¹,rfl⟩, L.weyl w p⟩
           source := s
           contains := fun f => (sr f).mpr
           target := t
           compact := tc
           transfer := l
           spectral := ?_
           invariant := ?_
           rows := r
           source_rows := fun x => (P.source_rows x (s x) (sv x).symm).trans (hl _)
           target_rows := fun y => (P.stable_rows y (t y) (tv y).symm).trans (hr _) }
  · intro f
    obtain ⟨g, hg⟩ := P.matching (show P.source f ∈ LinearMap.range P.source from ⟨f,rfl⟩)
    intro j
    exact (congrArg (fun z : (P.target hh ν).Stable => L.rows.read z j)
      (he f g hg)).trans (L.spectral f g hg.symm j)
  · rintro y p q ⟨w,hw⟩
    obtain ⟨a,ha,hc'⟩ := L.covariance w p q hw
    apply hc' (t y) (t y)
    change (t y).val = (t y).val ∘ a
    rw [tv y]
    exact funext fun x => (fixed_change y (ha x)).symm

end SimpleSpectrum

theorem simpleJoint : SimpleJointStatement := by
  intro H F _ _ K _ _ _ A N Z E W _ _ L a B P C' J ha ht red center e Q geom fin
  let : IsAffine (J.system.group e.val).X.left := J.system.affine e.val
  have joint : Q.InfiniteModel := SimpleSpectrum.joint_model (D := Z.D) (H := (B.Y e.val).D)
    (σ := J.σ e.val) H.types H.trace H.infinite center Q.M.joint Q.N.joint Q.joint geom
  exact H.sections H.global H.toSimpleGlobalLemmas H.identity H.classical H.split H.orbit
    H.rational J ha ht red center e Q joint fin

end Langlands.Stabilization.Global
